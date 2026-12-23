/-
Tangles at banded points which join the first strand to the last, the second to the last but one.
-/
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Nested tangles

The tangle of a 3-manifold with boundary a surface with banded points joins the strands of the
cables in pairs.  All fixed-point-free involutions of the strands are conjugate, and exchanges of
neighbours generate all permutations.  So if neighbouring strands can be exchanged up to a unit,
then up to a unit the tangle joins every strand to the one which is as far from the other end.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.FillingJoins F r r'`: the tangle joins the strands `r` and `r'`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_perm_fillingJoins`: a tangle joins the strands in pairs.
* `FurtherTheorems.GraphLikeBasis.exists_fillingJoins_rev`: from exchanges of neighbours to nested
  tangles.
-/

open BordismB Equiv Function Manifold Set Skein WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The tangle of `F` joins the strands `r` and `r'`: their centres lie in one component of it. -/
def FillingJoins (F : PointFilling P) (r r' : Fin P.strandCount) : Prop :=
  F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable r' 0) ∈
    connectedComponentIn F.2.2.1 (F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable r 0))

/-- **A tangle joins the strands in pairs.** -/
theorem exists_perm_fillingJoins (F : PointFilling P) :
    ∃ μ : Perm (Fin P.strandCount), μ ^ 2 = 1 ∧ (∀ r, μ r ≠ r) ∧ ∀ r, FillingJoins F r (μ r) := by
  obtain ⟨n, m, b, a, hp, hL⟩ := F.2.2.2.isRelLink
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmem : ∀ c : Bool, ((bif c then 1 else 0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun c => ⟨by cases c <;> simp, h0⟩
  choose i i' hi using hp.2.2.2.2.2.2.2.1
  let e : Fin m × Bool → Fin P.strandCount := fun z => bif z.2 then i' z.1 else i z.1
  have he : ∀ z, F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable (e z) 0) =
      a z.1 (bif z.2 then 1 else 0, 0) := by
    rintro ⟨j, _ | _⟩
    · exact ((hi j 0 h0).1.trans (by rw [neg_zero]; rfl)).symm
    · exact (hi j 0 h0).2.symm
  have hb : Bijective e := by
    refine ⟨fun z w h => ?_, fun r => ?_⟩
    · obtain ⟨h1, h2⟩ := hp.2.2.2.2.1 z.1 w.1 _ (hmem z.2) _ (hmem w.2)
        ((he z).symm.trans ((congrArg (fun r => F.2.1.toBordismB.outCollar
          (halfLineMk 0, P.cable r 0)) h).trans (he w)))
      refine Prod.ext h1 ?_
      have h3 := congrArg Prod.fst h2
      revert h3
      cases z.2 <;> cases w.2 <;> simp
    · have key : ∀ z, a z.1 (bif z.2 then 1 else 0, 0) =
          F.2.1.toBordismB.outCollar (halfLineMk 0, P.cable r 0) → e z = r := fun z h =>
        (BandedPoints.cable_eq_cable h0 h0 (congrArg Prod.snd
          (F.2.1.toBordismB.injective_outCollar ((he z).trans h)))).1
      obtain ⟨j, hj | hj⟩ := hp.2.2.2.2.2.2.2.2 r
      exacts [⟨(j, false), key (j, false) hj⟩, ⟨(j, true), key (j, true) hj⟩]
  have hconn : ∀ z, FillingJoins F (e z) (e (z.1, !z.2)) := fun z => by
    have hc : IsPreconnected (a z.1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hp.2.2.1 z.1).continuousOn
    have hs : a z.1 '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ F.2.2.1 := by
      rw [hL]
      rintro _ ⟨q, hq, rfl⟩
      exact .inr ⟨z.1, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    unfold FillingJoins
    rw [he, he]
    exact hc.subset_connectedComponentIn (mem_image_of_mem _ (hmem _)) hs
      (mem_image_of_mem _ (hmem _))
  let E := Equiv.ofBijective e hb
  refine ⟨E.permCongr ((Equiv.refl _).prodCongr boolNot), Equiv.ext fun r => ?_, fun r => ?_,
    fun r => ?_⟩
  all_goals obtain ⟨z, rfl⟩ := E.surjective r
  · rw [pow_two, Perm.mul_apply, permCongr_apply, permCongr_apply, E.symm_apply_apply,
      E.symm_apply_apply]
    exact congrArg E (Prod.ext rfl (Bool.not_not _))
  · simp [Prod.ext_iff]
  · rw [permCongr_apply, E.symm_apply_apply]
    exact hconn z

/-- Every involution without fixed points is conjugate to the reversal of the order. -/
theorem exists_perm_rev {N : ℕ} {μ : Perm (Fin N)} (h : μ ^ 2 = 1) (hμ : ∀ r, μ r ≠ r) :
    ∃ π : Perm (Fin N), ∀ r, π (μ r) = (π r).rev := by
  have := Fact.mk Nat.prime_two
  have key : ∀ σ : Perm (Fin N), σ ^ 2 = 1 → (∀ r, σ r ≠ r) →
      σ.cycleType = Multiset.replicate σ.cycleType.card 2 ∧ σ.cycleType.card * 2 = N := by
    intro σ h hσ
    have h1 := Multiset.eq_replicate_card.2 (Perm.pow_prime_eq_one_iff.1 h)
    refine ⟨h1, ?_⟩
    have h2 := σ.sum_cycleType
    rwa [h1, Multiset.sum_replicate, Finset.eq_univ_of_forall fun r => Perm.mem_support.2 (hσ r),
      Finset.card_fin] at h2
  obtain ⟨h1, h2⟩ := key μ h hμ
  obtain ⟨h3, h4⟩ := key Fin.revPerm (Equiv.ext fun r => by simp [pow_two]) fun r hr => by
    have := congrArg Fin.val hr
    rw [Fin.revPerm_apply, Fin.val_rev] at this
    omega
  obtain ⟨π, hπ⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2 (h1.trans
    (by rw [h3, show μ.cycleType.card = Fin.revPerm.cycleType.card by omega])))
  refine ⟨π, fun r => ?_⟩
  rw [← Fin.revPerm_apply, ← hπ]
  simp

/-- Exchanges of neighbours generate all permutations. -/
theorem perm_induction {N : ℕ} {motive : Perm (Fin N) → Prop} (one : motive 1)
    (mul : ∀ (k k' : Fin N) (π : Perm (Fin N)), (k : ℕ) + 1 = k' → motive π →
      motive (swap k k' * π)) (π : Perm (Fin N)) : motive π := by
  cases N with
  | zero => exact Subsingleton.elim 1 π ▸ one
  | succ N =>
    refine Submonoid.induction_of_closure_eq_top_left (Perm.mclosure_swap_castSucc_succ N) π one ?_
    rintro _ ⟨k, rfl⟩ π hπ
    exact mul _ _ π rfl hπ

/-- **Nested tangles.**  If the exchange of two neighbouring strands multiplies the vectors by `A`,
then every vector is a unit times that of a tangle which joins each strand `r` to `r.rev`. -/
theorem exists_fillingJoins_rev {p : ℕ} {A : ℂˣ}
    (hcross : ∀ k k' : Fin P.strandCount, (k : ℕ) + 1 = k' → ∀ F : PointFilling P,
      ConnectedSpace F.2.1.toBordismB.carrier → ∃ F' : PointFilling P,
        ConnectedSpace F'.2.1.toBordismB.carrier ∧
        PointStateSpace.mk p A F' = (A : ℂ) • PointStateSpace.mk p A F ∧
        ∀ r r', FillingJoins F r r' → FillingJoins F' (swap k k' r) (swap k k' r'))
    (F : PointFilling P) (hF : ConnectedSpace F.2.1.toBordismB.carrier) :
    ∃ (F' : PointFilling P) (n : ℤ), ConnectedSpace F'.2.1.toBordismB.carrier ∧
      PointStateSpace.mk p A F = ((A ^ n : ℂˣ) : ℂ) • PointStateSpace.mk p A F' ∧
      ∀ r, FillingJoins F' r r.rev := by
  have key : ∀ π : Perm (Fin P.strandCount), ∃ (F' : PointFilling P) (n : ℤ),
      ConnectedSpace F'.2.1.toBordismB.carrier ∧
      PointStateSpace.mk p A F = ((A ^ n : ℂˣ) : ℂ) • PointStateSpace.mk p A F' ∧
      ∀ r r', FillingJoins F r r' → FillingJoins F' (π r) (π r') := fun π => by
    induction π using perm_induction with
    | one => exact ⟨F, 0, hF, by simp, fun _ _ h => h⟩
    | mul k k' π hk ih =>
      obtain ⟨F₁, n, h₁, hn, hj⟩ := ih
      obtain ⟨F₂, h₂, hA, hj'⟩ := hcross k k' hk F₁ h₁
      refine ⟨F₂, n - 1, h₂, ?_, fun r r' h => hj' _ _ (hj r r' h)⟩
      rw [hA, smul_smul, hn, ← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  obtain ⟨μ, h2, hμ, hj⟩ := exists_perm_fillingJoins F
  obtain ⟨π, hπ⟩ := exists_perm_rev h2 hμ
  obtain ⟨F', n, h', hn, hj'⟩ := key π
  refine ⟨F', n, h', hn, fun r => ?_⟩
  obtain ⟨s, rfl⟩ := π.surjective r
  exact hπ s ▸ hj' _ _ (hj s)

end FurtherTheorems.GraphLikeBasis
