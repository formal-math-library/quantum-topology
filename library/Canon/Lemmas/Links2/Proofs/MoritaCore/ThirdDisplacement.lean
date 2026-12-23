import Canon.Lemmas.Checks.OuterJohnsonKernel
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdBracket
import Canon.Lemmas.GroupTheory.FreeGroup.LetterCentraliser
import Canon.Lemmas.HomologyCylinder.JohnsonHom

/-!
# Third order displacements are Johnson homomorphisms

In the proofs an automorphism of a free group on `2g` letters has a displacement when it moves each
word, modulo the fourth term of the lower central series, by a central value that is additive in the
class of the word.  On the fundamental group of a surface of genus `g` with one boundary circle this
is the official second Johnson homomorphism: the values lie in the third term of the series, as the
centre of the quotient is no larger.

## Main result

* `Published2.Links.MoritaCore.hasThirdDisplacement_iff`
-/

noncomputable section

open FiniteTypeFoundations.MoritaCore Checks.OuterJohnsonKernel
open scoped commutatorElement

namespace Published2.Links.MoritaCore

variable {g : ℕ}

/-- The class of a word, as a homomorphism. -/
private def clHom : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Vec g) :=
  MonoidHom.mk' (fun x => .ofAdd (cl x)) cl_mul

/-- Commutators have class zero. -/
private theorem cl_eq_zero {x : FreeGroup (Fin g ⊕ Fin g)}
    (hx : x ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1) : cl x = 0 := by
  rw [Subgroup.top_lowerCentralSeries_one] at hx
  exact Abelianization.commutator_subset_ker clHom hx

/-- The class of a power. -/
private theorem cl_zpow (x : FreeGroup (Fin g ⊕ Fin g)) (n : ℤ) : cl (x ^ n) = n • cl x :=
  map_zpow clHom x n

/-- The centre of the quotient by the fourth term of the lower central series consists of the
classes of the third term. -/
private theorem mem_of_mem_center {y : FreeGroup (Fin g ⊕ Fin g)}
    (hy : thirdMk y ∈ Subgroup.center (ThirdQuotient g)) :
    y ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := by
  obtain rfl | hg := g.eq_zero_or_pos
  · rw [Subsingleton.elim y 1]
    exact one_mem _
  have h : ∀ a, ∃ t : ℤ, y * FreeGroup.of a ^ t ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := fun a => by
    refine FreeGroup.exists_mul_zpow_mem_lowerCentralSeries (k := 2)
      ((QuotientGroup.eq_one_iff _).1 ?_)
    refine (map_commutatorElement thirdMk y (FreeGroup.of a)).trans ?_
    exact commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 hy _).symm
  obtain ⟨t, ht⟩ := h (.inl ⟨0, hg⟩)
  obtain ⟨s, hs⟩ := h (.inr ⟨0, hg⟩)
  have h1 := congrFun (cl_eq_zero (Subgroup.lowerCentralSeries_antitone _ one_le_two ht))
    (.inl ⟨0, hg⟩)
  have h2 := congrFun (cl_eq_zero (Subgroup.lowerCentralSeries_antitone _ one_le_two hs))
    (.inl ⟨0, hg⟩)
  simp only [cl_mul, cl_zpow, cl_of, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne Sum.inl_ne_inr, smul_zero, add_zero, Pi.zero_apply] at h1 h2
  obtain rfl : t = 0 := by simpa [h2] using h1
  simpa using ht

variable {S : Surface.OneBoundary g}
  (e : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup S.carrier S.basepoint)

/-- **Displacements are Johnson homomorphisms.** Let `e` be an isomorphism of the free group on `2g`
letters with the fundamental group `π` of a surface of genus `g` with one boundary circle.  An
automorphism `α` of the free group has the displacement `δ` exactly when the automorphism of the
quotient of `π` that `α` induces has a second Johnson homomorphism with the values of `δ`. -/
theorem hasThirdDisplacement_iff (α : Aut g) (δ : Vec g →+ ThirdValues g) :
    HasThirdDisplacement α δ ↔ ∃ τ, S.IsJohnsonHom 2 (quotientAut 3 (MulAut.congr e α)) τ ∧
      ∀ x, (τ (S.homologyClass (e x))).toMul.1 = QuotientGroup.map _ _ e.toMonoidHom
        (Group.lowerCentralSeries_le_comap _ 3) (δ (cl x)).toMul.1 := by
  have hmem : (∀ x, thirdMk (α x) = (δ (cl x)).toMul * thirdMk x) → ∀ x, α x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := fun h x => by
    refine mem_of_mem_center ?_
    rw [map_mul, map_inv, h x, mul_inv_cancel_right]
    exact (δ (cl x)).toMul.2
  have hc : ∀ x, MulAut.congr e α (e x) = e (α x) := fun x =>
    congrArg (fun y => e (α y)) (e.symm_apply_apply x)
  constructor
  · intro h
    have hid : ∀ k, QuotientGroup.map _ _ (MonoidHom.id (FundamentalGroup S.carrier S.basepoint))
        (Group.lowerCentralSeries_le_comap _ k) = MonoidHom.id _ := fun k =>
      QuotientGroup.monoidHom_ext _ rfl
    obtain ⟨τ, hτ⟩ := Surface.OneBoundary.exists_isJohnsonPair (S := S) (k := 2)
      (f := MonoidHom.id _) (f' := (MulAut.congr e α).toMonoidHom)
      (hid 2 ▸ Function.injective_id) (hid 3 ▸ Function.bijective_id) (by
        refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => QuotientGroup.eq.2 ?_)
        obtain ⟨x, rfl⟩ := e.surjective x
        have := Group.lowerCentralSeries_le_comap e.toMonoidHom 2
          (Subgroup.Normal.mem_comm inferInstance (hmem (fun x => (h x).2) x))
        rw [Subgroup.mem_comap, map_mul, map_inv] at this
        exact (congrArg (fun z => (e x)⁻¹ * z ∈ _) (hc x)).mpr this)
    have hτ' : S.IsJohnsonHom 2 (quotientAut 3 (MulAut.congr e α)) τ := fun x =>
      (hτ x).symm.trans (DFunLike.congr_fun (hid 3) _)
    refine ⟨τ, hτ', fun x => mul_right_cancel (b := QuotientGroup.mk (e x)) ?_⟩
    refine (hτ' (e x)).symm.trans ((congrArg QuotientGroup.mk (hc x)).trans ?_)
    exact (congrArg (QuotientGroup.map _ _ e.toMonoidHom (Group.lowerCentralSeries_le_comap _ 3))
      (h x).2).trans (map_mul _ _ _)
  · rintro ⟨τ, hτ, hδ⟩
    have hinj : Function.Injective (QuotientGroup.map _ _ e.toMonoidHom
        (Group.lowerCentralSeries_le_comap _ 3)) := by
      refine (injective_iff_map_eq_one _).2 fun y hy => ?_
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      have := Group.lowerCentralSeries_le_comap e.symm.toMonoidHom 3
        ((QuotientGroup.eq_one_iff _).1 hy)
      exact (QuotientGroup.eq_one_iff _).2 (by simpa using this)
    have h : ∀ x, thirdMk (α x) = (δ (cl x)).toMul * thirdMk x := fun x => hinj (by
      rw [map_mul, ← hδ x]
      exact (congrArg QuotientGroup.mk (hc x)).symm.trans (hτ (e x)))
    refine fun x => ⟨?_, h x⟩
    have := cl_eq_zero (Subgroup.lowerCentralSeries_antitone _ one_le_two (hmem h x))
    rwa [cl_mul, cl_inv, add_neg_eq_zero] at this

end Published2.Links.MoritaCore
