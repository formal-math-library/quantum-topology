/-
The value of a closed 3-manifold with a skein next to a surface that a framed link crosses.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Pairing

/-!
# Skeins next to a surface that a framed link crosses

Let a closed 3-manifold be cut along a surface `Σ` which a framed link `J` crosses in straight
strips.  The value of `J` together with a skein of the thickened surface without the intervals of
the strips, put next to `Σ`, is the pairing of this skein with the two parts of the 3-manifold and
the two halves of `J`.

## Main results

* `FurtherNotions.JointFaithful.value_eq_pairing`: the value of a framed link next to `Σ`.
* `FurtherNotions.JointFaithful.skeinValue_eq_pairing`: the value of a skein next to `Σ`.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein WRT FurtherNotions.PointAction

noncomputable section

namespace FurtherNotions.JointFaithful

open PointFilling (Test)
open QuantumAction (collarChart collarHeight)

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- The thickened surface without the intervals in the collar of a 3-manifold. -/
theorem comp_collarChart_eq {M : ClosedOrientedManifold 2} (N : BordismB S.surface M) {α : Type*}
    (j : N.carrier → α) {ε : ℝ} {β : ℝ → ℝ} (hβ : IsCylinderReparam β) :
    (j ∘ collarChart N ε β) ∘ offSqueeze P =
      fun q => j (N.inCollar (halfLineMk (collarHeight ε β q.2), q.1)) :=
  funext fun _ => congrArg j (QuantumAction.collarChart_squeeze N hβ _)

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : orderOf A = 2 * p) (t : Test P) (F : PointFilling P) {Z : ExtendedBordismB F.1.1 t.1.1}
  {j₁ : F.2.1.toBordismB.carrier → Z.toBordismB.carrier}
  {j₂ : t.2.1.toBordismB.carrier → Z.toBordismB.carrier} (h : F.2.1.IsGluing t.2.1 Z j₁ j₂)
  {J : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier}
  (hJ : (J : Set Z.toBordismB.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' t.2.2.1) {ε : ℝ} (hε : 0 < ε)
  (hc : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord q.1 < ε →
    (t.2.1.toBordismB.inCollar q ∈ t.2.2.1 ↔ q.2 ∈ P.cableSet)) {β : ℝ → ℝ}
  (hβ : IsCylinderReparam β) {Φ : SkeinModule Z.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
  (hΦ : ∀ K, IsExtendedValue p A Z K (Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K)))
include h hJ hε hc hβ hΦ

/-- **Framed links next to a surface that a framed link crosses.**  A closed 3-manifold is glued
from a 3-manifold `F` with a tangle and a test manifold `t`, whose tangles join to a framed link
`J`.  The value of `J` together with a framed link in the collar of `t`, below a height up to which
the tangle of `t` is straight, is the pairing of this link with `t` and `F`. -/
theorem value_eq_pairing
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured (intervalSet P) × ℝ))
    {K : FramedLink (𝓡∂ (2 + 1)) Z.toBordismB.carrier}
    (hK : (K : Set Z.toBordismB.carrier) = (fun q : QuantumRep.punctured (intervalSet P) × ℝ =>
      j₂ (t.2.1.toBordismB.inCollar (halfLineMk (collarHeight ε β q.2), q.1))) '' L ∪ J) :
    Φ (SkeinModule.mk Z.toBordismB.orientation ℂ A K) =
      pairing hp hA t F (SkeinModule.mk (offOrientation P) ℂ A L) := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have := F.1.2
  have := t.1.2
  rw [← comp_collarChart_eq t.2.1.toBordismB j₂ hβ] at hK
  obtain ⟨i₁, i₂, hi, hiT, -, hic⟩ := exists_isGluing_collar F
  have hset := image_union_union i₂ (offSqueeze P '' L) hiT
  obtain ⟨hT, hL⟩ := exists_isTangle_testValue_eq hp hA' t.2.2.2 hε hc hβ L
  rw [pairing_mk hp hA t L (isTangle_collar hi hic L) hi hset]
  refine Eq.trans (PointFilling.testValue_eq (t := ⟨t.1, t.2.1, _, hT⟩) hp hA' ⟨Z, _, j₁, j₂, h,
    hK.trans ?_, hΦ _⟩).symm (hL _ hi hset).symm
  exact (congrArg (· ∪ _) (image_comp j₂ _ _)).trans (image_union_union j₂ _ hJ.symm)

/-- **Skeins next to a surface that a framed link crosses**: the value of `J` together with a skein
in the collar of `t` is the pairing of this skein with `t` and `F`. -/
theorem skeinValue_eq_pairing (x : SkeinModule (offOrientation P) ℂ A) :
    Φ (SkeinModule.unionRight (offOrientation P) Z.toBordismB.orientation ℂ A
      (fun q => j₂ (t.2.1.toBordismB.inCollar (halfLineMk (collarHeight ε β q.2), q.1))) J x) =
      pairing hp hA t F x := by
  have := F.1.2
  have := t.1.2
  obtain ⟨k, hN, -, hNc, -⟩ := exists_isGluing_inCollar t.2.1 hε hc hβ
  obtain ⟨hκ, hκi, hκo⟩ := exists_framedLink_offSqueeze (P := P)
    (h.1.contMDiff_right.comp hN.1.contMDiff_left) (h.1.injective_right.comp hN.1.injective_left)
    fun w => (h.1.preserves_right _).comp (hN.1.preserves_left w)
      (h.1.contMDiff_right.mdifferentiable (by simp) _)
      (hN.1.contMDiff_left.mdifferentiable (by simp) w)
  have hd : Disjoint (range ((j₂ ∘ collarChart t.2.1.toBordismB ε β) ∘ offSqueeze P))
      (J : Set Z.toBordismB.carrier) := by
    rw [hJ, disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    have hq' : collarChart t.2.1.toBordismB ε β (offSqueeze P q) ∉ t.2.2.1 := fun hw =>
      offSqueeze_snd_notMem P q (cableSet_subset_intervalSet P ((hNc _).1 hw))
    rcases hq with ⟨u, hu, he⟩ | ⟨u, hu, he⟩
    · obtain ⟨y, hy, hy'⟩ := (h.1.eq_iff _ _).1 he
      obtain ⟨δ, hδ, hF⟩ := F.2.2.2.2
      have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
      refine hq' (hy' ▸ (hc _ (h0.trans_lt hε)).2 ((hF _ (h0.trans_lt hδ)).1 ?_))
      exact hy.symm ▸ hu
    · exact hq' (h.1.injective_right he ▸ hu)
  rw [comp_collarChart_eq _ _ hβ] at hκ hκi hκo hd
  refine LinearMap.congr_fun (f := Φ.comp (SkeinModule.unionRight (offOrientation P)
    Z.toBordismB.orientation ℂ A _ J)) (SkeinModule.hom_ext _ ℂ A fun L => ?_) x
  rw [LinearMap.comp_apply, SkeinModule.unionRight_mk hκ hκi hκo hd]
  exact value_eq_pairing hp hA t F h hJ hε hc hβ hΦ L
    (FramedLink.coe_map_union hκ hκi hκo L hd)

end FurtherNotions.JointFaithful
