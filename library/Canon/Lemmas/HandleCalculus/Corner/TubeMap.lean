/-
Diffeomorphisms of a tube that come from the plane.
-/
import Canon.Lemmas.HandleCalculus.Corner.Tube

/-!
# Implanting a diffeomorphism of the plane in a tube

A diffeomorphism of the plane which fixes the points outside a disc gives, through a product
neighbourhood of a compact core, a diffeomorphism of the manifold.

* `HandleCalculus.tubeMap`: the map.
* `HandleCalculus.tubeMapDiffeomorph`: it is a diffeomorphism.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {S X : Type*} {Φ : S × EuclideanSpace ℝ (Fin 2) → X}
  {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- Apply `ψ` in the planes of the tube, fix all else. -/
def tubeMap (Φ : S × EuclideanSpace ℝ (Fin 2) → X)
    (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : X → X :=
  Function.extend Φ (Φ ∘ Prod.map id ψ) id

theorem tubeMap_apply (hΦ : Injective Φ) (q : S × EuclideanSpace ℝ (Fin 2)) :
    tubeMap Φ ψ (Φ q) = Φ (q.1, ψ q.2) :=
  hΦ.extend_apply _ _ q

theorem tubeMap_of_notMem {x : X} (hx : x ∉ range Φ) : tubeMap Φ ψ x = x :=
  Function.extend_apply' _ _ _ hx

theorem tubeMap_leftInverse (hΦ : Injective Φ)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (h : LeftInverse φ ψ) :
    LeftInverse (tubeMap Φ φ) (tubeMap Φ ψ) := fun x => by
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    rw [tubeMap_apply hΦ, tubeMap_apply hΦ, h q.2]
  · rw [tubeMap_of_notMem hx, tubeMap_of_notMem hx]

variable [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X] [T2Space X]
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X]

/-- The implanted map is smooth. -/
theorem contMDiff_tubeMap (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ) (hψ : ContDiff ℝ ∞ ψ) {R : ℝ}
    (hR : ∀ w, R ≤ ‖w‖ → ψ w = w) : ContMDiff IX IX ∞ (tubeMap Φ ψ) := by
  intro x
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    have hj := hΦ' q
    have hs : ContMDiffAt (IS.prod (𝓡 2)) IX ∞ (Φ ∘ Prod.map id ψ) q :=
      (hΦ' _).contMDiffAt.comp q ((contMDiff_id.prodMap hψ.contMDiff) q)
    have hq : hj.localInverse (Φ q) = q := hj.localInverse_left_inv hj.localInverse_mem_target
    rw [← hq] at hs
    refine (hs.comp (Φ q) hj.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hj.localInverse_eventuallyEq_right] with z hz
    replace hz : Φ (hj.localInverse z) = z := hz
    conv_lhs => rw [← hz]
    exact tubeMap_apply hΦ.injective _
  · have hc : IsClosed (Φ '' (univ ×ˢ Metric.closedBall 0 R)) :=
      ((isCompact_univ.prod (isCompact_closedBall _ _)).image hΦ.continuous).isClosed
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hc.isOpen_compl.mem_nhds fun h' => hx (image_subset_range _ _ h')] with y hy
    by_cases hy' : y ∈ range Φ
    · obtain ⟨q, rfl⟩ := hy'
      rw [tubeMap_apply hΦ.injective, hR q.2 (le_of_not_ge fun h => hy
        ⟨q, ⟨mem_univ _, by simpa using h⟩, rfl⟩), id]
    · exact tubeMap_of_notMem hy'

/-- The implanted diffeomorphism. -/
def tubeMapDiffeomorph (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ)
    (ψ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : ∀ w, R ≤ ‖w‖ → ψ w = w) : X ≃ₘ⟮IX, IX⟯ X where
  toFun := tubeMap Φ ψ
  invFun := tubeMap Φ ψ.symm
  left_inv := tubeMap_leftInverse hΦ.injective fun w => ψ.symm_apply_apply w
  right_inv := tubeMap_leftInverse hΦ.injective fun w => ψ.apply_symm_apply w
  contMDiff_toFun := contMDiff_tubeMap hΦ hΦ' ψ.contMDiff.contDiff hR
  contMDiff_invFun := contMDiff_tubeMap hΦ hΦ' ψ.symm.contMDiff.contDiff fun w hw => by
    conv_lhs => rw [← hR w hw]
    exact ψ.symm_apply_apply w

@[simp] theorem coe_tubeMapDiffeomorph (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ)
    (ψ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) {R : ℝ}
    (hR : ∀ w, R ≤ ‖w‖ → ψ w = w) :
    ⇑(tubeMapDiffeomorph hΦ hΦ' ψ hR) = tubeMap Φ ψ := rfl

end HandleCalculus

end
