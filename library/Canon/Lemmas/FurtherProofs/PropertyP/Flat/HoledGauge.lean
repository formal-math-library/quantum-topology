/-
Double-valued gauge transformations on a product without an odd torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.HoledProduct
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge

/-!
# Double-valued gauge transformations on a product without an odd torus

An odd torus is taken out of the product of the line and a three-manifold.  Two flat connections
with equivalent slices are then equivalent up to a double-valued gauge transformation.

## Main result

* `FurtherProofs.PropertyP.IsHoledProduct.exists_isDoubleGauge`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [LocallyPathConnectedSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {C : TorusColumn J N (Fin 2 → ℤˣ)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [MulAction (Fin 2 → ℤˣ) X]
  {κ : X → ℝ × N} {b : ℝ} {σ : N → X} {e : Fin 4 → (x : X) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → X → ℍ[ℝ]} {v : N → unitary ℍ[ℝ]}

/-- **Flat connections with equivalent slices** are equivalent up to a double-valued gauge
transformation. -/
theorem IsHoledProduct.exists_isDoubleGauge (h : IsHoledProduct C κ) (hb : b ≠ 0)
    (hσ : ∀ y, κ (σ y) = (b, y)) (ht : IsTwist e pairTwist) (hA : IsFlatPullback he A id)
    (hB : IsFlatPullback he B id)
    (hv : CarriesFrames pairTwist (IsFlatFrameAt I e A σ) (IsFlatFrameAt I e B σ) univ v) :
    ∃ w, IsDoubleGauge e pairTwist w A B := by
  classical
  have : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace H X
  have : ContinuousConstSMul (Fin 2 → ℤˣ) X := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  obtain ⟨w, u, hw, hu, hs⟩ := h.exists_carriesFrames_sides hb hσ ht hA hB hv
  have hT := h.mem_visible_or_mem_region hb
  let W (x : X) : unitary ℍ[ℝ] := if x ∈ visible C κ b then w x else u x
  refine ⟨fun x => W x, fun x => CStarRing.norm_coe_unitary (W x), fun g x => .inl ?_, fun x => ?_⟩
  · rw [eq_mul_inv_iff_mul_eq₀ (ht.ne_zero g)]
    by_cases hx : x ∈ visible C κ b
    · simp only [W, if_pos hx, if_pos (h.smul_mem_visible g hx)]
      exact hw.smul_eq g x hx
    · have h1 : g • x ∉ visible C κ b := fun h1 => hx (by
        simpa using h.smul_mem_visible g⁻¹ h1)
      simp only [W, if_neg hx, if_neg h1]
      exact hu.smul_eq g x ((hT x).resolve_left hx)
  · by_cases hx : x ∈ visible C κ b
    · obtain ⟨h1, h2⟩ := hw.gaugeTransform_eq hx (hA.exists_isFlatFrameAt id x)
      refine ⟨_, h1, ?_, h2⟩
      filter_upwards [h.isOpen_visible.mem_nhds hx] with y hy
      simp [W, if_pos hy]
    · have hx := (hT x).resolve_left hx
      obtain ⟨h1, h2⟩ := hu.gaugeTransform_eq hx (hA.exists_isFlatFrameAt id x)
      refine ⟨_, h1, ?_, h2⟩
      filter_upwards [(h.isOpen_region (isOpen_lt (by fun_prop) continuous_const)).mem_nhds hx]
        with y hy
      by_cases hyv : y ∈ visible C κ b
      · obtain ⟨s, hys⟩ := exists_mem_region hyv hy
        simp only [W, if_pos hyv]
        exact (hs s).imp (fun h3 => congrArg _ (h3 hys).symm) fun h3 => by
          rw [h3 hys, Unitary.coe_neg, neg_neg]
      · simp [W, if_neg hyv]

end FurtherProofs.PropertyP
