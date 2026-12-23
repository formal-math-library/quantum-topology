/-
Transport functions, paths to the base point and translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Paths

/-!
# Transport functions and paths to the base point

A path to the base point may be put in front of the paths of a transport function, and a transport
function may be translated by an element of the group.  The signs which a twist leaves open do not
depend on the connection, so they are put into the weights.

## Main definition

* `FurtherProofs.PropertyP.PathSystem.translate`: the paths to the translates of the points.

## Main results

* `FurtherProofs.PropertyP.IsTransportFunction.mul_holonomy`: a path at the beginning.
* `FurtherProofs.PropertyP.IsTransportFunction.translate`: translation by an element of the group.
-/

open scoped ContDiff Quaternion Manifold
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ y : M}

namespace PathSystem

/-- The sign in the product of the transports does not depend on the connection. -/
theorem exists_mul_holonomy_eq (ht : IsTwist e q) {g : G} (δ : SmoothPath e x₀ (g • y))
    (γ : PathSystem e G y) : ∃ σ : ℝ, ∀ A, IsConnection I q A → ∀ x ∈ γ.source,
      γ.holonomy q A x * δ.holonomy q A = σ • (append δ γ ht).holonomy q A x := by
  have h0 := ht.ne_zero g
  have h1 : (append δ γ ht).element = g * γ.element := rfl
  rcases ht.mul g γ.element with h2 | h2
  · refine ⟨1, fun A hA x hx => ?_⟩
    rw [holonomy, holonomy, SmoothPath.holonomy, transport_append hA ht hx, h1, h2]
    simp [mul_assoc, h0]
  · refine ⟨-1, fun A hA x hx => ?_⟩
    rw [holonomy, holonomy, SmoothPath.holonomy, transport_append hA ht hx, h1, h2]
    simp [mul_assoc, h0, inv_neg]

/-- The paths to the points of the translate by `g` of an open set. -/
def translate (γ : PathSystem e G x₀) (ht : IsTwist e q) (g : G) : PathSystem e G x₀ where
  source := {x | g⁻¹ • x ∈ γ.source}
  element := γ.element * g⁻¹
  point z := γ.point (z.1, g⁻¹ • z.2)
  velocity i z := γ.velocity i (z.1, g⁻¹ • z.2)
  isOpen_source := γ.isOpen_source.preimage (ht.contMDiff_smul g⁻¹).continuous
  contMDiffOn_point := γ.contMDiffOn_point.comp (f := fun z : ℝ × M => (z.1, g⁻¹ • z.2))
    (contMDiff_fst.prodMk ((ht.contMDiff_smul g⁻¹).comp contMDiff_snd)).contMDiffOn
      fun _ hz => ⟨mem_univ _, hz.2⟩
  contMDiffOn_velocity i := (γ.contMDiffOn_velocity i).comp
    (f := fun z : ℝ × M => (z.1, g⁻¹ • z.2))
    (contMDiff_fst.prodMk ((ht.contMDiff_smul g⁻¹).comp contMDiff_snd)).contMDiffOn
      fun _ hz => ⟨mem_univ _, hz.2⟩
  hasVelocityAt hx := γ.hasVelocityAt hx
  point_zero hx := γ.point_zero hx
  point_one hx := (γ.point_one hx).trans (smul_smul _ _ _)

/-- The sign in the transports to translates does not depend on the connection. -/
theorem exists_mul_holonomy_smul_eq (ht : IsTwist e q) (γ : PathSystem e G x₀) (g : G) :
    ∃ σ : ℝ, ∀ A x, q g * γ.holonomy q A (g⁻¹ • x) = σ • (γ.translate ht g).holonomy q A x := by
  have h0 := ht.ne_zero g
  have h1 : ∀ A x, (γ.translate ht g).holonomy q A x =
      (q (γ.element * g⁻¹))⁻¹ * transport (γ.along A (g⁻¹ • x)) 1 := fun _ _ => rfl
  rcases ht.mul (γ.element * g⁻¹) g with h2 | h2 <;> rw [inv_mul_cancel_right] at h2
  · refine ⟨1, fun A x => ?_⟩
    rw [holonomy, h1, h2, mul_inv_rev, mul_assoc, mul_inv_cancel_left₀ h0, one_smul]
  · refine ⟨-1, fun A x => ?_⟩
    rw [holonomy, h1, h2, inv_neg, mul_inv_rev, neg_mul, mul_neg, mul_assoc,
      mul_inv_cancel_left₀ h0, neg_one_smul]

end PathSystem

namespace IsTransportFunction

variable {s : (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]}

/-- **A path at the beginning.** -/
theorem mul_holonomy (ht : IsTwist e q) (hs : IsTransportFunction e q y s) {g : G}
    (δ : SmoothPath e x₀ (g • y)) :
    IsTransportFunction e q x₀ fun A x => s A x * δ.holonomy q A := by
  obtain ⟨κ, _, γ, w, hw, h⟩ := hs
  choose σ hσ using fun k => (γ k).exists_mul_holonomy_eq ht δ
  refine ⟨κ, inferInstance, fun k => PathSystem.append δ (γ k) ht, fun k x => w k x * σ k,
    ⟨fun k => (hw.contMDiff k).mul contMDiff_const, fun k =>
      tsupport_mul_subset_left.trans (hw.tsupport_subset k)⟩, fun A hA x => ?_⟩
  simp only [h A hA, transportSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ (γ k).source
  · rw [smul_mul_assoc, hσ k A hA x hx, smul_smul]
  · have h0 : w k x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hw.tsupport_subset k h)
    simp [h0]

/-- **Translation by an element of the group.** -/
theorem translate (ht : IsTwist e q) (hs : IsTransportFunction e q x₀ s) (g : G) :
    IsTransportFunction e q x₀ fun A x => q g * s A (g⁻¹ • x) := by
  obtain ⟨κ, _, γ, w, hw, h⟩ := hs
  choose σ hσ using fun k => (γ k).exists_mul_holonomy_smul_eq ht g
  refine ⟨κ, inferInstance, fun k => (γ k).translate ht g, fun k x => w k (g⁻¹ • x) * σ k,
    ⟨fun k => ((hw.contMDiff k).comp (ht.contMDiff_smul g⁻¹)).mul contMDiff_const, fun k =>
      tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage (w k)
        (ht.contMDiff_smul g⁻¹).continuous).trans
          (preimage_mono (hw.tsupport_subset k)))⟩, fun A hA x => ?_⟩
  simp only [h A hA, transportSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, hσ k A x, smul_smul]

end IsTransportFunction

end FurtherProofs.PropertyP
