/-
Homomorphisms to `PSL(2, ℂ)` with parabolic values at the elements that fix a cusp.
-/
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.FuchsianComponent

/-!
# Parabolic values at the cusps

The modular group acts on the rational cusps, and an element that fixes a cusp has squared trace
`4`.  So the inclusion of the group of the torus with one puncture in `PSL(2, ℂ)` sends the elements
that fix a cusp, other than `1`, to parabolics.

## Main results

* `FurtherNotions.FuchsianComponent.isParabolic_torusInclusion`: the torus with one puncture.
-/

open Matrix Hyperbolic FareySet.IdealTriangulation
open scoped MatrixGroups

namespace FurtherNotions.FuchsianComponent

/-- An element of the modular group that fixes a cusp has squared trace `4`. -/
theorem sq_eq_four_of_smul_eq {g : SL(2, ℤ)} {c : FareySet.Modular.Cusp} (h : g • c = c) :
    (g 0 0 + g 1 1) ^ 2 = 4 := by
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  have h1 := FareySet.Modular.vec_smul g c
  have h2 := FareySet.Modular.isCoprime_vec c
  rw [h] at h1
  generalize FareySet.Modular.vec c = u at h1 h2
  obtain ⟨p, q⟩ := u
  obtain ⟨s, t, hst⟩ := h2
  simp only [FareySet.Modular.act, Prod.mk.injEq, Prod.neg_mk] at h1 hst
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have : g 0 0 + g 1 1 = 2 := by grind
    rw [this]; norm_num
  · have : g 0 0 + g 1 1 = -2 := by grind
    rw [this]; norm_num

/-- **The torus with one puncture**: its group is sent to parabolics at the cusps. -/
theorem isParabolic_torusInclusion (c : FareySet.Modular.Cusp) (g : FareySet.Modular.torusGroup)
    (h : g • c = c) (hg : g ≠ 1) (M : SL(2, ℂ))
    (hM : (M : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = torusInclusion g) :
    (SpecialLinearGroup.toGL M).IsParabolic := by
  refine isParabolic_of_trace_sq torusInclusion_injective hg hM ?_
  rw [trace_fin_two]
  have h4 : (((g.1 0 0 + g.1 1 1) ^ 2 : ℤ) : ℂ) = 4 := by
    rw [sq_eq_four_of_smul_eq (g := g.1) (c := c) h]
    norm_num
  push_cast at h4
  rcases (Pleated.coe_eq_coe_iff _ _).1 hM.symm with rfl | rfl
  · simpa using h4
  · simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
    simp
    linear_combination h4

end FurtherNotions.FuchsianComponent
