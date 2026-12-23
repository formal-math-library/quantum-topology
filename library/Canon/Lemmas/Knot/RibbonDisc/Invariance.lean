/-
Ribbon knots under isotopy.
-/
import Canon.Lemmas.Knot.RibbonDisc.LocalImage
import Canon.Lemmas.Knot.SliceIsotopy
import Canon.Lemmas.Knot.SliceIsotopy.Core

/-!
# Ribbon knots under isotopy

An isotopy of the sphere extends to a diffeomorphism of the ball that preserves the distance from
the centre, so it carries ribbon discs to ribbon discs.

## Main results

* `Knot.IsRibbonKnot.of_isotopicB`: the property of being ribbon is an isotopy invariant.
* `Knot.isRibbonKnot_reverse`: it does not depend on the direction.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

open IsSlice

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot that is isotopic to a ribbon knot is ribbon. -/
theorem IsRibbonKnot.of_isotopicB (hK : IsRibbonKnot K) (h : K.IsotopicB K') :
    IsRibbonKnot K' := by
  obtain ⟨S, hS⟩ := hK
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have h0 : ∀ y, ψ 0 y = y := by
    rw [hψ0]
    exact fun y => rfl
  have hinv : ∀ s y, (ψ s).symm (ψ s y) = y := fun s y => (ψ s).symm_apply_apply y
  have hinv' : ∀ s y, ψ s ((ψ s).symm y) = y := fun s y => (ψ s).apply_symm_apply y
  have hsymm : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ ((ψ s).symm : _ → _) := fun s => (ψ s).symm.contMDiff
  have hcoe : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      radialExtension (K 0 0) (fun s => ψ s) (x : EuclideanSpace ℝ (Fin 4)) =
        (ψ 1 x : EuclideanSpace ℝ (Fin 4)) :=
    fun x => radialExtension_coe (K 0 0) (fun s => ψ s) x
  set Φ := radialExtension (K 0 0) fun s => ψ s with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_radialExtension _ _ hψ h0
  have hΦ' : ContDiff ℝ ∞ (radialExtension (K 0 0) fun s => (ψ s).symm) :=
    contDiff_radialExtension_symm _ _ (fun s => (ψ s).symm) hψ h0 hsymm hinv hinv'
  have hl := radialExtension_leftInverse (K 0 0) (fun s => ψ s) (fun s => (ψ s).symm) hinv
  refine ⟨Φ '' S, hS.image_of_eventually_norm_eq (Function.LeftInverse.injective hl).injOn
    (fun p _ => ⟨Φ, univ, isOpen_univ, mem_univ _, hΦ.contDiffOn, ?_,
      fun x _ => norm_radialExtension _ _ x, fun _ _ => rfl⟩) ?_⟩
  · refine Function.LeftInverse.injective
      (g := fderiv ℝ (radialExtension (K 0 0) fun s => (ψ s).symm) (Φ p)) fun u => ?_
    have hid : (radialExtension (K 0 0) fun s => (ψ s).symm) ∘ Φ = id := funext hl
    have hc := fderiv_comp p ((hΦ'.differentiable (by simp)) (Φ p))
      ((hΦ.differentiable (by simp)) p)
    rw [hid, fderiv_id] at hc
    exact (congrArg (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A u)
      hc).symm
  · ext x
    constructor
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
      exact ⟨K i t, ⟨K i t, Link.apply_mem_carrier K i t, rfl⟩, by rw [hcoe, hψ1]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hy
      exact ⟨K' i t, Link.apply_mem_carrier K' i t, by rw [hcoe, hψ1]⟩

/-- Being ribbon does not depend on the direction of the knot. -/
theorem isRibbonKnot_reverse : IsRibbonKnot K.reverse ↔ IsRibbonKnot K := by
  have hc : K.reverse.carrier = K.carrier := by
    ext x
    simp only [Link.mem_carrier, Link.reverse_apply]
    exact ⟨fun ⟨i, t, h⟩ => ⟨i, -t, h⟩, fun ⟨i, t, h⟩ => ⟨i, -t, by rw [neg_neg]; exact h⟩⟩
  simp only [IsRibbonKnot, IsRibbonDisc, IsSlice.IsSurface, hc]

end Knot
