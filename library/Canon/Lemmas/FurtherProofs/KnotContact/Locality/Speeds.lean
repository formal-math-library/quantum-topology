/-
Knots with another parametrisation.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations

/-!
# Knots with another parametrisation

A knot may be run through at another speed.  This changes neither its conormal torus nor the cone
over it.  At the critical points of the squared distance the second derivatives are multiplied by
squares of the speed, so the same chords are nondegenerate.

## Main results

* `KnotContact.unitConormal_eq_of_comp`, `KnotContact.conormalCone_eq_of_comp`: the torus and the
  cone.
* `KnotContact.hasMorseLinkChords_iff_of_comp`: nondegenerate chords.
-/

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace KnotContact

variable {K K' : SpaceKnot} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ0 : ∀ s, 0 < deriv φ s)
  (hφ1 : Function.Surjective φ) (h : ∀ s, K' 0 s = K 0 (φ s))

include hφ h in
/-- The first two derivatives with another speed. -/
private theorem deriv_comp_speed (s : ℝ) : deriv (K' 0) s = deriv φ s • deriv (K 0) (φ s) ∧
    deriv (deriv (K' 0)) s = deriv φ s ^ 2 • deriv (deriv (K 0)) (φ s) +
      deriv (deriv φ) s • deriv (K 0) (φ s) := by
  have hK : ContDiff ℝ 2 (K 0) := contDiff_infty.1 (K.contMDiff 0).contDiff 2
  have hφ2 : ContDiff ℝ 2 φ := contDiff_infty.1 hφ 2
  have h1 (s : ℝ) : HasDerivAt φ (deriv φ s) s := (hφ2.differentiable two_ne_zero s).hasDerivAt
  have h2 (s : ℝ) : HasDerivAt (K' 0) (deriv φ s • deriv (K 0) (φ s)) s := by
    rw [show K' 0 = K 0 ∘ φ from funext h]
    exact (hK.differentiable two_ne_zero (φ s)).hasDerivAt.scomp s (h1 s)
  refine ⟨(h2 s).deriv, ?_⟩
  rw [show deriv (K' 0) = fun s => deriv φ s • deriv (K 0) (φ s) from funext fun s => (h2 s).deriv]
  refine (((hφ2.differentiable_deriv_two s).hasDerivAt.smul
    ((hK.differentiable_deriv_two (φ s)).hasDerivAt.scomp s (h1 s))).deriv).trans ?_
  rw [smul_smul, ← sq]
  rfl

include hφ hφ0 hφ1 h

/-- The conormal torus does not depend on the speed. -/
theorem unitConormal_eq_of_comp : unitConormal K' = unitConormal K := by
  refine Set.ext fun x => Iff.trans (exists_congr fun s => ?_) hφ1.exists.symm
  rw [h, (deriv_comp_speed hφ h s).1, real_inner_smul_right, mul_eq_zero,
    or_iff_right (hφ0 s).ne']

/-- The cone over the conormal torus does not depend on the speed. -/
theorem conormalCone_eq_of_comp : conormalCone K' = conormalCone K := by
  refine Set.ext fun x => and_congr_right fun _ => Iff.trans (exists_congr fun s => ?_)
    hφ1.exists.symm
  rw [h, (deriv_comp_speed hφ h s).1, real_inner_smul_right, mul_eq_zero,
    or_iff_right (hφ0 s).ne']

/-- **Nondegeneracy of the chords** does not depend on the speed. -/
theorem hasMorseLinkChords_iff_of_comp {p : Space} :
    HasMorseLinkChords K' p ↔ HasMorseLinkChords K p := by
  have h1 := fun s => (deriv_comp_speed hφ h s).1
  have h2 := fun s => (deriv_comp_speed hφ h s).2
  have hpure : HasMorseChords K' ↔ HasMorseChords K := by
    rw [hasMorseChords_iff, hasMorseChords_iff]
    refine Iff.trans (forall₂_congr fun s t => ?_) hφ1.forall₂.symm
    have h3 : chordEquations (K' 0) (s, t) = 0 ↔ chordEquations (K 0) (φ s, φ t) = 0 := by
      simp [chordEquations, h, h1, real_inner_smul_right, (hφ0 _).ne']
    rw [h, h, h3]
    refine imp_congr_right fun _ => imp_congr_right fun h4 => not_congr ?_
    simp only [chordEquations, Prod.mk_eq_zero, neg_eq_zero] at h4
    have h5 : chordDet (K' 0) s t = (deriv φ s * deriv φ t) ^ 2 * chordDet (K 0) (φ s) (φ t) := by
      simp only [chordDet, h, h1, h2, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        h4.1, h4.2]
      ring
    rw [h5, mul_eq_zero, or_iff_right (pow_ne_zero 2 (mul_pos (hφ0 s) (hφ0 t)).ne')]
  have hfoot (s : ℝ) : (⟪K' 0 s - p, deriv (K' 0) s⟫ = 0 → footHessian K' p (K' 0 s) ≠ 0) ↔
      (⟪K 0 (φ s) - p, deriv (K 0) (φ s)⟫ = 0 → footHessian K p (K 0 (φ s)) ≠ 0) := by
    rw [h, h1, real_inner_smul_right, mul_eq_zero, or_iff_right (hφ0 s).ne']
    refine imp_congr_right fun h4 => not_congr ?_
    have h5 : footHessian K' p (K' 0 s) = deriv φ s ^ 2 * footHessian K p (K 0 (φ s)) := by
      rw [footHessian, footHessian, (deriv_parameter K' s).1, (deriv_parameter K' s).2,
        (deriv_parameter K _).1, (deriv_parameter K _).2, h, h1, h2, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h4]
      ring
    rw [← h, h5, mul_eq_zero, or_iff_right (pow_ne_zero 2 (hφ0 s).ne'), h]
  refine ⟨fun h3 => ⟨hφ1.forall.2 fun s => h s ▸ h3.notMem s, hpure.1 h3.pure,
    hφ1.forall.2 fun s => (hfoot s).1 (h3.mixed s)⟩, fun h3 => ⟨fun s => h s ▸ h3.notMem (φ s),
      hpure.2 h3.pure, fun s => (hfoot s).2 (h3.mixed (φ s))⟩⟩

end KnotContact
