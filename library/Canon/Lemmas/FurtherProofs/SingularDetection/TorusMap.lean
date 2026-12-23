/-
Hopf maps of closed curves are maps to the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SectionLine
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.TorusLine
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMap

/-!
# Hopf maps of closed curves

If there is no link, then the marked curve is closed and the two functions of its Hopf map have no
zeros.  So the Hopf map may be taken to be a map to the two-torus, and the lines over the torus that
are dual to the point `1` are pulled back to lines dual to the curve.

## Main result

* `FarTopology.Excision.TwistedLink.IsHopfMap.exists_torusMap`: the map to the torus.
-/

open scoped Manifold ContDiff ComplexOrder
open Function
open FurtherProofs (InstantonKnot.IsLineOf Orbifold.torusLine Orbifold.isLineOf_torusLine)
open FurtherProofs.InstantonKnot (direction norm_mul_direction direction_real_mul
  contMDiffAt_direction)

noncomputable section

namespace FarTopology.Excision

/-- A complex number is positive if and only if its direction is `1`. -/
private theorem nonneg_iff {z : ℂ} (hz : z ≠ 0) : 0 ≤ z ↔ direction z = 1 := by
  have h := norm_mul_direction z
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have h1 : z = ((‖z‖ : ℝ) : ℂ) * (1 : Circle) := by
      rw [Circle.coe_one, mul_one]
      exact (Complex.norm_of_nonneg' h0).symm
    rw [h1, direction_real_mul (norm_pos_iff.2 hz)]
  · rw [← h, h1, Circle.coe_one, mul_one]
    exact Complex.zero_le_real.2 (norm_nonneg z)

/-- The Hopf map of a closed curve may be taken to be a map to the torus. -/
theorem TwistedLink.IsHopfMap.exists_torusMap {X : TwistedLink} {ψ : X.Y → ℂ × ℂ}
    (h : X.IsHopfMap ψ) (hX : X.link = ∅) :
    ∃ f : X.Y → Circle × Circle, ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 1)) ∞ f ∧
      X.IsHopfMap (fun y => (↑(f y).1, ↑(f y).2)) ∧
      (∀ y z, ψ y = (↑(z : Circle × Circle).1, ↑z.2) → f y = z) ∧
      InstantonKnot.IsLineOf (𝓡 3) X.curve fun y => Orbifold.torusLine (f y) := by
  have h0 (y : X.Y) : (ψ y).1 ≠ 0 ∧ (ψ y).2 ≠ 0 := by
    rw [ne_eq, ne_eq, ← not_or, ← h.mem_link_iff, hX]
    exact Set.notMem_empty y
  have h1 (z : Circle) : direction z = z := by
    simpa using direction_real_mul one_pos z
  let f (y : X.Y) : Circle × Circle := (direction (ψ y).1, direction (ψ y).2)
  have hf : ContMDiff (𝓡 3) ((𝓡 1).prod (𝓡 1)) ∞ f := fun y =>
    ((contMDiffAt_direction (h0 y).1).comp y
      (contDiff_fst.contMDiff.contMDiffAt.comp y (h.contMDiff y))).prodMk
        ((contMDiffAt_direction (h0 y).2).comp y
          (contDiff_snd.contMDiff.contMDiffAt.comp y (h.contMDiff y)))
  have hcoe : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ fun y => ((↑(f y).1 : ℂ), (↑(f y).2 : ℂ)) :=
    (contMDiff_coe_sphere.comp (contMDiff_fst.comp hf)).prodMk_space
      (contMDiff_coe_sphere.comp (contMDiff_snd.comp hf))
  have hcurve (y : X.Y) : y ∈ X.curve ↔ f y = 1 := by
    rw [h.mem_curve_iff, nonneg_iff (h0 y).1, nonneg_iff (h0 y).2]
    exact (Prod.ext_iff (x := f y) (y := 1)).symm
  have him (y : X.Y) (hy : f y = 1) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun z => ((↑(f z).1 : ℂ).im, (↑(f z).2 : ℂ).im)) y) := by
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((ψ z).1.im, (ψ z).2.im)) y :=
      ((Complex.imCLM.prodMap Complex.imCLM).contDiff.contMDiff.comp
        h.contMDiff).mdifferentiableAt (n := ∞) (by simp)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => ((↑(f z).1 : ℂ).im, (↑(f z).2 : ℂ).im)) y :=
      ((Complex.imCLM.prodMap Complex.imCLM).contDiff.contMDiff.comp
        hcoe).mdifferentiableAt (n := ∞) (by simp)
    have key (i : ℂ × ℂ →L[ℝ] ℂ) (j : ℝ × ℝ →L[ℝ] ℝ) (hi : i (ψ y) ≠ 0)
        (hj : ∀ z, j ((ψ z).1.im, (ψ z).2.im) =
          ‖i (ψ z)‖ * j ((↑(f z).1 : ℂ).im, (↑(f z).2 : ℂ).im)) (t : TangentSpace (𝓡 3) y) :
        j (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((ψ z).1.im, (ψ z).2.im)) y t) = ‖i (ψ y)‖ *
          j (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((↑(f z).1 : ℂ).im, (↑(f z).2 : ℂ).im)) y t) := by
      have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => ‖i (ψ z)‖) y :=
        ((i.contDiff.contDiffAt.norm ℝ hi).contMDiffAt.comp y (h.contMDiff y)).mdifferentiableAt
          (n := ∞) (by simp)
      have h4 := j.hasMFDerivAt.comp y h2.hasMFDerivAt
      have h5 := hr.hasMFDerivAt.mul (j.hasMFDerivAt.comp y h3.hasMFDerivAt)
      have h6 := congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L t)
        (hasMFDerivAt_unique (h4.congr_of_eventuallyEq (.of_forall fun z => (hj z).symm)) h5)
      refine h6.trans ((congrArg (_ + ·) (?_ : _ * _ = (0 : ℝ))).trans (add_zero _))
      rw [Function.comp_apply, hy, Prod.fst_one, Prod.snd_one, Circle.coe_one, Complex.one_im,
        ← Prod.zero_eq_mk, map_zero, zero_mul]
    have him (z : ℂ) : z.im = ‖z‖ * (direction z : ℂ).im := by
      conv_lhs => rw [← norm_mul_direction z, Complex.im_ofReal_mul]
    intro w
    obtain ⟨t, ht⟩ := h.surjective_im y ((hcurve y).2 hy) (by simp [hX])
      (‖(ψ y).1‖ * w.1, ‖(ψ y).2‖ * w.2)
    have h4 := key (.fst ℝ ℂ ℂ) (.fst ℝ ℝ ℝ) (h0 y).1 (fun z => him _) t
    have h5 := key (.snd ℝ ℂ ℂ) (.snd ℝ ℝ ℝ) (h0 y).2 (fun z => him _) t
    rw [ht] at h4 h5
    exact ⟨t, Prod.ext (mul_left_cancel₀ (norm_ne_zero_iff.2 (h0 y).1) h4.symm)
      (mul_left_cancel₀ (norm_ne_zero_iff.2 (h0 y).2) h5.symm)⟩
  refine ⟨f, hf, ⟨hcoe, fun y => ?_, fun y => ?_, fun y => ?_, fun y hy => ?_, fun y hy => ?_,
    fun y hy _ => him y ((hcurve y).1 hy)⟩, fun y z hyz => ?_, ?_⟩
  · exact fun h2 => (f y).1.coe_ne_zero (congrArg Prod.fst h2)
  · rw [hX]
    simp
  · rw [hcurve, nonneg_iff (f y).1.coe_ne_zero, nonneg_iff (f y).2.coe_ne_zero, h1, h1]
    exact Prod.ext_iff (x := f y) (y := 1)
  · exact ((f y).1.coe_ne_zero hy).elim
  · exact ((f y).2.coe_ne_zero hy).elim
  · exact Prod.ext ((congrArg (fun w : ℂ × ℂ => direction w.1) hyz).trans (h1 _))
      ((congrArg (fun w : ℂ × ℂ => direction w.2) hyz).trans (h1 _))
  · rw [show X.curve = f ⁻¹' {1} from Set.ext hcurve]
    refine Orbifold.isLineOf_torusLine.comp hf fun y hy => ?_
    have hc : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun z : Circle => (z : ℂ).im :=
      Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere
    have h2 : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z : Circle × Circle => ((z.1 : ℂ).im, (z.2 : ℂ).im) :=
      (hc.comp contMDiff_fst).prodMk_space (hc.comp contMDiff_snd)
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ := mfderiv
      ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℝ) (fun z : Circle × Circle => ((z.1 : ℂ).im, (z.2 : ℂ).im)) (f y)
    have h3 : Surjective (D ∘ mfderiv (𝓡 3) ((𝓡 1).prod (𝓡 1)) f y) :=
      (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ × ℝ => Surjective L)
        (mfderiv_comp y (h2.mdifferentiableAt (x := f y) (by simp))
          (hf.mdifferentiableAt (x := y) (by simp)))).mp (him y hy)
    have h4 : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).2 h3.of_comp
    exact fun v => (h3 (D v)).imp fun t ht => h4 ht

end FarTopology.Excision
