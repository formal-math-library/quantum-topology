import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSymmetries
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.GenusOneDiagrams
import Canon.Published3.HeegaardFloer.GenusOneDiagrams

/-!
# The crossed circles on the torus

The proofs on surgery triangles use a diagram of the three-sphere on the torus whose circles are a
longitude and a meridian at any two angles, with a basepoint off both. It is diffeomorphic to the
official diagram of the lens space `L(1, 0)`.

## Main results

* `Published3.Links.CrossDiagram.exists_diffeomorph`: two such configurations on the torus are
  diffeomorphic.
* `Published3.Links.CrossDiagram.areDiffeomorphic`: the two diagrams are diffeomorphic.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.CrossDiagram

/-- The translation of the torus by `c`. -/
def translate (c q : AngleTorus) : AngleTorus :=
  AngleTorus.mk (q.1 * c.1) (q.2 * c.2)

/-- A translation is the identity in the charts. -/
theorem isChartLinear_translate (c : AngleTorus) :
    TorusSymmetries.IsChartLinear (translate c) (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨AngleTorus.continuous_mk (AngleTorus.continuous_fst.mul_const _)
    (AngleTorus.continuous_snd.mul_const _), fun p w hw => ?_⟩
  obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
  rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
  change ((AngleTorus.angleChart (p.1 * c.1) (p.1 * Circle.exp w.re * c.1) : ℝ) : ℂ) +
    ((AngleTorus.angleChart (p.2 * c.2) (p.2 * Circle.exp w.im * c.2) : ℝ) : ℂ) * Complex.I = _
  rw [mul_right_comm p.1, mul_right_comm p.2, AngleTorus.angleChart_mul_exp _ h1.1 h1.2,
    AngleTorus.angleChart_mul_exp _ h2.1 h2.2]
  exact Complex.re_add_im w

/-- The translation of the torus by `c`, as a diffeomorphism. -/
def translation (c : AngleTorus) : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := translate c
  invFun := translate (AngleTorus.mk c.1⁻¹ c.2⁻¹)
  left_inv q := Prod.ext (mul_inv_cancel_right q.1 c.1) (mul_inv_cancel_right q.2 c.2)
  right_inv q := Prod.ext (inv_mul_cancel_right q.1 c.1) (inv_mul_cancel_right q.2 c.2)
  contMDiff_toFun := (isChartLinear_translate c).contMDiff
  contMDiff_invFun := (isChartLinear_translate _).contMDiff

/-- **Two crossed circles on the torus with a basepoint** off them are carried to any others by a
diffeomorphism that preserves the orientation. -/
theorem exists_diffeomorph {p p' w w' : AngleTorus} (h₁ : w.1 ≠ p.1) (h₂ : w.2 ≠ p.2)
    (h₁' : w'.1 ≠ p'.1) (h₂' : w'.2 ≠ p'.2) :
    ∃ e : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus, IsOrientationPreservingOn e univ ∧
      e w = w' ∧ (range fun u => e (AngleTorus.mk u p.2)) = (range fun u => AngleTorus.mk u p'.2) ∧
      (range fun u => e (AngleTorus.mk p.1 u)) = range fun u => AngleTorus.mk p'.1 u := by
  set c : AngleTorus := AngleTorus.mk (p.1⁻¹ * p'.1) (p.2⁻¹ * p'.2) with hc
  let W : Set AngleTorus := {q | q.1 ≠ p'.1 ∧ q.2 ≠ p'.2}
  have hWo : IsOpen W := (isOpen_ne_fun AngleTorus.continuous_fst continuous_const).inter
    (isOpen_ne_fun AngleTorus.continuous_snd continuous_const)
  have hW : IsPreconnected W := (TorusCircles.isPreconnected_circle_compl p'.1).prod
    (TorusCircles.isPreconnected_circle_compl p'.2)
  have hw : translate c w ∈ W :=
    ⟨fun h => h₁ (by simpa [translate, hc, AngleTorus.mk, ← mul_assoc, mul_inv_eq_one] using h),
      fun h => h₂ (by simpa [translate, hc, AngleTorus.mk, ← mul_assoc, mul_inv_eq_one] using h)⟩
  obtain ⟨φ, hφ, hfix, ho, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓘(ℝ, ℂ)) hWo hW (fun _ _ => BoundarylessManifold.isInteriorPoint) hw
    (show w' ∈ W from ⟨h₁', h₂'⟩)
  refine ⟨(translation c).trans φ, fun x _ => ?_, hφ, ?_, ?_⟩
  · have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((translation c).trans φ) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (translate c x)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (translate c) x) :=
      mfderiv_comp x (φ.mdifferentiable (by simp) _) ((translation c).mdifferentiable (by simp) x)
    obtain ⟨o, ho'⟩ := Diag.exists_complexPositive_orientation AngleTorus
    rw [hcomp, (isChartLinear_translate c).mfderiv_eq]
    exact Surgery.det_mfderiv_pos_of_preserves ho' ho' (ho o (translate c x))
  · have h (u : Circle) : φ (translate c (AngleTorus.mk u p.2)) =
        AngleTorus.mk (u * c.1) p'.2 := by
      rw [hfix _ fun h => h.2 (mul_inv_cancel_left p.2 p'.2)]
      exact Prod.ext rfl (mul_inv_cancel_left p.2 p'.2)
    exact (congrArg range (funext h)).trans
      ((Equiv.mulRight c.1).surjective.range_comp fun u => AngleTorus.mk u p'.2)
  · have h (u : Circle) : φ (translate c (AngleTorus.mk p.1 u)) =
        AngleTorus.mk p'.1 (u * c.2) := by
      rw [hfix _ fun h => h.1 (mul_inv_cancel_left p.1 p'.1)]
      exact Prod.ext (mul_inv_cancel_left p.1 p'.1) rfl
    exact (congrArg range (funext h)).trans
      ((Equiv.mulRight c.2).surjective.range_comp fun u => AngleTorus.mk p'.1 u)

/-- **The crossed diagram of the three-sphere** is diffeomorphic to the official diagram of genus
one of the lens space `L(1, 0)`. -/
theorem areDiffeomorphic (a : ℝ) (ha : Circle.exp a ≠ 1) :
    (FurtherProofs.RationalSurgery.FloerAnalysis.GenusOneDiagrams.crossDiagram a
      ha).AreDiffeomorphic ∅ (lensDiagram 1 0 one_ne_zero isCoprime_one_left) ∅ := by
  have h₂ : Circle.exp (-(π / 2)) ≠ Circle.exp π := fun h => by
    simpa [Circle.coe_exp] using congrArg (fun u : Circle => (u : ℂ).im) h
  have h₁' : Circle.exp (π / (2 * (1 : ℕ))) ≠ 1 := fun h => by
    simpa [Circle.coe_exp] using congrArg (fun u : Circle => (u : ℂ).im) h
  obtain ⟨e, he, hw, hl, hu⟩ := exists_diffeomorph
    (p := AngleTorus.mk (Circle.exp a) (Circle.exp π)) (p' := AngleTorus.mk 1 1)
    (w := AngleTorus.mk 1 (Circle.exp (-(π / 2))))
    (w' := AngleTorus.mk (Circle.exp (π / (2 * (1 : ℕ)))) (Circle.exp π)) ha.symm h₂ h₁'
    GenusOneDiagrams.exp_pi_ne_one
  exact ⟨e, ⟨he, congrArg range (funext fun _ => hl),
    congrArg range (funext fun _ => hu.trans (congrArg range (funext fun u =>
      congrArg₂ AngleTorus.mk (zpow_zero u).symm (zpow_one u).symm))),
    (range_comp e _).symm.trans (congrArg range (funext fun _ => hw))⟩, image_empty _⟩

end Published3.Links.CrossDiagram
