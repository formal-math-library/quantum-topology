/-
Dijkgraaf–Witten theory as a unitary theory in vector form.
-/
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.FiniteGauge.FieldTheoryAxioms
import Canon.Lemmas.FiniteGauge.HolonomyAction
import Canon.Lemmas.FiniteGauge.SurfaceAmplitude
import Canon.Lemmas.FiniteGauge.SurfaceStateSpace
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.OfCore
import Canon.Lemmas.FurtherTheory.UnitaryTQFT3.OfFunctor

/-!
# Dijkgraaf–Witten theory in vector form

For a finite group and a 3-cocycle the theory of Dijkgraaf and Witten is a unitary theory with
values in Hilbert spaces.  In vector form the space of the 2-sphere is a line and the number of
the 3-sphere is `1 / |G|`.

## Main result

* `FurtherTheory.FunctorForm.exists_gaugeTheory`.
-/

open CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FunctorForm

/-- The theory of Dijkgraaf and Witten gives a strict unitary theory in vector form, with a line
on the 2-sphere and the number `1 / |G|` on the 3-sphere. -/
theorem exists_gaugeTheory {G : Type} [Group G] [Finite G] (α : G → G → G → Circle)
    (hα : groupCohomology.IsMulCocycle₃B α) :
    ∃ T : UnitaryTQFT3, T.IsStrict ∧
      Module.finrank ℂ (T.H
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
          orientation := Manifold.sphereOrientation 2 }) = 1 ∧
      T.closedValue
        { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
          orientation := Manifold.sphereOrientation 3 } = (Nat.card G : ℂ)⁻¹ := by
  obtain ⟨hS, -, -, Z, e, -, hμ, hadj, hclosed⟩ :=
    FiniteGauge.dijkgraafWitten_isTQFT_three α hα
  choose c hc using fun S => (hS S).2
  let c' : ∀ S, InnerProductSpace.Core ℂ (Z.obj S) := fun S =>
    { inner := fun x y => (c S).inner (e S x) (e S y)
      conj_inner_symm := fun x y => (c S).conj_inner_symm _ _
      re_inner_nonneg := fun x => (c S).re_inner_nonneg _
      add_left := fun x y z => by rw [map_add]; exact (c S).add_left _ _ _
      smul_left := fun x y r => by rw [map_smul]; exact (c S).smul_left _ _ _
      definite := fun x hx => (e S).map_eq_zero_iff.1 ((c S).definite _ hx) }
  obtain ⟨h, hh, -⟩ := exists_isHilbertUnitary Z c'
    (fun S S' x x' y y' => hμ S S' _ _ _ (hc S) (hc S') (hc (S ⊗ S')) x x' y y')
    (fun {S S'} W x y => hadj W _ _ (hc S) (hc S') x y)
  refine ⟨ofFunctor hh, isStrict_ofFunctor hh, ?_, ?_⟩
  · exact (e _).finrank_eq.trans FiniteGauge.StateSpace₃.finrank_sphere
  · have hinv : FiniteGauge.IsDijkgraafWittenInvariant₃ α hα
        (Manifold.OverHalfSpace.orientation 3 (Manifold.sphereOrientation 3)) (Nat.card G : ℂ)⁻¹ :=
      ((FiniteGauge.isDijkgraafWittenInvariant₃_sphere_three_iff hα _).2 rfl).overHalfSpace
    have hW := (hclosed (BordismB.sphere 2)).2 _ hinv (one Z)
    change value Z ((Z.map (Hom.mk (BordismB.sphere 2))).hom (one Z)) = _
    rw [hW, map_smul, value_one, smul_eq_mul, mul_one]

end FurtherTheory.FunctorForm

end
