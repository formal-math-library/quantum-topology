/-
Lemmas only: maps of the torus up to homotopy, and the conjugation of the solid torus.
-/
import Canon.Lemmas.Topology.SolidTorusExtension
import Canon.Lemmas.Topology.TorusExponential

/-!
# Maps of the torus up to homotopy

Both coordinates of a self-map of the torus are monomials times exponentials, and the exponents
shrink to zero.  So the map is homotopic to a monomial map.

## Main results

* `FurtherProofs.LensRecognition.exists_homotopic_monomialMap`
* `FurtherProofs.LensRecognition.exists_conj_solidTorus`: conjugation in the disc factor.
-/

noncomputable section

open Metric SolidTorusExtension

namespace FurtherProofs.LensRecognition

/-- A self-map of the torus is homotopic to a monomial map. -/
theorem exists_homotopic_monomialMap (g : C(Circle × Circle, Circle × Circle)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, g.Homotopic (Torus.monomialMap A) := by
  obtain ⟨G, hG⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.fst.comp g)
  obtain ⟨H, hH⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp (ContinuousMap.snd.comp g)
  refine ⟨!![Circle.degree ((ContinuousMap.fst.comp g).comp Torus.loopFst),
      Circle.degree ((ContinuousMap.fst.comp g).comp Torus.loopSnd);
      Circle.degree ((ContinuousMap.snd.comp g).comp Torus.loopFst),
      Circle.degree ((ContinuousMap.snd.comp g).comp Torus.loopSnd)], .symm ⟨?_⟩⟩
  set A : Matrix (Fin 2) (Fin 2) ℤ := !![_, _; _, _] with hA
  exact
    { toFun := fun p => Torus.monomialMap A p.2 *
        (Circle.exp ((p.1 : ℝ) * G p.2), Circle.exp ((p.1 : ℝ) * H p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by
        refine Prod.ext ?_ ?_
        · refine Eq.trans ?_ (hG x).symm
          simp [Torus.monomialMap_apply, hA]
        · refine Eq.trans ?_ (hH x).symm
          simp [Torus.monomialMap_apply, hA] }

/-- Conjugation in the disc is a homeomorphism of the solid torus. -/
theorem exists_conj_solidTorus :
    ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      ∀ u v : Circle, σ (circleToDisc u, v) = (circleToDisc u⁻¹, v) :=
  ⟨(Complex.conjLIE.toHomeomorph.subtype fun z => by simp).prodCongr (Homeomorph.refl _),
    fun u v => Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj u).symm) rfl⟩

end FurtherProofs.LensRecognition
