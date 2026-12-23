import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherTheory.ProjectiveLine.RiemannSphere
import Canon.Lemmas.GromovWitten.PointSurface.OpenSets
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# Morphisms to the projective line as holomorphic maps to the sphere

A morphism from a proper curve with at most nodes to the projective line is a holomorphic map from
the surface of the complex points of the curve to the Riemann sphere.

## Main results

* `GromovWitten.IsPointSurface.exists_sphereMap`: the map of a morphism.
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StatementNotions

/-- The inverse of a number `t` is the point of the second chart with coordinate `t`. -/
theorem lineSphere_sphereInv (t : ℂ) :
    lineSphere (sphereInv t) = ((lineHomeomorph 1).symm t).1 := by
  by_cases ht : t = 0
  · subst ht
    rw [sphereInv_zero]
    rfl
  · rw [sphereInv_coe_of_ne ht, lineSphere_coe, ← lineHomeomorph_one_symm_inv (inv_ne_zero ht),
      inv_inv]

end StatementNotions

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n} {X Y : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- The value of a regular function at the image of a point. -/
theorem evalOrZero_map (φ : X ⟶ Y) {p : analyticPoints X} {U : Y.left.Opens} (s : Γ(Y.left, U))
    (hp : FurtherTheory.AnalyticPoints.map φ p ∈ pointsIn U) :
    evalOrZero s (FurtherTheory.AnalyticPoints.map φ p) = evalOrZero (φ.left.app U s) p := by
  rw [evalOrZero_of_mem _ hp, FurtherTheory.AnalyticPoints.evalHom_map,
    evalOrZero_of_mem _ (FurtherTheory.AnalyticPoints.map_mem_pointsIn.1 hp)]

/-- The coordinate of the image of a point is the value of the inverse image of the coordinate. -/
theorem lineCoord_map (φ : X ⟶ projectiveLine ℂ) {i : Fin 2} {p : analyticPoints X}
    (hp : FurtherTheory.AnalyticPoints.map φ p ∈ pointsIn (X := projectiveLine ℂ) (lineChart i)) :
    lineCoord i (FurtherTheory.AnalyticPoints.map φ p) =
      evalOrZero (φ.left.app (lineChart i) (lineRatio i)) p :=
  evalOrZero_map φ (lineRatio i) hp

/-- A morphism from a curve with at most nodes to the projective line is a holomorphic map from the
surface of its complex points to the sphere. -/
theorem IsPointSurface.exists_sphereMap [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (φ : X ⟶ projectiveLine ℂ) :
    ∃ f : N.carrier → OnePoint ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
      ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left := by
  refine ⟨fun x => lineSphere.symm (FurtherTheory.AnalyticPoints.map φ (q x)), fun x => ?_,
    fun x => congrArg toHom (lineSphere.apply_symm_apply _)⟩
  have key (i : Fin 2) (hx : FurtherTheory.AnalyticPoints.map φ (q x) ∈
      pointsIn (X := projectiveLine ℂ) (lineChart i)) (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ)
      (he : e ∈ atlas ℂ (OnePoint ℂ)) (ht : e.target = univ)
      (hs : ∀ t, lineSphere (e.symm t) = ((lineHomeomorph i).symm t).1) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun x => lineSphere.symm (FurtherTheory.AnalyticPoints.map φ (q x))) x := by
    obtain ⟨F, -, hF⟩ := h.exists_function (φ.left.app (lineChart i) (lineRatio i))
    have h1 := (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ)) he (ht.ge trivial)).comp x (hF x hx).1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(h.isOpen_preimage_and_finite hX (φ.left ⁻¹ᵁ lineChart i)).1.mem_nhds hx]
      with y hy
    have hy' := FurtherTheory.AnalyticPoints.map_mem_pointsIn.2 hy
    refine lineSphere.symm_apply_eq.2 (Eq.trans ?_ (hs (F y)).symm)
    rw [(hF y hy).2, ← lineCoord_map φ hy']
    exact ((linePointsChart i).left_inv hy').symm
  obtain hx | hx := mem_lineChart_zero_or_one (FurtherTheory.AnalyticPoints.map φ (q x))
  · exact key 0 hx chartZero chartZero_mem_atlas chartZero_target lineSphere_coe
  · exact key 1 hx chartInfty chartInfty_mem_atlas chartInfty_target lineSphere_sphereInv

end GromovWitten
