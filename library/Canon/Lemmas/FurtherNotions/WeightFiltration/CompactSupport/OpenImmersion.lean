/-
Regular maps to the one-point compactification of an open subvariety.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Preimage

/-!
# Regular maps to the one-point compactification of an open subvariety

Let `U` be an open subscheme of a complex variety `X`.  The map `X(ℂ)⁺ → U(ℂ)⁺` of the one-point
compactifications collapses everything outside `U` to the point at infinity.  A continuous regular
map of a smooth projective variety to `X(ℂ)⁺` becomes a regular map to `U(ℂ)⁺`.

## Main results

* `FurtherNotions.WeightFiltration.isRegularToOnePoint_of_isOpenImmersion`
-/

open CategoryTheory AlgebraicGeometry Module.Grassmannian FurtherTheory
open FurtherTheory.AnalyticPoints (map_mem_pointsIn evalHom_map range_map_eq_pointsIn)
open StatementNotions.SchemePoints

namespace FurtherNotions.WeightFiltration

attribute [local instance] classicalTopology

/-- The value of a regular function of an open subscheme at a point is its value as a function on
the image. -/
theorem evalHom_map_appIso_inv {X Y : Over (Spec (.of ℂ))} (u : Y ⟶ X) [IsOpenImmersion u.left]
    {V : Y.left.Opens} (s : Γ(Y.left, V)) (p : analyticPoints Y) (hp : p ∈ pointsIn V)
    (h : AnalyticPoints.map u p ∈ pointsIn (u.left ''ᵁ V)) :
    evalHom (AnalyticPoints.map u p) h ((u.left.appIso V).inv s) = evalHom p hp s := by
  rw [evalHom_map]
  exact (congrArg (fun φ => evalHom p (map_mem_pointsIn.1 h) (φ.hom s))
    (Scheme.Hom.appIso_inv_app u.left V)).trans
    (evalHom_res (u.left.preimage_image_eq V).le p _ s)

/-- A continuous regular map to the one-point compactification of the points of `X` stays regular
when everything outside an open subscheme `Y` is collapsed to the point at infinity. -/
theorem isRegularToOnePoint_of_isOpenImmersion {X Y : Scheme.{0}} (π : X ⟶ Spec (.of ℂ))
    [IsSeparated π] [LocallyOfFiniteType π] {S : SmoothProjectiveVariety} (u : Y ⟶ X)
    [IsOpenImmersion u]
    {f : OnePoint (analyticPoints (Over.mk π)) → OnePoint (analyticPoints (Over.mk (u ≫ π)))}
    (h1 : ∀ p : analyticPoints (Over.mk (u ≫ π)),
      f (AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u) p :
        analyticPoints (Over.mk π)) = p)
    (h2 : ∀ x ∉ Set.range fun p : analyticPoints (Over.mk (u ≫ π)) =>
      (AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u) p :
        OnePoint (analyticPoints (Over.mk π))), f x = OnePoint.infty)
    {ε : S.points → OnePoint (analyticPoints (Over.mk π))} (hε : IsRegularToOnePoint π S ε)
    (hc : Continuous ε) : IsRegularToOnePoint (u ≫ π) S (fun x => f (ε x)) := by
  have : IsOpenImmersion (Over.homMk (U := Over.mk (u ≫ π)) (V := Over.mk π) u).left :=
    inferInstanceAs (IsOpenImmersion u)
  have hf : ∀ {x} {q : analyticPoints (Over.mk (u ≫ π))}, f x = q →
      x = (AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u) q :
        analyticPoints (Over.mk π)) := by
    intro x q h
    by_cases hx : x ∈ Set.range fun p : analyticPoints (Over.mk (u ≫ π)) =>
        (AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u) p :
          OnePoint (analyticPoints (Over.mk π)))
    · obtain ⟨p, rfl⟩ := hx
      rw [OnePoint.coe_injective ((h1 p).symm.trans h)]
    · exact absurd ((h2 x hx).symm.trans h) (OnePoint.infty_ne_coe q)
  have hr := range_map_eq_pointsIn (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u rfl)
  refine ⟨?_, fun y q hy V s hq => ?_⟩
  · convert isZariskiClosedPair_notMem_pointsIn hε hc u.opensRange using 2
    ext y
    refine ⟨fun hy => ?_, fun hy => h2 _ fun ⟨p, hp⟩ => hy ⟨_, hr.le ⟨p, rfl⟩, hp⟩⟩
    rintro ⟨_, hp, h⟩
    obtain ⟨p, rfl⟩ := hr.ge hp
    exact OnePoint.coe_ne_infty p ((h1 p).symm.trans ((congrArg f h).trans hy))
  · have hV : ∀ p : analyticPoints (Over.mk (u ≫ π)), p ∈ pointsIn V →
        AnalyticPoints.map (X := Over.mk (u ≫ π)) (Y := Over.mk π) (Over.homMk u) p ∈
          pointsIn (X := Over.mk π) (u ''ᵁ V) := fun p hp =>
      map_mem_pointsIn.2 ((u.preimage_image_eq V).symm ▸ hp)
    obtain ⟨P, Q, hQ, hPQ⟩ := hε.2 y _ (hf hy) (u ''ᵁ V) ((u.appIso V).inv s) (hV q hq)
    refine ⟨P, Q, hQ, fun z q' hz hq' φ ψ hφ hψ => ?_⟩
    rw [← hPQ z _ (hf hz) (hV q' hq') φ ψ hφ hψ]
    exact congrArg _ (((eval_eq_evalHom _ _ _).trans (evalHom_map_appIso_inv (X := Over.mk π)
      (Y := Over.mk (u ≫ π)) (Over.homMk u rfl) s q' hq' (hV q' hq')).symm).trans
        (eval_eq_evalHom _ _ _).symm)

end FurtherNotions.WeightFiltration
