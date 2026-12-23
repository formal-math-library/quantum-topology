/-
The three-torus as a closed oriented manifold, with classes of prescribed value on a loop.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.RibbonGraph.VoidComplement

/-!
# Classes of the first cohomology of the three-torus

* `Published3.orientedThreeTorus`: the torus `ℝ³/ℤ³` with its standard orientation.
* `Published3.torusLoop`: the loop of the torus that runs once around its first factor.
* `Published3.exists_evalLoop_torusLoop`: for every `c` there is a class with the value `c` on this
  loop.
-/

noncomputable section

namespace Published3

open AlgebraicTopology

/-- The torus `ℝ³/ℤ³` with its standard orientation. -/
def orientedThreeTorus : BordismB.ClosedOrientedManifold 3 where
  carrier := Manifold.FlatTorus 3
  orientation := Manifold.FlatTorus.orientation 3

/-- The loop of the torus that runs once around its first factor. -/
def torusLoop : Path (0 : Manifold.FlatTorus 3) 0 where
  toFun t := Manifold.FlatTorus.proj ((t : ℝ) • EuclideanSpace.single 0 1)
  continuous_toFun := Manifold.FlatTorus.isLocalHomeomorph_proj.continuous.comp (by fun_prop)
  source' := by simp [Manifold.FlatTorus.proj_zero]
  target' := by
    rw [← Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.proj_eq_proj_iff]
    intro i
    by_cases h : i = 0
    · subst h
      exact ⟨-1, by simp⟩
    · exact ⟨0, by simp [h]⟩

/-- For every `c` the torus has a class of the first cohomology with the value `c` on the loop
around the first factor. -/
theorem exists_evalLoop_torusLoop {A : Type*} [AddCommGroup A] (c : A) :
    ∃ w : singularCohomologyB ℤ (Manifold.FlatTorus 3) A 1,
      singularCohomologyB.evalLoop ℤ A torusLoop w = c := by
  obtain ⟨w₀, -, hc, -⟩ := exists_kronecker_circle_eq ℤ c
  let f : C(Manifold.FlatTorus 3, Circle) :=
    ⟨fun q => AddCircle.toCircle (q 0), AddCircle.continuous_toCircle.comp (continuous_apply 0)⟩
  refine ⟨singularCohomologyB.map ℤ _ 1 f w₀, ?_⟩
  rw [singularCohomologyB.evalLoop_map, ← hc]
  refine singularCohomologyB.evalLoop_congr _ _ (fun s => ?_) w₀
  change AddCircle.toCircle ((((s : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 :
    ℝ) : AddCircle (1 : ℝ)) = Circle.exp (0 + ((1 : ℤ) : ℝ) * s * (2 * Real.pi))
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  simp
  ring

end Published3

end
