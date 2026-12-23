/-
The inclusion of the complement of a link into the complement of one of its components.
-/
import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Knot.TubeTopology

/-!
# The complement of a link inside the complement of a component

A link `L` in a 3-manifold lies over each of its components, so the complement of `L` is
contained in the complement of the `j`-th component.

* `Knot.Link.complementInclusion`: the inclusion of the complement of a link into the complement
  of its `j`-th component, as a continuous map.
* `Knot.Link.map_complementInclusion_meridianClass_of_ne`: the meridian of a tube around another
  component becomes trivial in the group of the `j`-th component, since it bounds a disc of the
  tube that does not meet the `j`-th component.
-/

open scoped Manifold
open Set unitInterval

namespace Knot

namespace Link

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} (L : Link (𝓡 3) M n)

/-- The inclusion of the complement of a link into the complement of one of its components. -/
def complementInclusion (j : Fin n) : C(L.complement, ↥(range (L j))ᶜ) where
  toFun x := ⟨x.1, fun ⟨t, ht⟩ => (L.mem_complement x.1).1 x.2 j t ht⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

variable {L}

/-- The meridian of a component of a link is null-homotopic in the complement of every other
component: it bounds a disc of the tube, which does not meet the other components. -/
theorem map_complementInclusion_meridianClass_of_ne (T : Tube L) {i j : Fin n} (hij : i ≠ j) :
    FundamentalGroup.map (L.complementInclusion j) (T.basePoint i) (T.meridianClass i) = 1 := by
  have hmem : ∀ w : ℂ, T i (0, w) ∈ (range (L j))ᶜ := by
    rintro w ⟨t, ht⟩
    rw [← T.core j t] at ht
    exact hij (T.injective ht).1.symm
  let D : ℂ → ↥(range (L j))ᶜ := fun w => ⟨T i (0, w), hmem w⟩
  have hD : Continuous D := Continuous.subtype_mk ((T.continuous i).comp (by fun_prop)) _
  have hc : Path.Homotopic Tube.circleLoop (Path.refl (1 : ℂ)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hy : L.complementInclusion j (T.basePoint i) = D 1 := rfl
  have h1 : ((T.torusLoop i 1 0).map (L.complementInclusion j).continuous).Homotopic
      (Path.refl _) := by
    have h2 := hc.map ⟨D, hD⟩
    have e1 : (T.torusLoop i 1 0).map (L.complementInclusion j).continuous =
        (Tube.circleLoop.map hD).cast hy hy := by
      refine Path.ext (funext fun s => Subtype.ext ?_)
      show T i (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
        T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
      simp
    have e2 : Path.refl (L.complementInclusion j (T.basePoint i)) =
        ((Path.refl (1 : ℂ)).map hD).cast hy hy :=
      Path.ext (funext fun s => rfl)
    rw [e1, e2]
    exact h2
  exact Quotient.sound h1

end Link

end Knot
