import Canon.Lemmas.Manifold.Propagator.Faces
import Canon.Topology.ConfigurationSpace.Maps

/-!
# Pairs of distinct finite points

`Manifold.finitePairs e` is the set of pairs of distinct points of a three-manifold `M` both of
which differ from the point at infinity `e 0`.  It is the configuration space of two points of `M`
without this point.

## Main results

* `Published2.Links.FinitePairs.homeomorph`: the homeomorphism with the configuration space.
* `Published2.Links.FinitePairs.homeomorph_apply`: its values.
-/

noncomputable section

namespace Published2.Links.FinitePairs

variable {M : Type*} [TopologicalSpace M]

/-- **Pairs of distinct finite points.** They form the configuration space of the injective maps
from a set of two elements to `M` without the point at infinity `e 0`. -/
def homeomorph (e : EuclideanSpace ℝ (Fin 3) → M) :
    Manifold.finitePairs e ≃ₜ TopCat.configurationSpace (Fin 2) {x : M // x ≠ e 0} where
  toFun p := ⟨![⟨p.1.1, p.2.2.1⟩, ⟨p.1.2, p.2.2.2⟩], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p.2.1, p.2.1.symm]⟩
  invFun f := ⟨(f.1 0, f.1 1), fun h => by simpa using f.2 (Subtype.ext h), (f.1 0).2, (f.1 1).2⟩
  left_inv _ := rfl
  right_inv f := Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (.prodMk ?_ ?_) _
    · exact continuous_subtype_val.comp ((continuous_apply 0).comp continuous_subtype_val)
    · exact continuous_subtype_val.comp ((continuous_apply 1).comp continuous_subtype_val)

/-- The configuration of a pair consists of its two points, in their order. -/
theorem homeomorph_apply (e : EuclideanSpace ℝ (Fin 3) → M) (p : Manifold.finitePairs e) :
    (((homeomorph e p).1 0 : M), ((homeomorph e p).1 1 : M)) = p :=
  rfl

end Published2.Links.FinitePairs

end
