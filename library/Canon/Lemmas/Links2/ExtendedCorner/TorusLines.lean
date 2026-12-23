/-
The Maslov index of three lines in the first cohomology of the torus.
-/
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThreeLines
import Canon.Lemmas.Links2.ExtendedCorner.ClosedSurface

/-!
# Three lines of the torus

## Main statement

* `Published2.maslovIndexB_flatTorus`: the Maslov index of the lines of the two winding classes and
  of a third class, for the cup product form of the torus.
-/

open AlgebraicTopology BordismB Manifold.FlatTorus

namespace Published2

section Lines

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : Submodule ℝ V}

/-- The line of a vector `v` of the subspace `W`, as a subspace of `W`. -/
theorem submoduleOf_span_singleton {v : V} (hv : v ∈ W) :
    (Submodule.span ℝ {v}).submoduleOf W = Submodule.span ℝ {⟨v, hv⟩} := by
  ext w
  refine Submodule.mem_span_singleton.trans (Iff.trans ?_ Submodule.mem_span_singleton.symm)
  exact exists_congr fun t => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The Maslov index of the lines of `a`, `b` and `x • a + y • b` in a subspace with an alternating
form, for vectors `a` and `b` with `ω a b = 1`. -/
theorem maslovIndexB_submoduleOf_threeLines {ω : LinearMap.BilinForm ℝ W} (hω : ω.IsAlt) {a b : V}
    (ha : a ∈ W) (hb : b ∈ W) (hab : ω ⟨a, ha⟩ ⟨b, hb⟩ = 1) (x y : ℝ) :
    ω.maslovIndexB ((Submodule.span ℝ {a}).submoduleOf W) ((Submodule.span ℝ {b}).submoduleOf W)
      ((Submodule.span ℝ {x • a + y • b}).submoduleOf W) = SignType.sign (-(x * y)) := by
  rw [submoduleOf_span_singleton ha, submoduleOf_span_singleton hb,
    submoduleOf_span_singleton (W.add_mem (W.smul_mem x ha) (W.smul_mem y hb))]
  have h := BordismPresentation.SignatureLayer.maslovIndexB_threeLines hω
    (hab.trans_ne one_ne_zero) x y
  rw [← LinearMap.IsAlt.neg hω ⟨a, ha⟩ ⟨b, hb⟩, hab, mul_neg_one] at h
  exact h

end Lines

/-- The Maslov index of the lines of the first winding class, of the second winding class and of a
combination of both is the sign of minus the product of the two coefficients. -/
theorem maslovIndexB_flatTorus (x y : ℝ) :
    let L (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :=
      Submodule.submoduleOf (Submodule.span ℝ {v})
        (Bordism.interiorCohomology (ClosedBordism.toBordism flatTorus) 1)
    (Bordism.interiorCupForm (ClosedBordism.toBordism flatTorus)).maslovIndexB
      (L (windingClassOne ℝ)) (L (windingClassTwo ℝ))
      (L (x • windingClassOne ℝ + y • windingClassTwo ℝ)) = SignType.sign (-(x * y)) := by
  have h0 (a : singularCohomologyB ℝ (ClosedBordism.toBordism flatTorus).carrier ℝ 1) :
      a ∈ Bordism.interiorCohomology (ClosedBordism.toBordism flatTorus) 1 := by
    rw [interiorCohomology_eq_top]
    trivial
  have h1 := interiorCupForm_toBordism flatTorus (isIntersectionForm_flatTorus_periodForm ℝ)
  have h2 : (Bordism.interiorCupForm (ClosedBordism.toBordism flatTorus)).IsAlt :=
    fun a => (h1 a a).trans (periodForm_self ℝ _)
  have h3 := (h1 ⟨_, h0 (windingClassOne ℝ)⟩ ⟨_, h0 (windingClassTwo ℝ)⟩).trans
    (periodForm_windingClassOne_windingClassTwo ℝ)
  exact maslovIndexB_submoduleOf_threeLines h2 (h0 _) (h0 _) h3 x y

end Published2
