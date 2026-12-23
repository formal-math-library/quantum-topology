/-
The grading of a fusion category by the degrees of its simple objects, in two versions.
-/
import Canon.Published2.GradedFusion.Grading

/-!
# The decomposition of a fusion category by degrees of simple objects

A function from the classes of simple objects of a fusion category to a group that is
multiplicative on products decomposes the category into full subcategories, one for each element
of the group. The library has two versions of this decomposition.

* `TensorCat.Grading.ofSimpleClassDegree` asks that `deg z = deg x * deg y` whenever the fusion
  multiplicity of `z` in `x ⊗ y` is not zero, and takes as objects of degree `g` those all of
  whose simple constituents have degree `g`.
* `Published2.GradedFusion.grading` asks the same for each simple direct summand of the product,
  and takes as objects of degree `g` the direct sums of simple objects of degree `g`.

`Published.Links.GradingDecomposition.fusionGradingEquiv` shows that the two conditions on `deg`
are the same, and `Published.Links.GradingDecomposition.ofSimpleClassDegree_eq` that the two
gradings are equal.
-/

namespace Published.Links.GradingDecomposition

open CategoryTheory MonoidalCategory TensorCat Published2.GradedFusion

universe w w' v u

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A function on the classes of simple objects that is multiplicative on classes with a non-zero
fusion multiplicity is multiplicative on simple direct summands of products of simple objects. -/
theorem deg_mk_eq_mul_of_retract {deg : SimpleClass C → G}
    (hdeg : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
      deg z = deg x * deg y) (X Y Z : C) [Simple X] [Simple Y] [Simple Z]
    (h : Nonempty (Retract Z (X ⊗ Y))) :
    deg (SimpleClass.mk Z) = deg (SimpleClass.mk X) * deg (SimpleClass.mk Y) := by
  obtain ⟨r⟩ := h
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨eZ⟩ := SimpleClass.nonempty_out_mk_iso Z
  have := IsLocallyFinite.finite_hom (k := k) (SimpleClass.mk Z).out
    ((SimpleClass.mk X).out ⊗ (SimpleClass.mk Y).out)
  refine hdeg _ _ _ (Nat.pos_iff_ne_zero.1 (Module.finrank_pos_iff_exists_ne_zero.2
    ⟨eZ.hom ≫ r.i ≫ (eX ⊗ᵢ eY).inv, fun h0 => id_nonzero Z ?_⟩))
  have h1 : r.i = 0 := by
    rw [← cancel_epi eZ.hom, ← cancel_mono (eX ⊗ᵢ eY).inv, Category.assoc, h0]
    simp
  rw [← r.retract, h1, Limits.zero_comp]

/-- The functions on the classes of simple objects that are multiplicative on classes with a
non-zero fusion multiplicity are the same as the gradings `TensorCat.FusionGrading` of the fusion
category. -/
def fusionGradingEquiv :
    {deg : SimpleClass C → G // ∀ x y z : SimpleClass C,
      fusionCoeff k x.out y.out z.out ≠ 0 → deg z = deg x * deg y} ≃ FusionGrading k G C where
  toFun deg := ⟨deg.1, deg_mk_eq_mul_of_retract deg.2⟩
  invFun γ := ⟨γ.deg, deg_eq_mul_of_fusionCoeff γ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two gradings of a category with the same homogeneous objects are equal. -/
theorem grading_ext {γ δ : Grading G C} (h : γ.component = δ.component) : γ = δ := by
  cases γ
  cases δ
  cases h
  rfl

/-- **The two decompositions agree.** For a function `deg` on the classes of simple objects of a
fusion category that is multiplicative on products, the grading
`TensorCat.Grading.ofSimpleClassDegree` is equal to the grading `Published2.GradedFusion.grading` of
the same function. -/
theorem ofSimpleClassDegree_eq (deg : SimpleClass C → G)
    (hdeg : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
      deg z = deg x * deg y) :
    Grading.ofSimpleClassDegree k deg hdeg = grading (fusionGradingEquiv ⟨deg, hdeg⟩) :=
  grading_ext (component_ofSimpleClassDegree (fusionGradingEquiv ⟨deg, hdeg⟩))

/-- For each grading `γ` of a fusion category by degrees, the grading
`Published2.GradedFusion.grading` of `γ` is the grading `TensorCat.Grading.ofSimpleClassDegree` of
its degree function. -/
theorem grading_eq (γ : FusionGrading k G C) :
    grading γ = Grading.ofSimpleClassDegree k γ.deg (deg_eq_mul_of_fusionCoeff γ) :=
  (ofSimpleClassDegree_eq γ.deg (deg_eq_mul_of_fusionCoeff γ)).symm

end Published.Links.GradingDecomposition
