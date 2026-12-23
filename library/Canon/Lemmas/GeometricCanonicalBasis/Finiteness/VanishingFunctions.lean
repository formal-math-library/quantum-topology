import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Lattice

/-!
# The sheaf of functions that vanish over a closed subset

Let `Z` be a subset of a scheme `X` and `M` a topological abelian group. The continuous functions
with values in `M` that vanish over `Z` form a sheaf on the pro-étale site of `X`. If `Z` is closed
and `M` discrete, then this sheaf is the extension by zero of the constant sheaf `M` on the
complement of `Z`.

## Main definitions

* `vanishingFunctions`: the functions on an object of the site.
* `vanishingSheaf`: the sheaf.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}} (Z : Set X) (M : Type) [TopologicalSpace M] [AddCommGroup M]
  [IsTopologicalAddGroup M]

/-- The continuous functions with values in `M` on an object of the pro-étale site that vanish over
`Z`. -/
def vanishingFunctions (U : X.ProEt) : AddSubgroup C(U.left, M) where
  carrier := {f | ∀ x, U.hom x ∈ Z → f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  neg_mem' hf x hx := by simp [hf x hx]

variable {Z M} in
/-- The restriction of a function that vanishes over `Z`. -/
theorem comp_mem_vanishingFunctions {U V : X.ProEt} (i : V ⟶ U) {f : C(U.left, M)}
    (hf : f ∈ vanishingFunctions Z M U) : f.comp i.left.base.hom ∈ vanishingFunctions Z M V :=
  fun x hx ↦ hf (i.left x) (by
    have h : i.left ≫ U.hom = V.hom := Over.w i.hom
    rwa [← Scheme.Hom.comp_apply, h])

/-- The sheaf on the pro-étale site of the continuous functions with values in `M` that vanish over
`Z`. -/
def vanishingSheaf : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} where
  obj :=
    { obj U := .of (ULift.{u + 1} (vanishingFunctions Z M U.unop))
      map i := AddCommGrpCat.ofHom
        { toFun f := ⟨⟨_, comp_mem_vanishingFunctions i.unop f.down.2⟩⟩
          map_zero' := rfl
          map_add' _ _ := rfl } }
  property := by
    refine (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).2 ?_
    rw [isSheaf_iff_isSheaf_of_type]
    let F := (Scheme.ProEt.forget X ⋙ Over.forget _).op ⋙ continuousMapPresheaf.{0, u} M
    let G : Subfunctor F :=
      { obj U := (vanishingFunctions Z M U.unop : Set C(U.unop.left, M))
        map i _ hf := comp_mem_vanishingFunctions i.unop hf }
    have hF : Presieve.IsSheaf (Scheme.ProEt.topology X) F :=
      (Scheme.ProEt.forget X ⋙ Over.forget _).op_comp_isSheaf_of_isSheaf_type
        (Scheme.ProEt.topology X) (K := Scheme.proetaleTopology) (Presieve.isSheaf_of_le _
          Scheme.proetaleTopology_le_fpqcTopology ((isSheaf_iff_isSheaf_of_type _ _).1
            (isSheaf_fpqcTopology_continuousMapPresheaf M)))
    refine (Presieve.isSheaf_comp_uliftFunctor_iff _).2 ((G.isSheaf_iff hF).2 fun U f hf x hx ↦ ?_)
    obtain ⟨V, i, hi, y, rfl⟩ := exists_mem_range_of_mem_topology hf x
    refine hi y ?_
    have h : i.left ≫ U.unop.hom = V.hom := Over.w i.hom
    rwa [← h, Scheme.Hom.comp_apply]

end ComparisonTheorems.GeometricCanonicalBasis
