import Canon.Published2.StructuredTangle.Map
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Labelled tangles are tangles with a structure

`TangleGeneral.Labels.LabelledSimplex` labels all points of a family of tangles by one map to the
space `P` over the Grassmannian. `Published2.StructuredTangle.Simplex` lifts the Gauss map of each
member of the family to `P`, such that the lifts are jointly continuous.

## Main definitions

* `Published2.Links.StructuredTangle.simplexEquiv`: the labelled families are the families with a
  structure.
* `Published2.Links.StructuredTangle.spaceIso`: the two multisimplicial spaces are isomorphic.

## Main results

* `Published2.Links.StructuredTangle.simplexEquiv_spatial`,
  `Published2.Links.StructuredTangle.simplexEquiv_reindex`
* `Published2.Links.StructuredTangle.map_comp_spaceIso_hom`
-/

open CategoryTheory HigherBord HigherTangle TangleGeneral.Labels Published2.StructuredTangle

attribute [local instance] RealGrassmannian.topology

namespace Published2.Links.StructuredTangle

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}

/-- The families of tangles with labels in `P` are the families of tangles with a `P`-structure: the
label of a point of a member is the value of the lift of this member at the point. -/
noncomputable def simplexEquiv {k : Fin (e + n) → ℕ} {l : ℕ} :
    LabelledSimplex a k l ≃ Simplex a k l where
  toFun σ :=
    { toPBordSimplex := σ.toPBordSimplex
      struct s :=
        { isSubmanifold := σ.isSubmanifold s
          lift := σ.label.comp ⟨fun x => ⟨(x.1, s), x.2⟩, by fun_prop⟩
          lift_gauss x := σ.toSubmodule_label ⟨(x.1, s), x.2⟩ }
      continuous_struct := σ.label.continuous }
  invFun σ :=
    { toPBordSimplex := σ.toPBordSimplex
      isSubmanifold s := (σ.struct s).isSubmanifold
      label := ⟨_, σ.continuous_struct⟩
      toSubmodule_label q := (σ.struct q.1.2).lift_gauss ⟨q.1.1, q.2⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The pullback of a labelled family is the action of a map of simplices on the space of tangles
with a `P`-structure. -/
theorem simplexEquiv_spatial {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategory}
    (f : L' ⟶ L) (σ : LabelledSimplex a (fun i => (K.unop i).len) L.len) :
    simplexEquiv (σ.spatial f.toOrderHom) = ((space a).obj K).map f.op (simplexEquiv σ) :=
  rfl

/-- The restriction of a labelled family to selected intervals is the action of the maps of indices
on the space of tangles with a `P`-structure. -/
theorem simplexEquiv_reindex {K K' : Fin (e + n) → SimplexCategory} (g : K' ⟶ K)
    {L : SimplexCategory} (σ : LabelledSimplex a (fun i => (K i).len) L.len) :
    simplexEquiv (σ.reindex fun i => (g i).toOrderHom) =
      ((space a).map g.op).app (.op L) (simplexEquiv σ) :=
  rfl

variable (a) in
/-- The multisimplicial space of tangles with labels in `P` is isomorphic to that of tangles with a
`P`-structure. -/
noncomputable def spaceIso : Labelled a ≅ space a :=
  NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => simplexEquiv.toIso

/-- The two maps of spaces of tangles given by a map over the Grassmannian agree. -/
theorem map_comp_spaceIso_hom (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) :
    Labelled.map f hf ≫ (spaceIso a').hom =
      (spaceIso a).hom ≫ map f (ContinuousMap.ext hf) :=
  rfl

end Published2.Links.StructuredTangle
