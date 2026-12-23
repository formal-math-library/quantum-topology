/-
The two constructions of the nerve of a category relative to a diagram.
-/
import Canon.Export.Higher.RelativeNerve
import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve

/-!
# Relative nerves

Over a chain `c₀ ⟶ ⋯ ⟶ cₘ` a simplex of `Canon.relativeNerve F` is a family of simplices of the
values `F cⱼ`, one for each initial segment of the chain.  A simplex of the official
`Export.relativeNerve F` is such a family for all the maps into `{0, …, m}`.  The initial segments
determine the others.

## Main definition

* `Published2.Links.HigherCategory.relativeNerveIso`: the isomorphism of the two simplicial sets.

## Main result

* `Published2.Links.HigherCategory.relativeNerveIso_hom_proj`: it keeps the chain.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace Published2.Links.HigherCategory

open Canon.RelativeNerve (Simplex initialIncl initialRestrict initialSegment)

variable {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u})

/-- The monotone map `θ` with its target cut off after the last value. -/
def cutoff {k n : SimplexCategory} (θ : k ⟶ n) : k ⟶ ⦋(θ.toOrderHom (Fin.last k.len) : ℕ)⦌ :=
  initialRestrict θ (Fin.last k.len)

/-- The map is its cut off version followed by the inclusion of the initial segment. -/
theorem cutoff_comp_initialSegment {k n : SimplexCategory} (θ : k ⟶ n) :
    cutoff θ ≫ initialSegment (θ.toOrderHom (Fin.last k.len)) = θ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

variable {F}

/-- The official simplex of a simplex given on the initial segments. -/
def toOfficial {n : SimplexCategory} (s : Simplex F n.len) : Export.RelativeNerveSimplex F n where
  chain := s.base
  family k θ := (F.obj (s.base.obj (θ.toOrderHom (Fin.last k.len)))).map (cutoff θ).op
    (s.fibre (θ.toOrderHom (Fin.last k.len)))
  compat k l ψ θ := by
    have h : (ψ ≫ θ).toOrderHom (Fin.last l.len) ≤ θ.toOrderHom (Fin.last k.len) :=
      θ.toOrderHom.monotone (Fin.le_last _)
    refine (NatTrans.naturality_apply (F.map (s.base.map (homOfLE h))) (cutoff (ψ ≫ θ)).op
      (s.fibre _)).trans ((congrArg _ (s.compat _ _ h)).trans ?_)
    exact ((F.obj _).map_comp_apply (initialIncl h).op (cutoff (ψ ≫ θ)).op _).symm.trans
      ((F.obj _).map_comp_apply (cutoff θ).op ψ.op _)

/-- The simplices of an official simplex on the initial segments. -/
def ofOfficial {n : SimplexCategory} (t : Export.RelativeNerveSimplex F n) : Simplex F n.len where
  base := t.chain
  fibre j := t.family ⦋(j : ℕ)⦌ (initialSegment j)
  compat i j h := t.compat ⦋(j : ℕ)⦌ ⦋(i : ℕ)⦌ (initialIncl h) (initialSegment j)

/-- A simplex is determined by the family on the initial segments. -/
theorem ofOfficial_toOfficial {n : SimplexCategory} (s : Simplex F n.len) :
    ofOfficial (toOfficial s) = s := by
  refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  exact (F.obj (s.base.obj j)).map_id_apply _ (s.fibre j)

/-- Equal maps into `{0, …, n}` have equal simplices. -/
theorem map_family_of_eq {n k : SimplexCategory} (t : Export.RelativeNerveSimplex F n)
    {θ' θ : k ⟶ n} (e : θ' = θ)
    (h : θ'.toOrderHom (Fin.last k.len) ≤ θ.toOrderHom (Fin.last k.len)) :
    (F.map (t.chain.map (homOfLE h))).app _ (t.family k θ') = t.family k θ := by
  subst e
  rw [show homOfLE h = 𝟙 _ from rfl, t.chain.map_id, F.map_id]
  rfl

/-- An official simplex is determined by its values on the initial segments. -/
theorem toOfficial_ofOfficial {n : SimplexCategory} (t : Export.RelativeNerveSimplex F n) :
    toOfficial (ofOfficial t) = t := by
  refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
  exact (t.compat _ k (cutoff θ) (initialSegment (θ.toOrderHom (Fin.last k.len)))).symm.trans
    (map_family_of_eq t (cutoff_comp_initialSegment θ) le_rfl)

variable (F) in
/-- **The relative nerves agree.**  For every diagram `F` of simplicial sets on a small category the
simplicial set `Canon.relativeNerve F` is isomorphic to the official `Export.relativeNerve F`. -/
def relativeNerveIso : Canon.relativeNerve F ≅ Export.relativeNerve F :=
  NatIso.ofComponents (fun n => Equiv.toIso
    { toFun := fun s => toOfficial (n := n.unop) s
      invFun := fun t => ofOfficial (n := n.unop) t
      left_inv := ofOfficial_toOfficial
      right_inv := toOfficial_ofOfficial }) fun {n m} u => by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine Export.RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k => funext fun θ => ?_))
    exact ((F.obj _).map_comp_apply (initialRestrict u.unop (θ.toOrderHom (Fin.last k.len))).op
      (cutoff θ).op _).symm

/-- The isomorphism keeps the chain in the category, which is the value of the official projection
`Export.relativeNerve.proj`. -/
@[simp]
theorem relativeNerveIso_hom_proj {m : SimplexCategoryᵒᵖ} (s : (Canon.relativeNerve F).obj m) :
    (Export.relativeNerve.proj F).app m ((relativeNerveIso F).hom.app m s) = s.base :=
  rfl

end Published2.Links.HigherCategory
