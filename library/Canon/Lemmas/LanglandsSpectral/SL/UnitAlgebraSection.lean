import Canon.Lemmas.DerivedGeometry.DG.UnitSection
import Canon.Lemmas.LanglandsSpectral.SL.UnitPowerMaps

/-!
# The algebras as commutative algebras over themselves

Every semifree algebra is a commutative algebra in the modules over itself: at a pointed finite
set it is the tuple of copies of the algebra, along a pointed map the products over the fibres.
This is strict and natural in the simplices of maps of algebras, so it is a section of the family
of modules over semifree algebras and pointed finite sets: the structure sheaves of the affines,
as algebras.

## Main definitions and results

* `LanglandsSpectral.UnitPower.section_ k`: the section.
* `LanglandsSpectral.UnitPower.section_comp_proj`: it is one.
* `LanglandsSpectral.UnitPower.isCoCartesianEdge_section`: all its edges are coCartesian, the
  algebra being the tensor product of any copies of itself over itself.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace LanglandsSpectral.UnitPower

variable {k : Type u} [CommRing k]

/-- A simplex of maps of algebras and a pointed map give one of maps of the powers. -/
def powerPart (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) {p q : ℕ}
    (γ : FinPtd.of.{u} p ⟶ FinPtd.of q) :
    sHom (tensorForms R.1) (tensorForms S.1) ⟶ sHom (tuple R p).forms (tuple S q).forms where
  app d := ↾fun G =>
    { app := fun n θ => levelHom (G.app n θ) γ
      naturality := fun {n n'} f θ => by
        show (tuple R p).levelMap f ≫ levelHom (G.app n' (θ ≫ f)) γ =
          levelHom (G.app n θ) γ ≫ (tuple S q).levelMap f
        rw [levelMap_eq_levelHom, levelMap_eq_levelHom, levelHom_comp, levelHom_comp,
          Category.id_comp, Category.comp_id]
        exact congrArg (fun σ => levelHom σ γ) (G.naturality f θ) }
  naturality _ _ _ := rfl

/-- The maps of powers of a simplex of maps of semifree algebras. -/
def powerMaps (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) {p q : ℕ}
    (γ : FinPtd.of.{u} p ⟶ FinPtd.of q) :
    (mapsUnderForms R.1 S.1 : SSet.{u}) ⟶ tupleMaps (tuple R p) (tuple S q) :=
  SSet.Subcomplex.lift ((mapsUnderForms R.1 S.1).ι ≫ powerPart R S γ) (by
    rintro d _ ⟨⟨G, hG⟩, rfl⟩
    exact hG)

/-- A pointed map, in the universe of the algebras. -/
abbrev indexMap {a b : FinPtd.{u + 1}} (f : a ⟶ b) : FinPtd.of.{u} a.card ⟶ FinPtd.of b.card :=
  f

variable {J : Type u} [LinearOrder J]
  (T : EnrichedFunctor SSet.{u} (SimplicialThickening J) (semifreeAlgebras k).Obj)
  (y : J ⥤ FinPtd.{u + 1})

/-- The pointed map of a path. -/
abbrev pathMap {i j : SimplicialThickening J} {d : SimplexCategoryᵒᵖ}
    (σ : (i ⟶[SSet] j).obj d) :
    FinPtd.of.{u} (y.obj i.as).card ⟶ FinPtd.of (y.obj j.as).card :=
  indexMap (y.map (homOfLE (SimplicialThickening.Path.le
    ((show ComposableArrows (i ⟶ j) d.unop.len from σ).obj 0))))

/-- The simplicial functor of powers of a simplex of algebras and a chain of pointed sets. -/
def simplex : EnrichedFunctor SSet.{u} (SimplicialThickening J) (moduleTuples k).Obj where
  obj i := tuple (T.obj i) (y.obj i.as).card
  map i j :=
    { app := fun d => ↾fun σ => (powerMaps _ _ (pathMap y σ)).app d ((T.map i j).app d σ)
      naturality := fun {d d'} φ => by
        ext σ
        exact congrArg ((powerMaps _ _ _).app d') (NatTrans.naturality_apply (T.map i j) φ σ) }
  map_id i := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    have hT := congrArg (fun φ => φ.app d PUnit.unit) (T.map_id i)
    change levelHom (((T.map i i).app d ((eId SSet i).app d PUnit.unit)).1.app n θ) _ = _
    rw [show ((T.map i i).app d ((eId SSet i).app d PUnit.unit)) = _ from hT]
    exact (congrArg (fun γ => levelHom _ (indexMap γ)) (y.map_id i.as)).trans levelHom_id
  map_comp i j l := by
    ext d ⟨σ, τ⟩
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    have hT := congrArg (fun φ => φ.app d (σ, τ)) (T.map_comp i j l)
    change levelHom (((T.map i l).app d ((eComp SSet i j l).app d (σ, τ))).1.app n θ) _ =
      levelHom (((T.map i j).app d σ).1.app n θ) (pathMap y σ) ≫
        levelHom (((T.map j l).app d τ).1.app n θ) (pathMap y τ)
    refine Eq.trans ?_ (levelHom_comp _ _ _ _).symm
    rw [show ((T.map i l).app d ((eComp SSet i j l).app d (σ, τ))) = _ from hT]
    exact congrArg (fun γ => levelHom _ (indexMap γ)) (y.map_comp _ _)

variable (k)

/-- The section of the algebras as algebras over themselves. -/
def section_ : DGAlgebra k ⊗ NFin.{u + 1} ⟶ moduleFamily k where
  app d := ↾fun x => simplex (show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1)))) (semifreeAlgebras k).Obj from x.1)
    (CoherentNerve.down.{u} _ ⋙ (show ComposableArrows FinPtd.{u + 1} d.unop.len from x.2))
  naturality d d' g := by
    ext x
    refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
    rfl

/-- It lies over the identity of the algebras. -/
theorem section_toAlgebra : section_ k ≫ moduleFamilyToAlgebra k = fst _ _ := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext d σ
  rfl

/-- It lies over the identity of the pointed finite sets. -/
theorem section_toNFin : section_ k ≫ moduleFamilyToNFin k = snd _ _ := by
  ext d x
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying
    (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj from (section_ k).app d x)).map
    (CoherentNerve.edgePath _ _
      (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr (leOfHom f)))) = _
  rw [CoherentNerve.underlying_map]
  rfl

/-- It is a section of the family. -/
theorem section_comp_proj : section_ k ≫ moduleFamilyProj k = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, moduleFamilyProj, lift_fst, section_toAlgebra, Category.id_comp])
    (by rw [Category.assoc, moduleFamilyProj, lift_snd, section_toNFin, Category.id_comp])

variable {k}

/-- A map of powers is strictly coCartesian: there is one tuple of generators over each
position. -/
theorem isStrictlyCoCartesianPair_of_eq_levelHom {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {p q : ℕ} (γ : FinPtd.of.{u} p ⟶ FinPtd.of q)
    (e : @Quiver.Hom (moduleTuples k).Obj _ (tuple R p) (tuple S q))
    (he : ∀ n, ∃ σ, e.1.app n = levelHom σ γ) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) e := by
  refine isStrictlyCoCartesianPair_of_genTuple e (fun n j =>
    { toFun := fun _ _ => PUnit.unit, invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }) fun n j i => ?_
  obtain ⟨σ, hσ⟩ := he n
  generalize hg : e.1.app n = g
  rw [hσ] at hg
  subst hg
  refine DGModule.Homog.ext ?_ (toFun_levelHom σ γ j _)
  show ∑ a ∈ fibre γ j, _ = (0 : ℤ)
  refine Finset.sum_eq_zero fun a _ => ?_
  unfold genTuple
  split <;> rfl

/-- The section sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_section [Algebra ℚ k] (e : (DGAlgebra k ⊗ NFin.{u + 1}) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((section_ k).app _ e) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := (section_ k).app _ e
  let y : ComposableArrows FinPtd.{u + 1} 1 := e.2
  let f := (CoherentNerve.underlying T).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  let T₀ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e.1
  have hf : ∀ n, ∃ σ, f.1.app n = levelHom σ (indexMap (y.map' 0 1)) := fun n => by
    refine ⟨((CoherentNerve.underlying T₀).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1.app n, ?_⟩
    show ((CoherentNerve.underlying T).map _).1.app n = _
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    rfl
  have h := CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_of_eq_levelHom _ f hf)
  have hT : (section_ k).app _ e = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f) := CoherentNerve.eq_ofOrderFunctor_mk₁ T
  rw [hT]
  exact h

end LanglandsSpectral.UnitPower
