import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.LocalSystem
import Canon.Lemmas.InfinityCat.CoherentApexNerve
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.InitialDegenerateEdge
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# A space is the colimit of itself

In the coherent nerve of Kan complexes the degenerate edge at a vertex is coCartesian over a
point, since an identity is strictly coCartesian; so every vertex is the colimit of the diagram
with one vertex and that value.

## Main results

* `KanNerveConstColimit.isColimitCocone_const`, `KanNerveConstColimit.exists_isColimitCocone`.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace KanNerveConstColimit

/-- A category with one object and one morphism, with small morphisms. -/
abbrev OneObj : Type (u + 1) :=
  InducedCategory (Discrete PUnit.{1}) fun _ : PUnit.{u + 2} => (⟨⟨⟩⟩ : Discrete PUnit.{1})

/-- The functor to the category with one object. -/
def toOneObj : (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) ⥤ OneObj.{u} where
  obj _ := PUnit.unit
  map _ := 𝟙 _

/-- The nerve of the category with one object receives one map from each simplicial set. -/
theorem hom_oneObj_ext (Z : SSet.{u + 1}) (f g : Z ⟶ nerve OneObj.{u}) : f = g := by
  ext d z
  refine ComposableArrows.ext (fun _ => rfl) fun _ _ => ?_
  exact InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The mapping objects of Kan complexes are Kan complexes. -/
instance kanComplex_sHom (A B : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    KanComplex (sHom A B) := by
  have := B.property
  show KanComplex ((ihom _).obj B.obj)
  infer_instance

/-- The functor to the category with one object is constant on edges. -/
theorem isConstantOnEdges_toOneObj : IsConstantOnEdges toOneObj.{u} := fun _ _ _ => rfl

/-- The map from the coherent nerve of Kan complexes to the point. -/
def toPoint : kanComplexNerve.{u} ⟶ nerve OneObj.{u} where
  app d := ↾fun S => toNerveApp isConstantOnEdges_toOneObj d.unop.len S
  naturality d d' θ := by
    ext S
    exact toNerveApp_naturality isConstantOnEdges_toOneObj θ.unop S

/-- The map to the point is an inner fibration. -/
theorem innerFibration_toPoint : InnerFibration toPoint.{u} := by
  have : kanComplexNerve.{u}.Quasicategory := CoherentNerve.quasicategory_simplicialNerve
  have hT : IsTerminal (nerve OneObj.{u}) :=
    IsTerminal.ofUniqueHom (fun Z => SSet.const (nerveEquiv.symm PUnit.unit)) fun Z f =>
      hom_oneObj_ext Z f _
  exact (quasicategory_iff_of_isTerminal toPoint hT).1 inferInstance

/-- A vertex of the coherent nerve of Kan complexes is the vertex of its value. -/
theorem eq_vertexOf (v : kanComplexNerve.{u} _⦋0⦌) : v = vertexOf (v.obj ⟨⟨0⟩⟩) := by
  have : Subsingleton (ULift.{u} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : w = Chains.id _ d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim ⟨0⟩ z ▸ (w.obj k).left⟩
  exact (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : _, (sHom A B).obj d))
    (map_app_id v _ d)).trans (vertexOf_sigma _ _ _ (Chains.id _ d)).symm

/-- A degenerate edge is coCartesian over the point, an identity being strictly coCartesian. -/
theorem isCoCartesianEdge_σ_toPoint (v : kanComplexNerve.{u} _⦋0⦌) :
    InfinityCat.IsCoCartesianEdge toPoint (kanComplexNerve.{u}.σ 0 v) := by
  rw [eq_vertexOf v]
  generalize v.obj ⟨⟨0⟩⟩ = X
  have he : InfinityCat.IsCoCartesianEdge toPoint
      ((ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 X))) := by
    refine isCoCartesianEdge_ofNerve_app_mk₁ toOneObj isConstantOnEdges_toOneObj toPoint
      (fun _ _ => rfl) (𝟙 X) ?_
    intro Y β d x hx
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · rwa [CategoryTheory.Functor.map_id, Category.id_comp] at hx
    · rw [constSimplex_id, sId_comp]
    · rintro y ⟨-, hy⟩
      rwa [constSimplex_id, sId_comp] at hy
  refine (congrArg (InfinityCat.IsCoCartesianEdge toPoint) ?_).mpr he
  refine (SSet.σ_naturality_apply (ofNerve _) 0 (nerveEquiv.symm X)).symm.trans
    (congrArg ((ofNerve _).app (op ⦋1⦌)) ?_)
  exact nerve.σ₀_mk₀_eq X

/-- The map to the point is a coCartesian fibration. -/
theorem isCoCartesianFibration_toPoint : InfinityCat.IsCoCartesianFibration toPoint.{u} :=
  ⟨innerFibration_toPoint, fun v f _ => ⟨kanComplexNerve.{u}.σ 0 v, δ_comp_σ_succ_apply (i := 0) v,
    congrArg SSet.yonedaEquiv (hom_oneObj_ext _ (SSet.yonedaEquiv.symm (toPoint.app _ _))
      (SSet.yonedaEquiv.symm f)) |>.trans (Equiv.apply_symm_apply _ _) |>
        ((Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans ·),
    isCoCartesianEdge_σ_toPoint v⟩⟩

/-- In the nerve of Kan complexes the constant cocone at a vertex is a colimit. -/
theorem isColimitCocone_const {K : SSet.{u + 1}} (hK : IsTerminal K)
    (X : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    InfinityCat.IsColimitCocone
      (SSet.const (vertexOf X) : K ⊗ Δ[1] ⟶ kanComplexNerve.{u})
      (vertexOf X) :=
  InfinityCat.isColimitCocone_const_of_isCoCartesianEdge innerFibration_toPoint hom_oneObj_ext hK
    _ (isCoCartesianEdge_σ_toPoint _)

/-- The diagram with one vertex at a space has a colimit cocone with that space as apex. -/
theorem exists_isColimitCocone {K : SSet.{u + 1}} (hK : IsTerminal K)
    (X : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    ∃ c : (coconeSpace (SSet.const (vertexOf X) : K ⟶ kanComplexNerve.{u})) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = vertexOf X := by
  obtain ⟨c, hl, ha⟩ := exists_coconeCylinder_eq
    (p := (SSet.const (vertexOf X) : K ⟶ kanComplexNerve.{u})) (SSet.const (vertexOf X))
    (vertexOf X) (comp_const _ _) (comp_const _ _)
  refine ⟨c, InfinityCat.IsColimitCocone.sset ?_, ha⟩
  rw [hl, ha]
  exact isColimitCocone_const hK X

end KanNerveConstColimit

end
