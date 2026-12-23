import Canon.Lemmas.InfinityCat.CartesianProduct.Parts
import Canon.Lemmas.InfinityCat.KanExtension.ProductDiagrams
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Fibres
import Canon.Lemmas.SatakeTheory.Tori.Lift.Levels

/-!
# Diagrams on the parts of pointed finite sets

The diagrams in an infinity-category `D` on the parts of a pointed finite set form a coCartesian
fibration over pointed finite sets.  A coCartesian edge over a map identifies the value of its
target at a part with the value of its source at the inverse image of this part.

See more: Lurie, *Higher algebra*, Construction 2.4.1.4.

## Main definitions and results

* `InfinityCat.FinPart.diagrams`: the family of diagrams, with its projection `diagramsProj`.
* `InfinityCat.FinPart.value`: the values of a family of diagrams at a family of parts.
* `InfinityCat.FinPart.diagramOf`: the diagram given by a vertex of the family.
* `InfinityCat.FinPart.isInvertibleEdge_value`: the values of a coCartesian edge.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.FinPart

open SatakeTheory SatakeTheory.SectionFamily OrderedElements FieldTheoryResults

variable {D K K' : SSet.{u}}

variable (D) in
/-- The family over pointed finite sets of the diagrams in `D` on the parts of a set. -/
abbrev diagrams : SSet.{u} := sectionFamily (nerveMap forget.{u}) (snd D (nerve FinPart.{u}))

variable (D) in
/-- The projection of the family. -/
abbrev diagramsProj : diagrams D ⟶ nerve FinPtd.{u} := SectionFamily.proj _ _

/-- The values of diagrams at parts. -/
def value (f : K ⟶ diagrams D) (y : K ⟶ nerve FinPart.{u})
    (h : f ≫ diagramsProj D = y ≫ nerveMap forget) : K ⟶ D :=
  valueMap f y h ≫ fst _ _

/-- The values at equal parts. -/
theorem value_congr {f f' : K ⟶ diagrams D} {y y' : K ⟶ nerve FinPart.{u}} (hf : f = f')
    (hy : y = y') (h h') : value f y h = value f' y' h' := by
  subst hf hy
  rfl

/-- The values at a simplex depend only on the diagram and the part there. -/
theorem value_app_congr {f : K ⟶ diagrams D} {f' : K' ⟶ diagrams D} {y : K ⟶ nerve FinPart.{u}}
    {y' : K' ⟶ nerve FinPart.{u}} {h h'} {d : SimplexCategoryᵒᵖ} {k : K.obj d} {k' : K'.obj d}
    (hf : f.app _ k = f'.app _ k') (hy : y.app _ k = y'.app _ k') :
    (value f y h).app _ k = (value f' y' h').app _ k' :=
  congrArg (fun z : (D ⊗ nerve FinPart.{u} : SSet.{u}).obj d => z.1) (eval_congr hf hy
    (ConcreteCategory.congr_hom (NatTrans.congr_app h d) k).symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' d) k').symm)

/-- The values of reparametrised diagrams. -/
theorem comp_value (k : K' ⟶ K) (f : K ⟶ diagrams D) (y : K ⟶ nerve FinPart.{u}) (h) :
    k ≫ value f y h = value (k ≫ f) (k ≫ y) (by rw [Category.assoc, h, Category.assoc]) :=
  rfl

/-- The values of a coCartesian edge at a cartesian arrow of parts form an invertible edge. -/
theorem isInvertibleEdge_value [Quasicategory D] (f : K ⟶ diagrams D) (y : K ⟶ nerve FinPart.{u})
    (h) {k : K _⦋1⦌} (hf : IsCoCartesianEdge (diagramsProj D) (f.app _ k))
    (hy : IsCoCartesianEdge (opFunctor.map (nerveMap forget)) (opObjEquiv.symm (y.app _ k))) :
    D.IsInvertibleEdge ((value f y h).app _ k) :=
  isInvertibleEdge_fst_of_isCoCartesianEdge
    (FurtherNotions.InvertingSections.isTransport_of_isCoCartesianEdge isCartesianFibration_forget
      (isCoCartesianFibration_snd D _) hf (y.app _ k)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h _) k).symm hy)

variable {m n : FinPtd.{u}}

/-- The diagram of a vertex of the family. -/
def diagramOf (x : (diagrams D) _⦋0⦌) (h : (diagramsProj D).app _ x = nerveEquiv.symm m) :
    nerve (Fibre partsFunctor m) ⟶ D :=
  value (SSet.const x) (nerveMap (fibreIncl partsFunctor m))
    (by rw [const_comp, h, nerveMap_fibreIncl_comp])

/-- The diagram of an edge of the family, on the parts of its source and its target. -/
def edgeDiagram {α : m ⟶ n} (e : (diagrams D) _⦋1⦌)
    (he : (diagramsProj D).app _ e = ComposableArrows.mk₁ α) :
    nerve (LevelCategory (ComposableArrows.mk₁ α) forget) ⟶ D :=
  value (LevelCategory.toSimplex _ _ ≫ SSet.yonedaEquiv.symm e)
    (nerveMap (StrictPullback.π₂ _ _)) (by
      have h : SSet.yonedaEquiv.symm e ≫ diagramsProj D =
          LevelCategory.chainMap (ComposableArrows.mk₁ α) := (Equiv.eq_symm_apply _).2 (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, he])
      rw [Category.assoc, h, LevelCategory.toSimplex_comp_chainMap])

/-- The parts of the source of a map, in the category of parts over the map. -/
def source (α : m ⟶ n) : Fibre partsFunctor m ⥤ LevelCategory (ComposableArrows.mk₁ α) forget where
  obj S := ⟨0, ⟨m, S.val⟩, rfl⟩
  map h := { fst := 𝟙 _, snd := (fibreIncl _ m).map h }

/-- The parts of the target of a map, in the category of parts over the map. -/
def target (α : m ⟶ n) : Fibre partsFunctor n ⥤ LevelCategory (ComposableArrows.mk₁ α) forget where
  obj T := ⟨1, ⟨n, T.val⟩, rfl⟩
  map h := { fst := 𝟙 _, snd := (fibreIncl _ n).map h }

/-- The inverse images of parts. -/
def inverseImage (α : m ⟶ n) : Fibre partsFunctor n ⥤ Fibre partsFunctor m where
  obj b := ⟨⟨OrderDual.toDual {i | ∃ j ∈ OrderDual.ofDual b.val.down, α i = some j}⟩⟩
  map f := ⟨fun _ ⟨j, hj, h⟩ => ⟨j, f.down hj, h⟩⟩

/-- The arrows from the inverse images of parts to the parts. -/
def cross (α : m ⟶ n) : inverseImage α ⋙ source α ⟶ target α where
  app b :=
    { fst := homOfLE (Fin.zero_le _)
      snd := pullback α (OrderDual.ofDual b.val.down)
      w := (Category.comp_id α).trans (Category.id_comp α).symm }
  naturality _ _ _ := StrictPullback.hom_ext (Subsingleton.elim _ _)
    (Subtype.ext ((Category.id_comp α).trans (Category.comp_id α).symm))

section Edge

variable {α : m ⟶ n} {e : (diagrams D) _⦋1⦌}
  (he : (diagramsProj D).app _ e = ComposableArrows.mk₁ α)

include he in
theorem proj_δ_one : (diagramsProj D).app _ ((diagrams D).δ 1 e) = nerveEquiv.symm m := by
  rw [δ_naturality_apply, he]
  exact ComposableArrows.ext₀ rfl

include he in
theorem proj_δ_zero : (diagramsProj D).app _ ((diagrams D).δ 0 e) = nerveEquiv.symm n := by
  rw [δ_naturality_apply, he]
  exact ComposableArrows.ext₀ rfl

/-- The diagram of an edge on the parts of its source. -/
theorem nerveMap_source_edgeDiagram :
    nerveMap (source α) ≫ edgeDiagram e he = diagramOf ((diagrams D).δ 1 e) (proj_δ_one he) := by
  refine (comp_value _ _ _ _).trans (value_congr ?_ rfl _ _)
  have h : nerveMap (source α) ≫ LevelCategory.toSimplex (ComposableArrows.mk₁ α) forget =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    ext d x
    rfl
  rw [reassoc_of% h, const_comp, yonedaEquiv_symm_app_zero]

/-- The diagram of an edge on the parts of its target. -/
theorem nerveMap_target_edgeDiagram :
    nerveMap (target α) ≫ edgeDiagram e he = diagramOf ((diagrams D).δ 0 e) (proj_δ_zero he) := by
  refine (comp_value _ _ _ _).trans (value_congr ?_ rfl _ _)
  have h : nerveMap (target α) ≫ LevelCategory.toSimplex (ComposableArrows.mk₁ α) forget =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    ext d x
    rfl
  rw [reassoc_of% h, const_comp, yonedaEquiv_symm_app_one]

omit he in
/-- The arrows from the parts of the source to the parts of the target lie over the edge. -/
theorem toSimplex_app_edge (e : (diagrams D) _⦋1⦌) {a : Fibre partsFunctor m}
    {b : Fibre partsFunctor n} (f : (source α).obj a ⟶ (target α).obj b) :
    (LevelCategory.toSimplex (ComposableArrows.mk₁ α) forget ≫ SSet.yonedaEquiv.symm e).app _
      (nerve.edgeMk f).edge = e := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_symm_app_id e)
  refine congrArg ((SSet.yonedaEquiv.symm e).app _) (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

/-- A coCartesian edge has invertible values at the arrows from inverse images of parts. -/
theorem isInvertibleEdge_cross [Quasicategory D] (hc : IsCoCartesianEdge (diagramsProj D) e)
    (b : Fibre partsFunctor n) :
    IsInvertibleEdge ((nerve.edgeMk ((cross α).app b)).map (edgeDiagram e he)) := by
  refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_value _ _ _
    (Set.mem_of_eq_of_mem (s := {x | IsCoCartesianEdge (diagramsProj D) x})
      (toSimplex_app_edge e _) hc)
    (Set.mem_of_eq_of_mem (s := {y | IsCoCartesianEdge _ (opObjEquiv.symm y)})
      (nerveMap_app_mk₁ _ _) (isCartesianEdge_hom α _ fun _ hi => hi)))

end Edge

end InfinityCat.FinPart
