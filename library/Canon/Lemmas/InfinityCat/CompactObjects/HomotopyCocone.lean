import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.MapEdges
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# The cocone of a cylinder in the homotopy category

A cocone `h : K ⊗ Δ[1] ⟶ C` with vertex `y` gives a cocone with point `y` on the diagram of
homotopy categories, its legs being the edges of `h` over the vertices of `K`. The homotopy
category of a filtered quasicategory is filtered.

## Main definitions and results

* `InfinityCat.hoDiagram`, `InfinityCat.hoCocone`: the diagram and the cocone.
* `InfinityCat.isFilteredOrEmpty_homotopyCategory`: filteredness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The homotopy category of a filtered quasicategory is filtered. -/
theorem isFilteredOrEmpty_homotopyCategory {K : SSet.{u}}
    (hK : SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K) :
    IsFilteredOrEmpty ((truncation 2).obj K).HomotopyCategory := by
  have := hK.1
  constructor
  · intro X Y
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨z, leg, -⟩ := hK.exists_cocone_edges Cardinal.isRegular_aleph0 (J := ULift.{0} (Fin 2))
      (ι := PEmpty.{1}) (hasCardinalLT_of_finite _ _ le_rfl) (hasCardinalLT_of_finite _ _ le_rfl)
      (fun j => ![x, y] j.down) (fun c => c.elim) (fun c => c.elim) (fun c => c.elim)
    exact ⟨Truncated.HomotopyCategory.mk z, Truncated.HomotopyCategory.homMk (leg ⟨0⟩).toTruncated,
      Truncated.HomotopyCategory.homMk (leg ⟨1⟩).toTruncated, trivial⟩
  · intro X Y f g
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨z, leg, hleg⟩ := hK.exists_cocone_edges Cardinal.isRegular_aleph0
      (J := ULift.{0} (Fin 2)) (ι := ULift.{0} (Fin 2)) (hasCardinalLT_of_finite _ _ le_rfl)
      (hasCardinalLT_of_finite _ _ le_rfl) (fun j => ![x, y] j.down) (fun _ => ⟨0⟩) (fun _ => ⟨1⟩)
      (fun c => ![e, e'] c.down)
    obtain ⟨s⟩ := hleg ⟨0⟩
    obtain ⟨s'⟩ := hleg ⟨1⟩
    exact ⟨Truncated.HomotopyCategory.mk z, Truncated.HomotopyCategory.homMk (leg ⟨1⟩).toTruncated,
      (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).symm⟩

variable {K C : SSet.{u}}

/-- The map of homotopy categories of a diagram. -/
abbrev hoDiagram (p : K ⟶ C) :
    ((truncation 2).obj K).HomotopyCategory ⥤ ((truncation 2).obj C).HomotopyCategory :=
  Truncated.mapHomotopyCategory ((truncation 2).map p)

/-- The edge of a cocone over a vertex. -/
noncomputable def cylinderLeg (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌} (hy : ι₁ ≫ h = SSet.const y) (k : K _⦋0⦌) :
    Edge ((ι₀ ≫ h).app _ k) y :=
  (MapEdge.component h rfl hy k).ofEq rfl (SSet.const_app_vertex _ _)

variable [Quasicategory C]

omit [Quasicategory C] in
/-- The edges of a cocone over two vertices commute with the edge of the diagram between them. -/
theorem homMk_map_comp_cylinderLeg (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌} (hy : ι₁ ≫ h = SSet.const y)
    {a b : K _⦋0⦌} (e : Edge a b) :
    Truncated.HomotopyCategory.homMk (e.map (ι₀ ≫ h)).toTruncated ≫
        Truncated.HomotopyCategory.homMk (cylinderLeg h hy b).toTruncated =
      Truncated.HomotopyCategory.homMk (cylinderLeg h hy a).toTruncated := by
  let i : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) := unitEdge
  have e₀ : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d), h.app d (x,
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]).app d x) = (ι₀ ≫ h).app d x :=
    fun d x => rfl
  have e₁ : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d), h.app d (x,
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]).app d x) =
        (SSet.const y : K ⟶ C).app d x :=
    fun d x => ConcreteCategory.congr_hom (NatTrans.congr_app hy d) x
  let d : Edge ((ι₀ ≫ h).app _ a) y :=
    ((Edge.ofTruncated (X := K ⊗ Δ[1])
      (x₀ := (a, (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)))
      (x₁ := (b, (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)))
      (e.toTruncated.tensor i.toTruncated)).map h).ofEq (e₀ _ a)
      ((e₁ _ b).trans (SSet.const_app_vertex _ _))
  have hleg : ∀ k : K _⦋0⦌, (((Edge.ofTruncated (X := K ⊗ Δ[1])
      (x₀ := (k, (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌)))
      (x₁ := (k, (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌)))
      ((Edge.id k).toTruncated.tensor i.toTruncated)).map h)).edge =
      (cylinderLeg h hy k).edge := fun k =>
    congrArg (h.app _) (Prod.ext
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => K.map g.op k) (Subsingleton.elim _ _)) rfl)
  have T₁ : Edge.CompStruct (e.map (ι₀ ≫ h)) (cylinderLeg h hy b) d :=
    ((Edge.CompStruct.ofTruncated (X := K ⊗ Δ[1])
      (Truncated.Edge.CompStruct.tensor (Edge.CompStruct.compId e).toTruncated
        (Edge.CompStruct.idComp i).toTruncated)).map h).ofEq
      (e₀ _ e.edge) (hleg b) rfl
  have T₂ : Edge.CompStruct (cylinderLeg h hy a) (Edge.id y) d :=
    ((Edge.CompStruct.ofTruncated (X := K ⊗ Δ[1])
      (Truncated.Edge.CompStruct.tensor (Edge.CompStruct.idComp e).toTruncated
        (Edge.CompStruct.compId i).toTruncated)).map h).ofEq
      (hleg a) ((e₁ _ e.edge).trans (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op y)
        (Subsingleton.elim _ _))) rfl
  refine (Truncated.HomotopyCategory.homMk_comp_homMk T₁.toTruncated).trans ?_
  refine (Truncated.HomotopyCategory.homMk_comp_homMk T₂.toTruncated).symm.trans ?_
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- The cocone of a cylinder in the homotopy category. -/
noncomputable def hoCocone (h : K ⊗ Δ[1] ⟶ C) {y : C _⦋0⦌} (hy : ι₁ ≫ h = SSet.const y) :
    Cocone (hoDiagram (ι₀ ≫ h)) where
  pt := Truncated.HomotopyCategory.mk y
  ι := Truncated.HomotopyCategory.mkNatTrans
    (fun k => Truncated.HomotopyCategory.homMk (cylinderLeg h hy k).toTruncated) fun a b e => by
      exact (homMk_map_comp_cylinderLeg h hy (Edge.ofTruncated e)).trans (Category.comp_id _).symm

end InfinityCat
