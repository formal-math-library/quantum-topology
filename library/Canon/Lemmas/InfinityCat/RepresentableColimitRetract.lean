import Canon.Lemmas.InfinityCat.FunctorChainClasses
import Canon.Lemmas.InfinityCat.PresheafComponents
import Canon.Lemmas.InfinityCat.RestrictedYoneda

/-!
# Retracts of colimits of representable presheaves

The end of a cocone that has a section is a retract of the colimit.  So a diagram of objects of a
full part of a coherent nerve gives a diagram of representable presheaves on the part, whose colimit
has the ends of such cocones for retracts.

## Main results

* `InfinityCat.IsColimitCocone.nonempty_retract`: retracts of colimits.
* `InfinityCat.IsUniversalArrow.subsingleton_hom_of_retract`: retracts and universal arrows.
* `CoherentNerve.exists_isColimitCocone_retract`: the colimit of a strict diagram.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

open MapEdge (cls component nonempty_compStruct_component cls_comp_cls_iff)

/-- **Retracts of colimits.**  If a cocone under a diagram has a section at one vertex of the shape,
its end is a retract of the colimit. -/
theorem IsColimitCocone.nonempty_retract {K Y : SSet.{u}} [Quasicategory Y] {h : K ⊗ Δ[1] ⟶ Y}
    {x : Y _⦋0⦌} (hh : IsColimitCocone h x) {H : K ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (H₀ : ι₀ ≫ H = ι₀ ≫ h) (H₁ : ι₁ ≫ H = SSet.const z) {j : K _⦋0⦌}
    {l : Edge ((ι₀ ≫ h).app _ j) z}
    (hl : l.edge = SSet.yonedaEquiv (lift (SSet.const j) (𝟙 Δ[1]) ≫ H))
    {s : hoObj z ⟶ hoObj ((ι₀ ≫ h).app _ j)}
    (hs : s ≫ HomotopyCategory.homMk l.toTruncated = 𝟙 _) :
    Nonempty (Retract (hoObj z) (hoObj x)) := by
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (cls H H₀ H₁)
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  obtain ⟨t⟩ := nonempty_compStruct_component (a₀ := rfl) (a₁ := hh.1) (b₀ := ι₀_constEdge u)
    (b₁ := ι₁_constEdge u) (c₀ := H₀) (c₁ := H₁) h₂ h₀ h₁ j
  have e : (component (constEdge K u) (ι₀_constEdge u) (ι₁_constEdge u) j).edge = u.edge :=
    (congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
      (Equiv.apply_symm_apply _ _)
  let g : Edge ((ι₀ ≫ h).app _ j) x := (component h rfl hh.1 j).ofEq rfl (SSet.const_app_vertex _ _)
  have t' : Edge.CompStruct g u l := t.ofEq rfl e hl.symm
  exact ⟨⟨s ≫ HomotopyCategory.homMk g.toTruncated, HomotopyCategory.homMk u.toTruncated,
    (Category.assoc _ _ _).trans ((congrArg (s ≫ ·)
      (HomotopyCategory.homMk_comp_homMk t'.toTruncated)).trans hs)⟩⟩

/-- Let `w` corepresent the arrows from `p` to the values of `Ψ ≫ ev`, and let `Ψ x` be a retract of
`y`.  If there is at most one class of arrows `p ⟶ ev y`, there is at most one of arrows `w ⟶ x`. -/
theorem IsUniversalArrow.subsingleton_hom_of_retract {X Y E : SSet.{u}} [Quasicategory X]
    [Quasicategory E] {Ψ : X ⟶ Y} {ev : Y ⟶ E} {p : E _⦋0⦌} {w x : X _⦋0⦌}
    {e : Edge p ((Ψ ≫ ev).app _ w)} (he : IsUniversalArrow (Ψ ≫ ev) e) {y : Y _⦋0⦌}
    (r : Retract (hoObj (Ψ.app _ x)) (hoObj y)) (h : Subsingleton (hoObj p ⟶ hoObj (ev.app _ y))) :
    Subsingleton (hoObj w ⟶ hoObj x) := by
  let r' : Retract (hoObj ((Ψ ≫ ev).app _ x)) (hoObj (ev.app _ y)) :=
    r.map (mapHomotopyCategory ((truncation 2).map ev))
  have key : ∀ f g : hoObj p ⟶ hoObj ((Ψ ≫ ev).app _ x), f = g := fun f g => by
    have hf : ∀ f : hoObj p ⟶ hoObj ((Ψ ≫ ev).app _ x), f = (f ≫ r'.i) ≫ r'.r := fun f => by
      rw [Category.assoc, r'.retract, Category.comp_id]
    rw [hf f, hf g, h.elim (f ≫ r'.i) (g ≫ r'.i)]
  exact ⟨fun f g => (he.bijective_homMk x).1 (key _ _)⟩

/-- The component of a strict transformation at an object. -/
theorem component_transformationHomotopy {J : Type (u + 1)} [Category.{0} J] {A : Type (u + 1)}
    [Category.{u} A] {C : SSet.{u + 1}} (Φ : (nerve A : SSet.{u + 1}) ⟶ C) {F G : J ⥤ A}
    (α : F ⟶ G) (j : J) :
    SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      transformationHomotopy Φ α) = ((nerve.edgeMk (α.app j)).map Φ).edge := by
  have e : (evalChains J A).app (op ⦋1⦌) ((SSet.const (nerveEquiv.symm j) : Δ[1] ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))), (nerve.edgeMk α).edge) =
      (nerve.edgeMk (α.app j)).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (α.app j ≫ ·) (G.map_id j)).trans (Category.comp_id _)
  exact (congrArg (fun w => Φ.app (op ⦋1⦌) ((evalChains J A).app (op ⦋1⦌)
    ((SSet.const (nerveEquiv.symm j) : Δ[1] ⟶ _).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))),
      w))) (Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk α).edge)).trans
        (congrArg (Φ.app (op ⦋1⦌)) e)

end InfinityCat

namespace CoherentNerve

open InfinityCat

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] {A : SSet.{v + 1}} {i : A ⟶ SimplicialNerve C}

/-- If the maps into `X` are a retract of a presheaf whose value at `b` has at most one component,
there is at most one map from `b` to `X`. -/
theorem subsingleton_hom_of_components {F : (SSet.presheaves.{v} A) _⦋0⦌} {b : A _⦋0⦌}
    {X : (SimplicialNerve C) _⦋0⦌} (r : Retract (hoObj ((restrictedYoneda i).app _ X)) (hoObj F))
    (h : Subsingleton (SSet.presheaves.components F b)) :
    Subsingleton (hoObj (i.app _ b) ⟶ hoObj X) := by
  have : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  obtain ⟨V, hV⟩ := exists_eq_vertexOf (i.app _ b)
  obtain ⟨η, hη⟩ : ∃ η : Edge kanComplexNerve.point.{v}
      ((restrictedYoneda i ≫ SSet.evalAt _ (opObjEquiv.symm b)).app _ (vertexOf V)),
      IsUniversalArrow (restrictedYoneda i ≫ SSet.evalAt _ (opObjEquiv.symm b)) η := by
    rw [restrictedYoneda_comp_evalAt hV]
    exact exists_isUniversalArrow_mapsOutFunctor V
  rw [hV]
  exact hη.subsingleton_hom_of_retract r h

variable (i) in
/-- **The colimit of a strict diagram.**  A diagram of objects, with strict morphisms, gives a
diagram of presheaves of maps into them, and the ends of the strict cocones under it that have a
section are retracts of its colimit. -/
theorem exists_isColimitCocone_retract {J : Type (v + 1)} [Category.{0} J]
    [∀ n, Small.{v} ((nerve J : SSet.{v + 1}).obj n)] (F : J ⥤ C) :
    ∃ (p : nerve J ⟶ SSet.presheaves.{v} A) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c ∧
      (∀ k : (nerve J : SSet.{v + 1}) _⦋0⦌,
        p.app _ k = (restrictedYoneda i).app _ (vertexOf (F.obj (nerveEquiv k)))) ∧
        ∀ (Q : C) (α : F ⟶ (Functor.const J).obj Q) (j : J) (s : Q ⟶ F.obj j),
          s ≫ α.app j = 𝟙 Q → Nonempty
            (Retract (hoObj ((restrictedYoneda i).app _ (vertexOf Q))) (hoObj (coconeApex c))) := by
  have : Quasicategory kanComplexNerve.{v} := quasicategory_infinityCategoryOfSpaces
  let Φ := ofNerve C ≫ restrictedYoneda i
  obtain ⟨h, G, h₀, hh, -⟩ := exists_isColimitCocone_evalAt (diagramChains F ≫ Φ) fun a =>
    (SatakeTheory.IndCompletion.hasColimitsOfShape_spaces inferInstance) (_ ≫ SSet.evalAt _ a)
  have hv : ∀ X : C, Φ.app (op ⦋0⦌) (nerveEquiv.symm X) = (restrictedYoneda i).app _ (vertexOf X) :=
    fun X => congrArg ((restrictedYoneda i).app _) (eq_vertexOf_obj (objVertex X))
  obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq h G h₀ hh.1
  refine ⟨_, c, IsColimitCocone.sset (by rwa [hc]), fun k => ?_, fun Q α j s hs => ?_⟩
  · have hk : (diagramChains F).app (op ⦋0⦌) k = nerveEquiv.symm (F.obj (nerveEquiv k)) :=
      ComposableArrows.ext₀ rfl
    exact (congrArg (Φ.app (op ⦋0⦌)) hk).trans (hv (F.obj (nerveEquiv k)))
  · rw [← hv Q]
    have H₁ : ι₁ ≫ transformationHomotopy Φ α =
        SSet.const (Φ.app (op ⦋0⦌) (nerveEquiv.symm Q)) := by
      refine (ι₁_transformationHomotopy Φ α).trans ?_
      exact (congrArg (· ≫ Φ) (diagramChains_const Q)).trans (const_comp _ _)
    have hj : Φ.app (op ⦋0⦌) (nerveEquiv.symm (F.obj j)) =
        (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm j) := by
      rw [h₀]
      exact congrArg (Φ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    let l := ((nerve.edgeMk (α.app j)).map Φ).ofEq hj rfl
    let t := ((nerve.edgeMk s).map Φ).ofEq rfl hj
    obtain ⟨σ⟩ := (nerve.nonempty_compStruct_iff s (α.app j) (𝟙 Q)).2 hs
    have σ' : Edge.CompStruct t l (Edge.id _) := (σ.map Φ).ofEq rfl rfl
      (congrArg (fun e => (Edge.map e Φ).edge) (nerve.edgeMk_id Q) |>.trans
        (congrArg Edge.edge (Edge.map_id _ _)))
    exact hh.nonempty_retract ((ι₀_transformationHomotopy Φ α).trans h₀.symm) H₁ (l := l)
      (component_transformationHomotopy Φ α j).symm (s := HomotopyCategory.homMk t.toTruncated)
      ((HomotopyCategory.homMk_comp_homMk σ'.toTruncated).trans (HomotopyCategory.homMk_id _))

end CoherentNerve
