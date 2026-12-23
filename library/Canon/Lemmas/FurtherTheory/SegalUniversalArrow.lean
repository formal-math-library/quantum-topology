import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveUniversalArrow

/-!
# Universal arrows in parts of strict Segal simplicial sets

A strict Segal simplicial set is the nerve of a category whose morphisms are its edges.  In a
simplicial set that embeds in one, composites of edges are unique and mapping spaces are discrete.
So an edge `η : c ⟶ G d` is a universal arrow as soon as every edge `c ⟶ G w` is the composite of
`η` with the image of exactly one edge `d ⟶ w`, and `G` has a left adjoint when there is such an
edge at every `c`.

## Main results

* `FurtherTheory.SegalPart.isUniversalArrow_of_existsUnique`: the criterion for universal arrows.
* `FurtherTheory.SegalPart.exists_adjunction_of_existsUnique`: the left adjoint.
* `FurtherTheory.SegalPart.existsUnique_of_isUniversalArrow`: edges factor uniquely through
  universal arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat

noncomputable section

namespace FurtherTheory.SegalPart

variable {C D Y Z : SSet.{u}}

theorem app_injective_of_mono (i : C ⟶ Y) [Mono i] (k : SimplexCategoryᵒᵖ) :
    Function.Injective (i.app k) :=
  (mono_iff_injective _).1 inferInstance

section Edges

variable [Y.IsStrictSegal]

/-- The composite of two edges is unique. -/
theorem eq_of_compStruct (i : C ⟶ Y) [Mono i] {x y z : C _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g g' : Edge x z} (s : Edge.CompStruct e f g) (s' : Edge.CompStruct e f g') : g = g' :=
  Edge.ext (s.d₁.symm.trans ((congrArg (C.δ 1) (app_injective_of_mono i _ (eq_of_δ_two_of_δ_zero
    ((s.map i).d₂.trans (s'.map i).d₂.symm) ((s.map i).d₀.trans (s'.map i).d₀.symm)))).trans s'.d₁))

theorem edge_eq_of_left {x y z : Y _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) (h : e.edge = Y.σ 0 x) : f.edge = g.edge := by
  obtain rfl : y = x := e.tgt_eq.symm.trans ((congrArg (Y.δ 0) h).trans (Edge.id x).tgt_eq)
  obtain rfl : e = Edge.id y := Edge.ext h
  rw [eq_of_compStruct (𝟙 Y) s (Edge.CompStruct.idComp f)]

theorem edge_eq_of_right {x y z : Y _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (s : Edge.CompStruct e f g) (h : f.edge = Y.σ 0 z) : e.edge = g.edge := by
  obtain rfl : y = z := f.src_eq.symm.trans ((congrArg (Y.δ 1) h).trans (Edge.id z).src_eq)
  obtain rfl : f = Edge.id y := Edge.ext h
  rw [eq_of_compStruct (𝟙 Y) s (Edge.CompStruct.compId e)]

/-- The arrows of a transformation between constant maps are equal along edges. -/
theorem component_eq {X : SSet.{u}} {a b : Y _⦋0⦌} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = SSet.const a) (h₁ : ι₁ ≫ H = SSet.const b) {x x' : X _⦋0⦌} (e : Edge x x') :
    (homotopyEdge H x).edge = (homotopyEdge H x').edge := by
  have hc : ∀ (c : Y _⦋0⦌) {y y' : X _⦋0⦌} (e : Edge y y') (k : X ⟶ Y), k = SSet.const c →
      (e.map k).edge = Y.σ 0 c := by
    rintro c y y' e _ rfl
    exact congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => Y.map f.op c) (Subsingleton.elim _ _)
  refine (edge_eq_of_right (homotopyLower H e) ((hc b e _ h₁).trans (congrArg _ ?_))).trans
    (edge_eq_of_left (homotopyUpper H e) ((hc a e _ h₀).trans (congrArg _ ?_))).symm
  · rw [h₁]
    exact (MapSpace.const_app_vertex b x').symm
  · rw [h₀]
    exact (MapSpace.const_app_vertex a x).symm

/-- A simplex of a mapping space is constant. -/
theorem mapSpace_hom_eq_const (i : C ⟶ Y) [Mono i] {n : ℕ} {a b : C _⦋0⦌}
    (g : (Δ[n] : SSet.{u}) ⟶ SSet.mapSpace C a b) (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    g = SSet.const (g.app _ v) := by
  have key : ∀ x x' : (Δ[n] : SSet.{u}) _⦋0⦌, (homotopyEdge (MapSpace.family g ≫ i) x).edge =
      (homotopyEdge (MapSpace.family g ≫ i) x').edge := by
    have h₀ : ι₀ ≫ MapSpace.family g ≫ i = SSet.const (i.app _ a) := by
      rw [MapSpace.ι₀_family_assoc, SSet.const_comp]
    have h₁ : ι₁ ≫ MapSpace.family g ≫ i = SSet.const (i.app _ b) := by
      rw [MapSpace.ι₁_family_assoc, SSet.const_comp]
    intro x x'
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x'
    have edge : ∀ j k : Fin (n + 1), j ≤ k →
        Nonempty (Edge (stdSimplex.obj₀Equiv.{u}.symm j) (stdSimplex.obj₀Equiv.symm k)) :=
      fun j k h => ⟨Edge.mk (stdSimplex.edge n j k h) (stdSimplex.obj₀Equiv.injective rfl)
        (stdSimplex.obj₀Equiv.injective rfl)⟩
    rcases le_total j k with h | h
    · exact component_eq _ h₀ h₁ (edge j k h).some
    · exact (component_eq _ h₀ h₁ (edge k j h).some).symm
  refine MapSpace.hom_ext_family ((cancel_mono i).1 (cylinder_hom_ext ?_ ?_ fun x => ?_))
  · rw [MapSpace.ι₀_family_assoc, MapSpace.ι₀_family_assoc]
  · rw [MapSpace.ι₁_family_assoc, MapSpace.ι₁_family_assoc]
  · rw [← SSet.const_comp, MapSpace.family_comp]
    refine (key x v).trans (congrArg ((MapSpace.family g ≫ i).app (op ⦋1⦌)) (Prod.ext ?_ rfl))
    exact congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => (Δ[n] : SSet.{u}).map f.op v)
      (Subsingleton.elim _ _)

end Edges

/-- A vertex of a mapping space is determined by its edge. -/
theorem vertexEdge_injective {a b : C _⦋0⦌} :
    Function.Injective fun v : (SSet.mapSpace C a b) _⦋0⦌ => MapSpace.vertexEdge v := fun _ _ h =>
  SSet.yonedaEquiv.symm.injective (SSet.mapSpace.edge_bijective.1
    ((MapSpace.vertexEdge_eq_edge _).symm.trans (h.trans (MapSpace.vertexEdge_eq_edge _))))

variable [Y.IsStrictSegal] [Z.IsStrictSegal] (i : C ⟶ Y) (j : D ⟶ Z) [Mono i] [Mono j]

include i j

/-- A map of mapping spaces that is bijective on vertices is an isomorphism. -/
theorem isIso_of_bijective_vertices {a b : D _⦋0⦌} {c d : C _⦋0⦌}
    (φ : SSet.mapSpace D a b ⟶ SSet.mapSpace C c d)
    (hφ : Function.Bijective fun v : (SSet.mapSpace D a b) _⦋0⦌ => φ.app _ v) : IsIso φ := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => ?_
  obtain ⟨⟨m⟩⟩ := d
  rw [isIso_iff_bijective]
  let o : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨fun p p' e => SSet.yonedaEquiv.symm.injective ?_, fun q => ?_⟩
  · have e' : SSet.yonedaEquiv.symm p ≫ φ = SSet.yonedaEquiv.symm p' ≫ φ :=
      (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm e).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    rw [mapSpace_hom_eq_const j (SSet.yonedaEquiv.symm p) o,
      mapSpace_hom_eq_const j (SSet.yonedaEquiv.symm p') o]
    exact congrArg SSet.const (hφ.1 (congrArg (fun F => F.app _ o) e'))
  · obtain ⟨v, hv⟩ := hφ.2 ((SSet.yonedaEquiv.symm q).app _ o)
    refine ⟨SSet.yonedaEquiv (SSet.const v), (SSet.yonedaEquiv_comp _ φ).symm.trans ?_⟩
    refine (congrArg SSet.yonedaEquiv ((SSet.const_comp v φ).trans ?_)).trans
      (SSet.yonedaEquiv.apply_symm_apply q)
    exact (congrArg SSet.const hv).trans (mapSpace_hom_eq_const i (SSet.yonedaEquiv.symm q) o).symm

/-- **An edge through which edges factor uniquely is a universal arrow.** -/
theorem isUniversalArrow_of_existsUnique (G : D ⟶ C) {c : C _⦋0⦌} {d : D _⦋0⦌}
    (η : Edge c (G.app _ d)) (h : ∀ (w : D _⦋0⦌) (e : Edge c (G.app _ w)),
      ∃! g : Edge d w, Nonempty (Edge.CompStruct η (g.map G) e)) [Quasicategory C]
    [Quasicategory D] : IsUniversalArrow G η := by
  intro w
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap η w
  have hv : ∀ v, Nonempty (Edge.CompStruct η ((MapSpace.vertexEdge v).map G)
      (MapSpace.vertexEdge (φ.app _ v))) := fun v =>
    (TwoCells.nonempty_compStruct_iff _ _ _).2 (hφ.homMk_comp v)
  have := isIso_of_bijective_vertices i j φ ⟨fun v v' e => vertexEdge_injective ?_, fun t => ?_⟩
  · refine ⟨φ, hφ, (MapSpace.isHomotopyEquivalence_iff φ).2 ⟨inv φ, ?_, ?_⟩⟩
    · rw [IsIso.hom_inv_id]
    · rw [IsIso.inv_hom_id]
  · refine (h w (MapSpace.vertexEdge (φ.app _ v))).unique (hv v) ?_
    have e' : φ.app _ v = φ.app _ v' := e
    rw [e']
    exact hv v'
  · obtain ⟨g, ⟨s⟩, -⟩ := h w (MapSpace.vertexEdge t)
    obtain ⟨v, rfl⟩ := MapSpace.exists_vertexEdge_eq g
    exact ⟨v, vertexEdge_injective (eq_of_compStruct i (hv v).some s)⟩

omit i [Mono i] [Y.IsStrictSegal] in
/-- Edges factor uniquely through a universal arrow. -/
theorem existsUnique_of_isUniversalArrow [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {c : C _⦋0⦌} {d : D _⦋0⦌} {η : Edge c (G.app _ d)} (h : IsUniversalArrow G η) (w : D _⦋0⦌)
    (e : Edge c (G.app _ w)) :
    ∃! g : Edge d w, Nonempty (Edge.CompStruct η (g.map G) e) := by
  obtain ⟨g, hg⟩ := h.exists_compStruct e
  refine ⟨g, hg, fun g' hg' => ?_⟩
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g' (Edge.id _) g).2
    ((congrArg (Truncated.HomotopyCategory.homMk g'.toTruncated ≫ ·)
      (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj D) w)).trans
        ((Category.comp_id _).trans (h.homotopic hg' hg)))
  exact eq_of_compStruct j (Edge.CompStruct.compId g') s

omit i j [Mono i] [Mono j] in
/-- **A map to which every object has a universal arrow has a left adjoint.** -/
theorem exists_adjunction_of_existsUnique {C D : SSet.QCat.{u}} (i : C.obj ⟶ Y) (j : D.obj ⟶ Z)
    [Mono i] [Mono j] (G : D ⟶ C)
    (h : ∀ c : C.obj _⦋0⦌, ∃ (d : D.obj _⦋0⦌) (η : Edge c (G.hom.app _ d)),
      ∀ (w : D.obj _⦋0⦌) (e : Edge c (G.hom.app _ w)),
        ∃! g : Edge d w, Nonempty (Edge.CompStruct η (g.map G.hom) e)) :
    ∃ F : C ⟶ D, Nonempty (InfinityCat.Adjunction F G) := by
  have := C.property
  have := D.property
  obtain ⟨F, hF⟩ := exists_isLeftAdjoint_of_underObjects G fun c => by
    obtain ⟨d, η, hη⟩ := h c
    exact ⟨_, underObjects.isStronglyInitial_of_isUniversalArrow
      (isUniversalArrow_of_existsUnique i j G.hom η hη)⟩
  exact ⟨F, hF.nonempty_adjunction⟩

end FurtherTheory.SegalPart
