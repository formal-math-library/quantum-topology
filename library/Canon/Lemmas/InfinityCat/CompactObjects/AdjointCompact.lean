import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.CompactObjects.Components

/-!
# Right adjoints and compact objects

Let `F ⊣ G` be an adjunction of quasicategories and `s` a compact object with `F s` compact.  For
a small filtered diagram in the target with colimit `c`, the morphism from the colimit of the
image diagram to the image of the colimit is bijective on morphisms out of `s` in the homotopy
category.  So `G` preserves filtered colimits as soon as such objects detect isomorphisms.

## Main results

* `InfinityCat.Adjunction.bijective_comp_of_isCardinalCompact`: the bijection.
* `InfinityCat.Adjunction.mapsToColimit_of_detecting`: preservation of filtered colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

section Comparison

variable {K X : SSet.{u}} [Quasicategory X]

/-- A cocone and a colimit cocone of one diagram are related by an edge of their apexes, through
a prism on the diagram; when the edge is invertible the cocone is a colimit cocone. -/
theorem exists_comparisonEdge {q : K ⟶ X} {c' d : (coconeSpace q) _⦋0⦌}
    (hc' : SSet.IsColimitCocone c') :
    ∃ (u : Edge (coconeApex c') (coconeApex d)) (σ : K ⊗ Δ[2] ⟶ X),
      (K ◁ stdSimplex.δ 2) ≫ σ = coconeCylinder c' ∧ (K ◁ stdSimplex.δ 0) ≫ σ = constEdge K u ∧
        (K ◁ stdSimplex.δ 1) ≫ σ = coconeCylinder d ∧
          (IsInvertibleEdge u → SSet.IsColimitCocone d) := by
  have hh := isColimitCocone_of_sset hc'
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq (ι₀_coconeCylinder c') (ι₁_coconeCylinder c')
    (MapEdge.cls (coconeCylinder d) (ι₀_coconeCylinder d) (ι₁_coconeCylinder d))
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  refine ⟨u, σ, h₂, h₀, h₁, fun hi => IsColimitCocone.sset ?_⟩
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_coconeCylinder c')
    (ι₁_coconeCylinder c') (ι₀_coconeCylinder d) (ι₁_coconeCylinder d) u hu
  have hq : ι₀ ≫ coconeCylinder c' = q := ι₀_coconeCylinder c'
  have key : ∀ {r : K ⟶ X} (hr : r = q) (h₀ : ι₀ ≫ coconeCylinder c' = r)
      (h₁ : ι₀ ≫ coconeCylinder d = r)
      (g : Edge (altSlice.coconeVertexOf (coconeCylinder c') (coconeApex c') h₀
          (ι₁_coconeCylinder c'))
        (altSlice.coconeVertexOf (coconeCylinder d) (coconeApex d) h₁ (ι₁_coconeCylinder d))),
      SSet.yonedaEquiv g.edge.1.2 = u.edge →
        IsColimitCocone (coconeCylinder d) (coconeApex d) := by
    intro r _ h₀ h₁ g hg
    subst h₀
    exact (hh.iff_isInvertibleEdge (ι₁_coconeCylinder c') h₁ (ι₁_coconeCylinder d) g).2
      (isInvertibleEdge_of_edge_eq (f := u) (f' := g.map (altSlice.forget _)) hg.symm hi)
  exact key rfl hq (ι₀_coconeCylinder d) e he

/-- A cocone and a colimit cocone of one diagram have a comparison morphism; when it is an
isomorphism the cocone is a colimit cocone. -/
theorem exists_comparisonClass {q : K ⟶ X} {c' d : (coconeSpace q) _⦋0⦌}
    (hc' : SSet.IsColimitCocone c') :
    ∃ f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) (coconeApex c') ⟶
        Truncated.HomotopyCategory.mk (coconeApex d),
      (∀ k, edgeClass (coconeLeg c' k) ≫ f = edgeClass (coconeLeg d k)) ∧
        (IsIso f → SSet.IsColimitCocone d) := by
  obtain ⟨u, σ, h₂, h₀, h₁, hcol⟩ := exists_comparisonEdge (d := d) hc'
  refine ⟨edgeClass u, fun k => ?_, fun hi => ?_⟩
  · obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component
      (a₀ := ι₀_coconeCylinder c') (a₁ := ι₁_coconeCylinder c') (b₀ := ι₀_constEdge u)
      (b₁ := ι₁_constEdge u) (c₀ := ι₀_coconeCylinder d) (c₁ := ι₁_coconeCylinder d) h₂ h₀ h₁ k
    refine Truncated.HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := coconeLeg c' k) (e₁₂ := u) (e₀₂ := coconeLeg d k) s.simplex
        (s.d₂.trans (coconeLeg_edge_eq_component c' k).symm) (s.d₀.trans ?_)
        (s.d₁.trans (coconeLeg_edge_eq_component d k).symm)).toTruncated
    change yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ constEdge K u) = u.edge
    rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hi
    exact hcol ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Comparison

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- If `s` and `F s` are compact, the comparison morphism from the colimit of the image of a
filtered diagram to the image of its colimit is bijective on morphisms out of `s`. -/
theorem bijective_comp_of_isCardinalCompact (adj : InfinityCat.Adjunction F G) {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) {s : C.obj _⦋0⦌} (hs : SSet.IsCardinalCompact.{w} κ s)
    (hFs : SSet.IsCardinalCompact.{w} κ (F.hom.app _ s)) {K : SSet.{u}}
    [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K) {p : K ⟶ D.obj}
    {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    {c' : (coconeSpace (p ≫ G.hom)) _⦋0⦌} (hc' : SSet.IsColimitCocone c')
    (f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) (coconeApex c') ⟶
      Truncated.HomotopyCategory.mk (G.hom.app _ (coconeApex c)))
    (hf : ∀ k, edgeClass (coconeLeg c' k) ≫ f = edgeClass ((coconeLeg c k).map G.hom)) :
    Function.Bijective fun γ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) s ⟶
      Truncated.HomotopyCategory.mk (coconeApex c') => γ ≫ f := by
  have : SSet.Quasicategory C.obj := C.property
  have : SSet.Quasicategory D.obj := D.property
  let h := adj.homotopyCategoryAdjunction
  obtain ⟨k₀⟩ := IsCardinalFiltered.nonempty_vertex hκ hK
  have hmap : ∀ {a b : D.obj _⦋0⦌} (e : Edge a b),
      (HoCat.functor G).map (edgeClass e) = edgeClass (e.map G.hom) := fun e => rfl
  let S := Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) s
  let P := fun k : K _⦋0⦌ =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (p.app _ k)
  let T : ∀ k, ((HoCat.functor F).obj S ⟶ P k) ≃
      (S ⟶ Truncated.HomotopyCategory.mk ((p ≫ G.hom).app _ k)) := fun k => h.homEquiv S (P k)
  have hT : ∀ k (α : (HoCat.functor F).obj S ⟶ P k),
      h.homEquiv S _ (α ≫ edgeClass (coconeLeg c k)) =
        T k α ≫ edgeClass (coconeLeg c' k) ≫ f := fun k α => by
    rw [hf, ← hmap]
    exact h.homEquiv_naturality_right _ _
  refine ⟨fun γ₁ γ₂ e => ?_, fun γ => ?_⟩
  · obtain ⟨k₁, α₁, rfl⟩ := hs.exists_coconeLeg_factor hK hc' k₀ γ₁
    obtain ⟨k₂, α₂, rfl⟩ := hs.exists_coconeLeg_factor hK hc' k₀ γ₂
    obtain ⟨β₁, rfl⟩ := (T k₁).surjective α₁
    obtain ⟨β₂, rfl⟩ := (T k₂).surjective α₂
    simp only [Category.assoc, ← hT] at e
    have hr := hFs.eqvGen_of_coconeLeg_eq hK hc (SSet.IsCardinalFiltered.exists_join hκ hK)
      ((h.homEquiv S _).injective e)
    refine comp_coconeLeg_eq_of_eqvGen c' (a := ⟨k₁, T k₁ β₁⟩) (b := ⟨k₂, T k₂ β₂⟩) ?_
    have himg : ∀ a b, Relation.EqvGen (LegStep p (F.hom.app _ s)) a b →
        Relation.EqvGen (LegStep (p ≫ G.hom) s) ⟨a.1, T a.1 a.2⟩ ⟨b.1, T b.1 b.2⟩ := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        obtain ⟨η, hη⟩ := hab
        refine .rel _ _ ⟨η, ?_⟩
        dsimp only
        rw [← hη]
        exact (congrArg (T a.1 a.2 ≫ ·) (hmap (η.map p)).symm).trans
          (h.homEquiv_naturality_right _ _).symm
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm _ _
      | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    exact himg _ _ hr
  · let Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj D.obj) (coconeApex c)
    obtain ⟨k, α, hα⟩ := hFs.exists_coconeLeg_factor hK hc k₀ ((h.homEquiv S Y).symm γ)
    refine ⟨T k α ≫ edgeClass (coconeLeg c' k), ?_⟩
    exact ((Category.assoc _ _ _).trans ((hT k α).symm.trans
      ((congrArg (h.homEquiv S Y) hα).trans ((h.homEquiv S Y).apply_symm_apply γ))))

/-- A right adjoint preserves a filtered colimit if a set of compact objects with compact images
detects isomorphisms in the homotopy category. -/
theorem mapsToColimit_of_detecting (adj : InfinityCat.Adjunction F G) {κ : Cardinal.{w}}
    (hκ : Cardinal.aleph0 ≤ κ) (S : Set (C.obj _⦋0⦌))
    (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hFS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ (F.hom.app _ s))
    (hdet : ∀ {a b : C.obj _⦋0⦌}
      (f : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) a ⟶
        Truncated.HomotopyCategory.mk b),
      (∀ s ∈ S, Function.Bijective fun γ :
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) s ⟶
          Truncated.HomotopyCategory.mk a => γ ≫ f) → IsIso f)
    {K : SSet.{u}} [∀ n, Small.{w} (K.obj n)] (hK : SSet.IsCardinalFiltered.{w} κ K)
    {p : K ⟶ D.obj} {c : (coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c)
    (hcol : ∃ c' : (coconeSpace (p ≫ G.hom)) _⦋0⦌, SSet.IsColimitCocone c') :
    MapsToColimit G.hom c := by
  have : SSet.Quasicategory C.obj := C.property
  obtain ⟨c', hc'⟩ := hcol
  obtain ⟨f, hf, hiso⟩ := exists_comparisonClass (d := (coconeSpaceMap G.hom p).app _ c) hc'
  have ha : coconeApex ((coconeSpaceMap G.hom p).app _ c) = G.hom.app _ (coconeApex c) :=
    coconeApex_coconeSpaceMap G.hom p c
  have hedge : ∀ k, (coconeLeg ((coconeSpaceMap G.hom p).app _ c) k).edge =
      ((coconeLeg c k).map G.hom).edge := fun k => by
    rw [coconeLeg_edge_eq_component, coconeCylinder_coconeSpaceMap, Edge.map_edge,
      coconeLeg_edge_eq_component]
    rfl
  have hf' : ∀ k, edgeClass (coconeLeg c' k) ≫ f ≫ eqToHom (congrArg _ ha) =
      edgeClass ((coconeLeg c k).map G.hom) := fun k => by
    rw [← Category.assoc, hf, ← edgeClass_square _ ((coconeLeg c k).map G.hom) (hedge k).symm
      rfl ha]
    exact (Category.id_comp _).symm
  have : IsIso (f ≫ eqToHom (congrArg _ ha)) := hdet _ fun s hs =>
    adj.bijective_comp_of_isCardinalCompact hκ (hS s hs) (hFS s hs) hK hc hc' _ hf'
  exact (mapsToColimit_iff G.hom c).2 (hiso (IsIso.of_isIso_comp_right f (eqToHom (congrArg _ ha))))

end Adjunction

end InfinityCat
