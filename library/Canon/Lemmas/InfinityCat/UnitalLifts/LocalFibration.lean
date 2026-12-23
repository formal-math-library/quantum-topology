import Canon.Lemmas.InfinityCat.LocalisedFilling
import Canon.Lemmas.InfinityCat.UnitalLifts.Localising

/-!
# The local tuples of an idempotent object form a coCartesian fibration

For an idempotent object `e : 1 ⟶ E` of a symmetric monoidal infinity-category, the full
subcategory of local tuples is a coCartesian fibration over `N(Fin_*)`, whose coCartesian edges
include the localising edges.  In particular it has unital lifts, so that the classification of
algebras on `E` and their modules applies to it, and an edge out of the empty tuple that is the
unit followed by `e` is coCartesian for it.

See more: Lurie, *Higher algebra*, Propositions 2.2.1.9 and 4.8.2.7.

## Main results

* `InfinityCat.Operators.isCoCartesianEdge_of_isLocalising`.
* `InfinityCat.Operators.isCoCartesianFibration_localTuples`.
* `InfinityCat.Operators.hasUnitalLifts_localTuples`.
* `InfinityCat.Operators.isCoCartesianEdge_of_unit`: the edge at `e` is coCartesian.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {E : Colours (isOperatorCategory_homotopyIndex C)}
  {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}

/-- An edge with the same simplex as a localising edge is localising. -/
theorem IsLocalising.of_edge_eq {a b a' b' : C.total _⦋0⦌} {c : Edge a b} {c' : Edge a' b'}
    (h : c.edge = c'.edge) (hc : IsLocalising C e c) : IsLocalising C e c' := by
  obtain rfl : a = a' := c.src_eq.symm.trans ((congrArg _ h).trans c'.src_eq)
  obtain rfl : b = b' := c.tgt_eq.symm.trans ((congrArg _ h).trans c'.tgt_eq)
  exact (Edge.ext h : c = c') ▸ hc

/-- A localising edge between local tuples fills the horns over its image among local tuples. -/
theorem fillsHornsOverEdge_of_isLocalising (he : IsIdempotentObject e)
    (c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌)
    (hc : IsLocalising C e (Edge.mk' c.1)) :
    FillsHornsOverEdge (restrictTo C.proj (localTuples C e)) c := by
  obtain ⟨c₀, hc₁, hcp, hc₀⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2
    (C.total.δ 1 c.1) (C.proj.app _ c.1) (δ_naturality_apply C.proj 1 c.1).symm
  let c₀' : Edge (C.total.δ 1 c.1) (C.total.δ 0 c₀) := Edge.mk c₀ hc₁ rfl
  have hw : (projNerve C).app _ (C.total.δ 0 c₀) = (projNerve C).app _ (C.total.δ 0 c.1) :=
    (δ_naturality_apply C.proj 0 c₀).trans
      ((congrArg _ hcp).trans (δ_naturality_apply C.proj 0 c.1).symm)
  obtain ⟨g, hg, ⟨s⟩⟩ := IsCoCartesianEdge.exists_comp_eq (p := projNerve C) (e := c₀') hc₀
    (Edge.mk' c.1) (eqToHom (congrArg nerveEquiv hw))
    ((homEquiv_eqToHom_square (c₀'.map (projNerve C)) ((Edge.mk' c.1).map (projNerve C)) rfl hw
      hcp).trans (Category.id_comp _))
  have hgl : IsLocalising C e g :=
    hc.of_comp (c₀ := c₀') hc₀ (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩))
  obtain ⟨n, hn⟩ : ∃ n, C.proj.app _ (C.total.δ 0 c₀) = NFin.pt n :=
    ⟨(nerveEquiv (C.proj.app _ (C.total.δ 0 c₀))).card, (nerveEquiv.symm_apply_apply _).symm⟩
  have hgσ : C.proj.app _ g.edge = (nerve FinPtd.{u}).σ 0 ((projNerve C).app _ (C.total.δ 0 c₀)) :=
    edge_eq_σ_of_homEquiv_eq_eqToHom (g.map (projNerve C)) hw hg
  have hf : NFin.{u}.δ 0 (C.proj.app _ c.1) = NFin.pt n := by
    rw [← δ_naturality_apply]
    exact hw.symm.trans hn
  have ht : C.proj.app _ s.simplex = NFin.{u}.σ 1 (C.proj.app _ c.1) := by
    refine nerve_ext_two (D := FinPtd.{u}) ?_ ?_
    · refine ((δ_naturality_apply C.proj 2 s.simplex).symm.trans
        ((congrArg _ s.d₂).trans hcp)).trans ?_
      exact (δ_comp_σ_succ_apply (i := 1) (C.proj.app _ c.1)).symm
    · refine ((δ_naturality_apply C.proj 0 s.simplex).symm.trans
        ((congrArg _ s.d₀).trans hgσ)).trans ?_
      refine (congrArg (NFin.{u}.σ 0) (hn.trans hf.symm)).trans ?_
      exact (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl (C.proj.app _ c.1)).symm
  refine fillsHornsOverEdge_fullSubcomplex_ι_comp C.isSymmetricMonoidal.isCoCartesianFibration.1
    s.simplex c s.d₁ (C.proj.app _ c.1) ht ((congrArg (IsCoCartesianEdge _) s.d₂).mpr hc₀) ?_
  intro k σ₀ hσ₀p hσ₀ hP
  rw [hf] at hσ₀p ⊢
  exact exists_fill_horn_const he g hgl k σ₀ hσ₀p (hσ₀.trans s.d₀) hP

/-- Localising edges out of local tuples lift every edge of the base. -/
theorem exists_isLocalising_lift (he : IsIdempotentObject e)
    (x : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋0⦌) (f : NFin.{u} _⦋1⦌)
    (hf : NFin.{u}.δ 1 f = C.proj.app _ x.1) :
    ∃ c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌,
      (fullSubcomplex C.total (localTuples C e) : SSet.{u}).δ 1 c = x ∧ C.proj.app _ c.1 = f ∧
        IsLocalising C e (Edge.mk' c.1) := by
  obtain ⟨c₀, hc₁, hcp, hc₀⟩ := C.isSymmetricMonoidal.isCoCartesianFibration.2 x.1 f hf
  let c₀' : Edge x.1 (C.total.δ 0 c₀) := Edge.mk c₀ hc₁ rfl
  obtain ⟨n, hn⟩ : ∃ n, C.proj.app _ (C.total.δ 0 c₀) = NFin.pt n :=
    ⟨(nerveEquiv (C.proj.app _ (C.total.δ 0 c₀))).card, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨y, g, hy, hgl, hgp⟩ := exists_isLocalising_fibre he hn
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := C.total)
    (edgeClass C c₀' ≫ edgeClass C g)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff c₀' g c).2 hc.symm
  have hx : x.1 ∈ localTuples C e := (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine ⟨⟨c.edge, mem_fullSubcomplex_of_edge c hx hy⟩, Subtype.ext c.src_eq, ?_,
    IsLocalising.of_edge_eq (c := c) (c' := Edge.mk' c.edge) rfl
      ((isLocalising_of_isCoCartesianEdge (c := c₀') hc₀).comp hgl hc.symm)⟩
  have h := arrowBelow_comp (p := projNerve C) s
  have hb : (projNerve C).app _ y = (projNerve C).app _ (C.total.δ 0 c₀) :=
    (arrowBelow_eq_eqToHom (p := projNerve C) (e := g) hgp).1
  rw [(arrowBelow_eq_eqToHom (p := projNerve C) (e := g) hgp).2] at h
  have key : ∀ {a b b' : (nerve FinPtd.{u}) _⦋0⦌} (d : Edge a b) (d' : Edge a b') (hb : b = b'),
      nerve.homEquiv d ≫ eqToHom (congrArg nerveEquiv hb) = nerve.homEquiv d' →
        d'.edge = d.edge := by
    rintro a b b' d d' rfl h
    exact congrArg Edge.edge (nerve.homEquiv.injective ((Category.comp_id _).symm.trans h)).symm
  exact (key (c₀'.map (projNerve C)) (c.map (projNerve C)) hb.symm h).trans hcp

/-- A composite of localising edges between local tuples is localising. -/
theorem isLocalising_δ_one (t : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋2⦌)
    (h₂ : IsLocalising C e (Edge.mk' ((fullSubcomplex C.total (localTuples C e) : SSet.{u}).δ 2 t).1))
    (h₀ : IsLocalising C e (Edge.mk' ((fullSubcomplex C.total (localTuples C e) : SSet.{u}).δ 0 t).1)) :
    IsLocalising C e
      (Edge.mk' ((fullSubcomplex C.total (localTuples C e) : SSet.{u}).δ 1 t).1) := by
  let c₁ := Edge.mk' (C.total.δ 2 t.1)
  let c₂ : Edge (C.total.δ 0 (C.total.δ 2 t.1)) (C.total.δ 0 (C.total.δ 0 t.1)) :=
    Edge.mk (C.total.δ 0 t.1)
      (δ_comp_δ_apply (S := C.total) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t.1).symm
      rfl
  let c : Edge (C.total.δ 1 (C.total.δ 2 t.1)) (C.total.δ 0 (C.total.δ 0 t.1)) :=
    Edge.mk (C.total.δ 1 t.1) (δ_comp_δ_self_apply (n := 0) (i := (1 : Fin 2)) t.1)
      (δ_comp_δ_apply (S := C.total) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t.1)
  have h : edgeClass C c₁ ≫ edgeClass C c₂ = edgeClass C c :=
    (TwoCells.nonempty_compStruct_iff c₁ c₂ c).1 ⟨Edge.CompStruct.mk t.1 rfl rfl rfl⟩
  exact IsLocalising.of_edge_eq (c := c) (c' := Edge.mk' _) rfl
    ((IsLocalising.of_edge_eq (c := Edge.mk' _) (c' := c₁) rfl h₂).comp
      (IsLocalising.of_edge_eq (c := Edge.mk' _) (c' := c₂) rfl h₀) h)

/-- A localising edge between local tuples is coCartesian relative to them. -/
theorem isCoCartesianEdge_of_isLocalising (he : IsIdempotentObject e)
    {c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌}
    (hc : IsLocalising C e (Edge.mk' c.1)) :
    IsCoCartesianEdge (restrictTo C.proj (localTuples C e)) c :=
  isCoCartesianEdge_of_locally (L := fun c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌ =>
      IsLocalising C e (Edge.mk' c.1))
    (innerFibration_of_quasicategory_nerve _) (fillsHornsOverEdge_of_isLocalising he)
    (exists_isLocalising_lift he) isLocalising_δ_one hc

/-- The local tuples form a coCartesian fibration. -/
theorem isCoCartesianFibration_localTuples (he : IsIdempotentObject e) :
    IsCoCartesianFibration (restrictTo C.proj (localTuples C e)) :=
  isCoCartesianFibration_of_locally (L := fun c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌ =>
      IsLocalising C e (Edge.mk' c.1))
    (innerFibration_of_quasicategory_nerve _) (fillsHornsOverEdge_of_isLocalising he)
    (exists_isLocalising_lift he) isLocalising_δ_one

/-- The local tuples have unital lifts. -/
theorem hasUnitalLifts_localTuples (he : IsIdempotentObject e) :
    HasUnitalLifts C.proj (localTuples C e) where
  inert_lift _ hx f hf hs := exists_inert_lift_localTuples hx f hf hs
  lift x _ f _ _ hf _ :=
    let ⟨c, h₁, h₂, h₃⟩ := (isCoCartesianFibration_localTuples he).2 x f hf
    ⟨c, h₁, h₂, h₃⟩
  zero_extension i _ f := exists_extension_fibre_zero C i f
  mem_of_projections _ _ hy h := mem_localTuples_of_projections hy h
  mem_of_isInvertibleEdge := mem_localTuples_of_isInvertibleEdge
  isIso_of_projections n _ _ l hl h := isIso_of_projections C n l hl h

/-- An edge from the empty tuple whose class is the unit followed by `e` is coCartesian relative
to the local tuples. -/
theorem isCoCartesianEdge_of_unit (he : IsIdempotentObject e)
    (c : (fullSubcomplex C.total (localTuples C e) : SSet.{u}) _⦋1⦌)
    (hb : HomotopyCategory.mk (V := (truncation 2).obj C.total) (C.total.δ 0 c.1) = E.1)
    (hc : edgeClass C (Edge.mk' c.1) ≫ eqToHom hb =
      unitOp (isOperatorCategory_homotopyIndex C) _ ≫ e.1) :
    IsCoCartesianEdge (restrictTo C.proj (localTuples C e)) c := by
  refine isCoCartesianEdge_of_isLocalising he fun v f hf hi => ?_
  let hPC := isOperatorCategory_homotopyIndex C
  have hf' : IsUniversalArrow (homotopyIndex C.proj) (eqToHom hb.symm ≫ f) :=
    (isUniversalArrow_of_isIso _).comp hf
  have hi' : FinPtd.IsInert ((homotopyIndex C.proj).map (eqToHom hb.symm ≫ f)) := by
    rw [Functor.map_comp]
    exact (FinPtd.IsInert.of_isIso _).comp hi
  let k : E ≅ v := descIso (f := 𝟙 E.1) (g := eqToHom hb.symm ≫ f) (isUniversalArrow_of_isIso _)
    hf' (by simp [selection, map_eq_eqToHom_of_isInert (x := E) hi'])
  refine ⟨𝟙_ (Colours hPC), unitOp hPC _, e ≫ k.hom, isUniversalArrow_unitOp hPC _, ?_, ?_⟩
  · have := he.2
    have : IsIso (E ◁ k.hom) := (whiskerLeftIso E k).isIso_hom
    rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  · have hk : k.hom.1 = eqToHom hb.symm ≫ f := (Category.id_comp _).symm.trans fac_descIso
    change edgeClass C (Edge.mk' c.1) ≫ f = unitOp hPC _ ≫ e.1 ≫ k.hom.1
    rw [hk, ← Category.assoc (unitOp hPC _), ← hc]
    simp

end Operators

end InfinityCat
