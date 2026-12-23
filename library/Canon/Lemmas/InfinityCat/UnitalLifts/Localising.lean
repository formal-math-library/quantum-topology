import Canon.Lemmas.InfinityCat.Operators.InertFactorisation
import Canon.Lemmas.InfinityCat.UnitalLifts.LocalHorns

/-!
# Localising edges

Localising edges for `e : 1 ⟶ E` are closed under composition and pass to the second factor of a
factorisation through a coCartesian edge.  If `e` is idempotent, every tuple has a localising edge
of its fibre to a local tuple, whose components are those of `e`.

See more: Lurie, *Higher algebra*, Proposition 4.8.2.7.

## Main results

* `InfinityCat.Operators.IsLocalising.comp`, `InfinityCat.Operators.IsLocalising.of_comp`.
* `InfinityCat.Operators.exists_isLocalising_fibre`: localisation of tuples.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {E : Colours (isOperatorCategory_homotopyIndex C)}
  {e : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ E}

/-- A composite of localising edges is localising. -/
theorem IsLocalising.comp {x y z : C.total _⦋0⦌} {c₁ : Edge x y} {c₂ : Edge y z} {c : Edge x z}
    (h₁ : IsLocalising C e c₁) (h₂ : IsLocalising C e c₂)
    (h : edgeClass C c₁ ≫ edgeClass C c₂ = edgeClass C c) : IsLocalising C e c := by
  intro v f hf hi
  obtain ⟨v₁, k, u, hk, hu, e₂⟩ := h₂ v f hf hi
  obtain ⟨v₀, k₀, u₀, hk₀, hu₀, e₁⟩ :=
    exists_factor_of_inert (isOperatorCategory_homotopyIndex C) E (edgeClass C c₁) h₁ v₁ k hk
  refine ⟨v₀, k₀, u₀ ≫ u, hk₀, ?_, ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  · rw [← h, Category.assoc, e₂, ← Category.assoc, e₁, Category.assoc]
    rfl

/-- A coCartesian edge is localising. -/
theorem isLocalising_of_isCoCartesianEdge {x y : C.total _⦋0⦌} {c : Edge x y}
    (hc : IsCoCartesianEdge C.proj c.edge) : IsLocalising C e c := fun v f hf _ =>
  ⟨v, edgeClass C c ≫ f, 𝟙 v, (isUniversalArrow_edgeClass C hc).comp hf, inferInstance,
    (Category.comp_id _).symm⟩

/-- The factor after a coCartesian edge of a localising edge is localising. -/
theorem IsLocalising.of_comp {x w y : C.total _⦋0⦌} {c₀ : Edge x w} {g : Edge w y}
    {c : Edge x y} (h₀ : IsCoCartesianEdge C.proj c₀.edge) (hc : IsLocalising C e c)
    (h : edgeClass C c₀ ≫ edgeClass C g = edgeClass C c) : IsLocalising C e g := by
  let hPC := isOperatorCategory_homotopyIndex C
  intro v f hf hi
  obtain ⟨v₀, k, u, hk, hu, e₁⟩ := hc v f hf hi
  let φ := selection (edgeClass C g ≫ f)
  let k' := liftOp hPC (HomotopyCategory.mk w) φ
  let u' : liftColour hPC (HomotopyCategory.mk w) φ ⟶ v :=
    desc (isUniversalArrow_liftOp hPC _ φ) (edgeClass C g ≫ f) (selection_liftOp hPC _ φ)
  have hsel : selection k = selection (edgeClass C c₀ ≫ k') := by
    rw [← selection_comp_colourHom k u, ← e₁, ← h, Category.assoc]
    refine (selection_comp _ _).trans (Eq.trans ?_ (selection_comp _ _).symm)
    exact congrArg (_ ≫ ·) (selection_liftOp hPC _ φ).symm
  let w₁ : Colours hPC := liftColour hPC (HomotopyCategory.mk w) φ
  let r : w₁ ≅ v₀ :=
    descIso ((isUniversalArrow_edgeClass C h₀).comp (isUniversalArrow_liftOp hPC _ φ)) hk hsel.symm
  refine ⟨w₁, k', r.hom ≫ u,
    isUniversalArrow_liftOp hPC _ φ, ?_, ?_⟩
  · have : IsIso (E ◁ r.hom) := (whiskerLeftIso E r).isIso_hom
    rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  · have heq : u' = r.hom ≫ u := by
      refine colourHom_ext ((isUniversalArrow_edgeClass C h₀).comp
        (isUniversalArrow_liftOp hPC _ φ)) ?_
      rw [Category.assoc]
      refine (congrArg (edgeClass C c₀ ≫ ·) fac_desc).trans ?_
      rw [← Category.assoc, h, e₁]
      exact (fac_descIso_assoc _).symm
    rw [← heq]
    exact fac_desc.symm

/-- Every tuple has a localising edge of its fibre to a local tuple. -/
theorem exists_isLocalising_fibre (he : IsIdempotentObject e) {n : ℕ} {w : C.total _⦋0⦌}
    (hw : C.proj.app _ w = NFin.pt n) :
    ∃ (y : C.total _⦋0⦌) (g : Edge w y), y ∈ localTuples C e ∧ IsLocalising C e g ∧
      C.proj.app _ g.edge = NFin.{u}.σ 0 (NFin.pt n) := by
  let hPC := isOperatorCategory_homotopyIndex C
  let P := homotopyIndex C.proj
  obtain ⟨G, hG, -⟩ := C.isSymmetricMonoidal.segal n
  obtain ⟨π₀, hπ₀, -⟩ := exists_tuple_of_associated C hG
  let w' : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌ := ⟨w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
  have hw₀ : P.obj (HomotopyCategory.mk w) = FinPtd.of n := (mem_fibre_iff C w).1 w'.2
  let x : Fin n → Colours hPC := fun i => colourOf ((G i).app _ w')
  let z : Fin n → Colours hPC := fun i => E ⊗ x i
  let π : ∀ i, HomotopyCategory.mk w ⟶ (x i).1 := π₀ w'
  let u : ∀ i, x i ⟶ z i := fun i => (λ_ (x i)).inv ≫ e ▷ x i
  have hu : ∀ i, IsIso (E ◁ u i) := fun i => by
    have := he.isIso_whiskerLeft_whiskerRight (x i)
    rw [MonoidalCategory.whiskerLeft_comp]
    infer_instance
  have hπ : IsOperatorTuple P π := hπ₀ w'
  obtain ⟨a, ρ, ha, hρ⟩ := hPC.exists_tuple (fun i => (z i).1) fun i => (z i).2
  obtain ⟨g', ⟨hlift, hg'⟩, -⟩ := hPC.existsUnique_components ρ ha hρ _ (eqToHom hw₀)
    (fun i => π i ≫ (u i).1) fun i =>
      IsHomLift.of_fac P _ _ rfl (z i).2 (by
        have h := selection_proj (x := x) hπ hw₀ i
        rw [← selection_comp_colourHom (π i) (u i)] at h
        rw [← h]
        simp [selection, P])
  obtain ⟨y, rfl⟩ : ∃ y, HomotopyCategory.mk (V := (truncation 2).obj C.total) y = a :=
    HomotopyCategory.mk_surjective a
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (E := C.total) (x := w) (y := y) g'
  have hgc : edgeClass C g = g' := hg
  refine ⟨y, g, fun v f hf hi => ?_, fun v f hf hi => ?_, ?_⟩
  · obtain ⟨i, hφ⟩ := exists_eq_rho_of_isInert (φ := eqToHom ha.symm ≫ selection f)
      ((FinPtd.IsInert.of_isIso _).comp (hi.comp (FinPtd.IsInert.of_isIso _)))
    have hsel : selection f = selection (x := z i) (ρ i) := by
      rw [selection_proj (x := z) hρ ha i, ← hφ]
      simp
    exact isIso_whiskerRight_of_retract (Retract.ofIso (descIso hf (hρ.isUniversalArrow i) hsel))
      (he.isIso_whiskerRight_tensor (x i))
  · obtain ⟨i, hφ⟩ := exists_eq_rho_of_isInert (φ := eqToHom ha.symm ≫ selection f)
      ((FinPtd.IsInert.of_isIso _).comp (hi.comp (FinPtd.IsInert.of_isIso _)))
    have hsel : selection (x := z i) (ρ i) = selection f := by
      rw [selection_proj (x := z) hρ ha i, ← hφ]
      simp
    let k : z i ≅ v := descIso (hρ.isUniversalArrow i) hf hsel
    refine ⟨x i, π i, u i ≫ k.hom, hπ.isUniversalArrow i, ?_, ?_⟩
    · have := hu i
      have : IsIso (E ◁ k.hom) := (whiskerLeftIso E k).isIso_hom
      rw [MonoidalCategory.whiskerLeft_comp]
      infer_instance
    · calc edgeClass C g ≫ f = g' ≫ ρ i ≫ k.hom.1 := by
            rw [hgc]; exact congrArg (g' ≫ ·) fac_descIso.symm
        _ = π i ≫ (u i).1 ≫ k.hom.1 := by rw [← Category.assoc, hg' i, Category.assoc]
        _ = _ := rfl
  · refine app_edge_eq_σ g hw ha ?_
    rw [hgc]
    have := hlift
    rw [IsHomLift.fac' P (eqToHom hw₀) g']
    simp
    rfl

end Operators

end InfinityCat
