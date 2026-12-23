import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Images
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Generated
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.LeftCoherence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Box
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# The coherent section through which a monad splits

Let the values of a monad on a coherent section be split. The comparisons of the coherent section
descend to the objects through which the values split, which form a coherent section.

## Main definitions

* `TwoDiagram.mulApp`, `TwoDiagram.oneApp`: the values of a monad on a coherent section.
* `TwoDiagram.actCodescent`: the image of a split monad.

## Main results

* `TwoDiagram.exists_splitSection`: the coherent section, the free 1-morphism to it and the action.
-/

universe w u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram CentralExtension
open GrayCategories (arr_comp)

theorem cell_sqVPaste {B : Type*} [Bicategory B] [Bicategory.Strict B] {a a' b b' c c' : B}
    {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') :
    cell (sqVPaste σ τ).hom = left u (cell τ.hom) * right v' (cell σ.hom) := by
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    cell_comp, cell_associator_hom, cell_associator_inv, one_mul, mul_one, left_cell, right_cell]

theorem cell_idNat_inv {B : Type*} [Bicategory B] [Bicategory.Strict B] {a b : B} (u : a ⟶ b) :
    cell (idNat u).inv = 1 := by
  simp only [idNat, Iso.trans_inv, Iso.symm_inv, cell_comp, cell_leftUnitor_hom,
    cell_rightUnitor_inv, mul_one]

/-- Linear squares in terms of words. -/
theorem isLinearSquare_iff {B : Type*} [Bicategory B] [Bicategory.Strict B] {a c a' c' : B}
    {p : a ⟶ a} {p' : a' ⟶ a'} {l : a ⟶ c} {l' : a' ⟶ c'} {act : p ≫ l ⟶ l}
    {act' : p' ≫ l' ⟶ l'} {u : a ⟶ a'} {v : c ⟶ c'} {π : p ≫ u ≅ u ≫ p'} {σ : l ≫ v ≅ u ≫ l'} :
    IsLinearSquare act act' π σ ↔ right v (cell act) * cell σ.hom =
      left p (cell σ.hom) * right l' (cell π.hom) * left u (cell act') := by
  rw [IsLinearSquare, legsComm_iff, cell_sqVPaste]

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}

namespace TwoDiagram

section

variable {p q : P} (u : p ⟶ q) {a b : D.cat p} {f : a ⟶ b} {T : a ⟶ a} {μ : T ≫ T ⟶ T}
  {η : 𝟙 a ⟶ T}

/-- The image of a multiplication. -/
def actMul (μ : T ≫ T ⟶ T) : D.act u T ≫ D.act u T ⟶ D.act u T :=
  eqToHom (D.act_comp u T T).symm ≫ D.act₂ u μ

theorem cell_actMul (μ : T ≫ T ⟶ T) : cell (actMul u μ) = cell (D.act₂ u μ) := by
  rw [actMul, cell_comp, cell_eqToHom, one_mul]

/-- The image of a unit. -/
def actOne (η : 𝟙 a ⟶ T) : 𝟙 (D.onObj u a) ⟶ D.act u T :=
  eqToHom (D.act_id u a).symm ≫ D.act₂ u η

theorem cell_actOne (η : 𝟙 a ⟶ T) : cell (actOne u η) = cell (D.act₂ u η) := by
  rw [actOne, cell_comp, cell_eqToHom, one_mul]

/-- The image of a split monad. -/
def actCodescent (S : Codescent μ η f) : Codescent (actMul u μ) (actOne u η) (D.act u f) :=
  S.map (ShortProofs.WeakEquivalence.toPseudofunctor (D.fn u))

theorem cell_actCodescent_act (S : Codescent μ η f) :
    cell (actCodescent u S).act = cell (D.act₂ u S.act) := by
  refine (congrArg cell (S.map_act (ShortProofs.WeakEquivalence.toPseudofunctor (D.fn u)))).trans
    ((cell_comp _ _).trans ?_)
  refine (congrArg (· * _) (cell_eqToHom (D.act_comp u T f).symm)).trans (one_mul _)

/-- The image of a linear square is linear. -/
theorem isLinearSquare_actSquare {a' b' : D.cat p} {f' : a' ⟶ b'} {T' : a' ⟶ a'}
    {μ' : T' ≫ T' ⟶ T'} {η' : 𝟙 a' ⟶ T'} {S : Codescent μ η f} {S' : Codescent μ' η' f'}
    {x : a ⟶ a'} {x' : b ⟶ b'} {π : T ≫ x ≅ x ≫ T'} {σ : f ≫ x' ≅ x ≫ f'}
    (h : IsLinearSquare S.act S'.act π σ) :
    IsLinearSquare (actCodescent u S).act (actCodescent u S').act (D.actSquare u π)
      (D.actSquare u σ) := by
  have e := congrArg (mapFun (D.fn u)) (isLinearSquare_iff.1 h)
  rw [isLinearSquare_iff, cell_actCodescent_act, cell_actCodescent_act, cell_actSquare,
    cell_actSquare]
  simpa only [map_mul, mapFun_fn_left, mapFun_fn_right, mapFun_fn_cell] using e

end

section

variable {L : D.Section} {T : L ⟶ L}

/-- The multiplication at an object. -/
def mulApp (m : T ≫ T ⟶ T) (p : P) : T.app p ≫ T.app p ⟶ T.app p :=
  m.app p

/-- The unit at an object. -/
def oneApp (e : 𝟙 L ⟶ T) (p : P) : 𝟙 (L.obj p) ⟶ T.app p :=
  e.app p

variable (m : T ≫ T ⟶ T) (e : 𝟙 L ⟶ T) {p q : P} (u : p ⟶ q)

/-- The squares of a monad on a coherent section are squares of monads. -/
theorem isMonadSquare_naturality :
    IsMonadSquare (actMul u (mulApp m p)) (actOne u (oneApp e p)) (mulApp m q) (oneApp e q)
      (T.naturality u) where
  one := by
    rw [legsComm_iff, cell_actOne, Iso.symm_hom, cell_idNat_inv]
    exact (e.cell_naturality u).trans (congrArg (· * _) (Section.Hom.cell_id L u))
  mul := by
    rw [legsComm_iff, cell_sqVPaste, cell_actMul]
    exact (m.cell_naturality u).trans (congrArg (· * _) (Section.Hom.cell_comp₁ T T u))

variable {m e} {b : ∀ p, D.cat p} {l : ∀ p, L.obj p ⟶ b p}
  (S : ∀ p, Codescent (mulApp m p) (oneApp e p) (l p)) {r : P} (v : q ⟶ r)

/-- The comparisons of the objects through which a monad splits compose. -/
theorem exists_splitComp {F : D.onObj u (b p) ⟶ b q} {G : D.onObj v (b q) ⟶ b r}
    {H : D.onObj (u ≫ v) (b p) ⟶ b r} (σ : D.act u (l p) ≫ F ≅ L.map u ≫ l q)
    (τ : D.act v (l q) ≫ G ≅ L.map v ≫ l r)
    (ρ : D.act (u ≫ v) (l p) ≫ H ≅ L.map (u ≫ v) ≫ l r)
    (hσ : IsLinearSquare (actCodescent u (S p)).act (S q).act (T.naturality u) σ)
    (hτ : IsLinearSquare (actCodescent v (S q)).act (S r).act (T.naturality v) τ)
    (hρ : IsLinearSquare (actCodescent (u ≫ v) (S p)).act (S r).act (T.naturality (u ≫ v)) ρ) :
    ∃ ξ : D.act v F ≫ G ≅ eqToHom (D.onObj_comp u v (b p)).symm ≫ H,
      left (D.act v (D.act u (l p))) (cell ξ.hom) * cell ρ.hom =
        right G (cell (D.act₂ v σ.hom)) * left (D.act v (L.map u)) (cell τ.hom) *
          right (l r) (cell (L.comp u v).hom) := by
  let σ₂ : D.act v (D.act u (l p)) ≫ eqToHom (D.onObj_comp u v _).symm ≫ H ≅
      (eqToHom (D.onObj_comp u v _).symm ≫ L.map (u ≫ v)) ≫ l r :=
    castIso (by rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act])
      (by rw [arr_comp, arr_eqToHom_comp, arr_comp]) ρ
  have h₁ : IsLinearSquare (actCodescent v (actCodescent u (S p))).act (S r).act
      (T.compSquare u v) σ₂ := by
    have e := isLinearSquare_iff.1 hρ
    rw [cell_actCodescent_act, cell_act₂, left_act] at e
    rw [isLinearSquare_iff, cell_actCodescent_act, ← mapFun_fn_cell, cell_actCodescent_act,
      mapFun_fn_cell, cell_castIso, Section.Hom.cell_compSquare, left_eqToHom_comp,
      right_eqToHom_comp]
    exact e
  obtain ⟨ξ, hξ⟩ := (actCodescent v (actCodescent u (S p))).exists_iso
    ((isLinearSquare_actSquare v hσ).pasteNat hτ) h₁ (L.comp u v) (by
      rw [squareComm_iff, cell_pasteNat, cell_actSquare, Section.Hom.cell_compSquare]
      exact T.comp u v)
  refine ⟨ξ, ?_⟩
  rw [squareComm_iff, cell_pasteNat, cell_actSquare, cell_castIso] at hξ
  exact hξ

include S in
/-- A monad whose values split has a free 1-morphism to a coherent section. -/
theorem exists_splitSection (h : ∀ p (x y : D.cat p), IsIdempotentComplete (x ⟶ y)) :
    ∃ (x : D.Section) (f : L ⟶ x) (S' : ∀ p, Codescent (mulApp m p) (oneApp e p) (f.app p))
      (α : T ≫ f ⟶ f), ∀ p, α.app p = (S' p).act := by
  have h₁ {p q : P} (u : p ⟶ q) :=
    have := h q (D.onObj u (b p)) (b q)
    (actCodescent u (S p)).exists_linear (S q) (T.naturality u) (isMonadSquare_naturality m e u)
  choose F σ hσ using @h₁
  choose ξ hξ using fun {p q r : P} (u : p ⟶ q) (v : q ⟶ r) =>
    exists_splitComp u S v (σ u) (σ v) (σ (u ≫ v)) (hσ u) (hσ v) (hσ (u ≫ v))
  let x₀ : PreSection D := { obj := b, map := F, comp := ξ }
  have hF {p q : P} (u : p ⟶ q) : Bicategory.IsEquivalence (F u) :=
    have := h q (b q) (D.onObj u (b p))
    (actCodescent u (S p)).isEquivalence_of_linear (S q) (L.isEquivalence u)
      (isMonadSquare_naturality m e u) (hσ u)
  have hx₀ : x₀.IsCoherent := PreSection.isCoherent_of_left l σ hξ fun {p _ _ _} u v w _ _ _ _ _ =>
    (actCodescent w (actCodescent v (actCodescent u (S p)))).whiskerLeft_injective
  let f : L ⟶ x₀.toSection hx₀ hF := { app := l, naturality := σ, comp := hξ }
  exact ⟨_, f, S, Section.Hom₂.ofCells (fun p => (S p).act) fun {p q} u => by
    have e := isLinearSquare_iff.1 (hσ u)
    rw [cell_actCodescent_act] at e
    exact e.trans (congrArg (· * _) (Section.Hom.cell_comp₁ T f u).symm), fun p => rfl⟩

end

end TwoDiagram

end FurtherProofs.CoherentSections
