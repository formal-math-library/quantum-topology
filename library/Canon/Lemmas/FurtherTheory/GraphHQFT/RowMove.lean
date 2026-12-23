/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Regauge
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row

/-!
# Rows of moved strands and tensor products of families

## Main results

* `FurtherTheory.GraphHQFT.rowIso_move`: the comparison of the object of a row with a tensor product
  of a family is compatible with moving the strands.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  {b : ι → G} {V V' : ι → C} (κ : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a)) {s : G}

/-- The comparisons of a row of moved strands, one strand at a time. -/
theorem cons_rowMove {a : ι} {g g' : G} (hg : g' * b a = s * g) {r r' : List (G × ι)}
    (hr : r' = (r.map (moveLabel s)).map (gaugeLabel b))
    (h : (g', a) :: r' = (((g, a) :: r).map (moveLabel s)).map (gaugeLabel b)) {A A' R R' : C}
    (f : A ≅ (S.action.F g).obj (V a)) (f' : A' ≅ (S.action.F g').obj (V' a))
    (θ : A' ≅ (S.action.F s).obj A) (q : R ≅ rowObj S V r) (q' : R' ≅ rowObj S V' r')
    (Θ : R' ≅ (S.action.F s).obj R)
    (hθ : f'.hom ≫ (gaugeIso S hg (κ a)).hom =
      θ.hom ≫ (S.action.F s).map f.hom ≫ (S.action.γ s g).hom.app (V a))
    (hΘ : q'.hom ≫ (gaugeRowIsoOf S κ hr).hom ≫ (rowMoveIso S V s r).hom =
      Θ.hom ≫ (S.action.F s).map q.hom) :
    (f' ⊗ᵢ q').hom ≫ (gaugeRowIsoOf S κ h).hom ≫ (rowMoveIso S V s ((g, a) :: r)).hom =
      ((θ ⊗ᵢ Θ) ≪≫ Functor.Monoidal.μIso (S.action.F s) A R).hom ≫
        (S.action.F s).map (f ⊗ᵢ q).hom := by
  obtain rfl : g' = s * g * (b a)⁻¹ := eq_mul_inv_of_mul_eq hg
  subst hr
  have key : ∀ {A₀ A₁ A₂ A₃ R₀ R₁ R₂ R₃ Z : C} (f : A₀ ⟶ A₁) (f₁ : A₁ ⟶ A₂) (f₂ : A₂ ⟶ A₃)
      (q : R₀ ⟶ R₁) (q₁ : R₁ ⟶ R₂) (q₂ : R₂ ⟶ R₃) (μ : A₃ ⊗ R₃ ⟶ Z),
      (f ⊗ₘ q) ≫ (𝟙 (A₁ ⊗ R₁) ≫ (f₁ ⊗ₘ q₁)) ≫ (f₂ ⊗ₘ q₂) ≫ μ =
        ((f ≫ f₁ ≫ f₂) ⊗ₘ (q ≫ (𝟙 R₁ ≫ q₁) ≫ q₂)) ≫ μ := by simp
  refine (key f'.hom (gaugeIso S hg (κ a)).hom ((S.action.γ s g).inv.app (V a)) q'.hom
    (gaugeRowIso S κ (r.map (moveLabel s))).hom (rowMoveIso S V s r).hom
    (Functor.LaxMonoidal.μ (S.action.F s) _ _)).trans ?_
  have h₁ : f'.hom ≫ (gaugeIso S hg (κ a)).hom ≫ (S.action.γ s g).inv.app (V a) =
      θ.hom ≫ (S.action.F s).map f.hom := by
    rw [reassoc_of% hθ]
    simp
  refine (congrArg (· ≫ _) (congrArg₂ (· ⊗ₘ ·) h₁ hΘ)).trans ?_
  simp [← tensorHom_comp_tensorHom]

/-- The labels of a row of moved strands. -/
theorem ofFn_move {n : ℕ} {a : Fin n → ι} {g g' : Fin n → G} (hg : ∀ i, g' i * b (a i) = s * g i) :
    List.ofFn (fun i => (g' i, a i)) =
      ((List.ofFn fun i => (g i, a i)).map (moveLabel s)).map (gaugeLabel b) := by
  rw [List.map_ofFn, List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => Prod.ext (eq_mul_inv_of_mul_eq (hg i)) rfl)

/-- **The comparisons of a row of moved strands.** -/
theorem rowIso_move : ∀ {m n : ℕ} (h : m = n) {Y Y' : Fin m → C} {a : Fin n → ι}
    {g g' : Fin n → G} (hg : ∀ i, g' i * b (a i) = s * g i)
    (hl : List.ofFn (fun i => (g' i, a i)) =
      ((List.ofFn fun i => (g i, a i)).map (moveLabel s)).map (gaugeLabel b))
    (f : ∀ i, Y i ≅ (S.action.F (g (i.cast h))).obj (V (a (i.cast h))))
    (f' : ∀ i, Y' i ≅ (S.action.F (g' (i.cast h))).obj (V' (a (i.cast h))))
    (θ : ∀ i, Y' i ≅ (S.action.F s).obj (Y i))
    (_ : ∀ i, (f' i).hom ≫ (gaugeIso S (hg (i.cast h)) (κ _)).hom =
      (θ i).hom ≫ (S.action.F s).map (f i).hom ≫ (S.action.γ s (g (i.cast h))).hom.app (V _)),
    (rowIso S V' h (l := fun i => (g' i, a i)) f').hom ≫ (gaugeRowIsoOf S κ hl).hom ≫
        (rowMoveIso S V s _).hom =
      (tensorIso (S.action.F s) rfl θ).hom ≫
        (S.action.F s).map (rowIso S V h (l := fun i => (g i, a i)) f).hom
  | 0, 0, h, Y, Y', a, g, g', hg, hl, f, f', θ, H => by
    have key : ∀ {A B : C} (f : A ⟶ (S.action.F s).obj B),
        𝟙 A ≫ (𝟙 A ≫ 𝟙 A) ≫ f = f ≫ (S.action.F s).map (𝟙 B) := by simp
    exact key _
  | m + 1, n + 1, h, Y, Y', a, g, g', hg, hl, f, f', θ, H => by
    have hl₁ := hl
    rw [List.ofFn_succ, List.ofFn_succ] at hl₁
    have hl₂ : List.ofFn (fun i : Fin n => (g' i.succ, a i.succ)) =
        ((List.ofFn fun i : Fin n => (g i.succ, a i.succ)).map (moveLabel s)).map (gaugeLabel b) :=
      (List.cons.inj hl₁).2
    have ih := rowIso_move (Nat.succ.inj h) (fun i => hg i.succ) hl₂ (fun i => f i.succ)
      (fun i => f' i.succ) (fun i => θ i.succ) fun i => H i.succ
    have hc := cons_rowMove S κ (hg 0) hl₂ hl₁ (f 0) (f' 0) (θ 0) _ _ _ (H 0) ih
    have key : ∀ {r₁ r₂ r₁' r₂' : List (G × ι)} (e : r₁ = r₂) (e' : r₁' = r₂')
        (h₁ : r₁' = (r₁.map (moveLabel s)).map (gaugeLabel b))
        (h₂ : r₂' = (r₂.map (moveLabel s)).map (gaugeLabel b)) {A A' : C}
        (f : A ≅ rowObj S V r₂) (f' : A' ≅ rowObj S V' r₂') (θ : A' ⟶ (S.action.F s).obj A),
        f'.hom ≫ (gaugeRowIsoOf S κ h₂).hom ≫ (rowMoveIso S V s r₂).hom =
          θ ≫ (S.action.F s).map f.hom →
        (f' ≪≫ eqToIso (congrArg (rowObj S V') e').symm).hom ≫ (gaugeRowIsoOf S κ h₁).hom ≫
            (rowMoveIso S V s r₁).hom =
          θ ≫ (S.action.F s).map (f ≪≫ eqToIso (congrArg (rowObj S V) e).symm).hom := by
      rintro r₁ _ r₁' _ rfl rfl h₁ h₂ A A' f f' θ h
      simpa using h
    exact key List.ofFn_succ List.ofFn_succ hl _ _ _ _ hc

/-- Morphisms of tensor products that correspond give morphisms of rows that correspond. -/
theorem movedHom_conj {r t r' t' : List (G × ι)}
    (hr : r' = (r.map (moveLabel s)).map (gaugeLabel b))
    (ht : t' = (t.map (moveLabel s)).map (gaugeLabel b)) {A B A' B' : C} (p : A ≅ rowObj S V r)
    (q : B ≅ rowObj S V t) (p' : A' ≅ rowObj S V' r') (q' : B' ≅ rowObj S V' t')
    {θ : A' ≅ (S.action.F s).obj A} {Θ : B' ≅ (S.action.F s).obj B} {f : A ⟶ B} {f' : A' ⟶ B'}
    (hp : p'.hom ≫ (gaugeRowIsoOf S κ hr).hom ≫ (rowMoveIso S V s r).hom =
      θ.hom ≫ (S.action.F s).map p.hom)
    (hq : q'.hom ≫ (gaugeRowIsoOf S κ ht).hom ≫ (rowMoveIso S V s t).hom =
      Θ.hom ≫ (S.action.F s).map q.hom) (hf : f' ≫ Θ.hom = θ.hom ≫ (S.action.F s).map f) :
    (p'.inv ≫ f' ≫ q'.hom) ≫ (gaugeRowIsoOf S κ ht).hom =
      (gaugeRowIsoOf S κ hr).hom ≫ movedHom S V s (p.inv ≫ f ≫ q.hom) := by
  rw [← cancel_mono (rowMoveIso S V s t).hom, ← cancel_epi p'.hom]
  simp only [movedHom, Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id, hq,
    reassoc_of% hp, reassoc_of% hf, ← Functor.map_comp]

end FurtherTheory.GraphHQFT

end
