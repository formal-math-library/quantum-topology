/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Place

/-!
# Isomorphisms at one strand of a row

## Main results

* `FurtherTheorems.GraphHQFT.exists_placeHom_heq`: the tensor product of a family of isomorphisms, all
  identities but one.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Category

variable {C : Type u} [Category.{v} C]

theorem heq_of_comp_eq {Y Y' Z Z' : C} {f₁ : Y ⟶ Y'} {f : Z ⟶ Z'} {α : Y ≅ Z} {α' : Y' ≅ Z'}
    (hα : ∃ E, α = eqToIso E) (hα' : ∃ E, α' = eqToIso E) (h : f₁ ≫ α'.hom = α.hom ≫ f) :
    f₁ ≍ f := by
  obtain ⟨rfl, rfl⟩ := hα
  obtain ⟨rfl, rfl⟩ := hα'
  simpa using h

theorem heq_comp_of_comp_eq {Y Y' Z Z' A A' A'' : C} {f₁ : Y ⟶ Y'} {f : Z ⟶ Z'} {α : Y ≅ Z}
    {α' : Y' ≅ Z'} (hα : ∃ E, α = eqToIso E) (h : f₁ ≫ α'.hom = α.hom ≫ f) {f' : A ⟶ A'}
    {p : A' ⟶ A''} (hA : Z = A) (hA' : Z' = A') (hA'' : Y' = A'') (hf : f' ≍ f) (hp : α'.inv ≍ p) :
    f' ≫ p ≍ f₁ := by
  obtain ⟨rfl, rfl⟩ := hα
  subst hA hA' hA''
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hp
  rw [← Iso.eq_comp_inv] at h
  simpa using h.symm

theorem comp_heq_of_comp_eq {Y Y' Z Z' A A' A'' : C} {f₁ : Y ⟶ Y'} {f : Z ⟶ Z'} {α : Y ≅ Z}
    {α' : Y' ≅ Z'} (hα' : ∃ E, α' = eqToIso E) (h : f₁ ≫ α'.hom = α.hom ≫ f) {f' : A' ⟶ A''}
    {p : A ⟶ A'} (hA : Y = A) (hA' : Z = A') (hA'' : Z' = A'') (hf : f' ≍ f) (hp : α.hom ≍ p) :
    p ≫ f' ≍ f₁ := by
  obtain ⟨rfl, rfl⟩ := hα'
  subst hA hA' hA''
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hp
  simpa using h.symm

end Category

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem eqToIso_tensor {X X' Y Y' : C} (h : X = X') (h' : Y = Y') :
    (eqToIso h ⊗ᵢ eqToIso h') = eqToIso (congrArg₂ (· ⊗ ·) h h') := by
  subst h h'
  ext
  simp

theorem tensorIso_succ {n : ℕ} {Y Y' : Fin (n + 1) → C} (θ : ∀ i, Y i ≅ Y' i) :
    FurtherTheory.GraphHQFT.tensorIso (𝟭 C) (Y := Y') rfl θ =
      (θ 0 ⊗ᵢ FurtherTheory.GraphHQFT.tensorIso (𝟭 C) (Y := fun i => Y' i.succ) rfl
        fun i => θ i.succ) :=
  Iso.ext (Category.comp_id _)

theorem tensor_eqToIso_heq {X X' Y Y' Z : C} (f : X ≅ X') (h : Y = Y') (h' : Y = Z) :
    (f ⊗ᵢ eqToIso h).hom ≍ f.hom ▷ Z := by
  subst h h'
  simp

theorem eqToIso_tensor_heq {X X' Y Y' Z Z' : C} {f : Y ≅ Y'} {f' : Z ⟶ Z'} (h : X = X')
    (hY : Y = Z) (hY' : Y' = Z') (hf : f.hom ≍ f') : (eqToIso h ⊗ᵢ f).hom ≍ X ◁ f' := by
  subst h hY hY'
  simp [eq_of_heq hf]

/-- The tensor product of a family of identities. -/
theorem exists_tensorIso_eq : ∀ {n : ℕ} {Y Y' : Fin n → C} (θ : ∀ i, Y i ≅ Y' i)
    (_ : ∀ i, ∃ E, θ i = eqToIso E),
      ∃ E, FurtherTheory.GraphHQFT.tensorIso (𝟭 C) (Y := Y') rfl θ = eqToIso E
  | 0, _, _, _, _ => ⟨rfl, Iso.ext rfl⟩
  | n + 1, Y, Y', θ, h => by
    obtain ⟨E, hE⟩ := exists_tensorIso_eq (fun i => θ i.succ) fun i => h i.succ
    obtain ⟨E₀, hE₀⟩ := h 0
    exact ⟨congrArg₂ (· ⊗ ·) E₀ E, (tensorIso_succ θ).trans
      ((congrArg₂ (· ⊗ᵢ ·) hE₀ hE).trans (eqToIso_tensor _ _))⟩

theorem tensorIso_symm : ∀ {n : ℕ} {Y Y' : Fin n → C} (θ : ∀ i, Y i ≅ Y' i),
    (FurtherTheory.GraphHQFT.tensorIso (𝟭 C) (Y := Y') rfl θ).symm =
      FurtherTheory.GraphHQFT.tensorIso (𝟭 C) (Y := Y) rfl fun i => (θ i).symm
  | 0, _, _, _ => Iso.ext rfl
  | n + 1, Y, Y', θ => by
    rw [tensorIso_succ, tensorIso_succ, ← tensorIso_symm]
    rfl

end Monoidal

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι : Type}
  (V : ι → C)

/-- The object of a row is the tensor product of the family of its strands. -/
theorem exists_rowIso_eq : ∀ {m n : ℕ} (h : m = n) {Y : Fin m → C} {l : Fin n → G × ι}
    (e : ∀ i, Y i = (S.action.F (l (i.cast h)).1).obj (V (l (i.cast h)).2)),
      ∃ E, rowIso S V h (fun i => eqToIso (e i)) = eqToIso E
  | 0, 0, _, _, _, _ => ⟨rfl, rfl⟩
  | _ + 1, _ + 1, h, _, l, e => by
    obtain ⟨E, hE⟩ := exists_rowIso_eq (Nat.succ.inj h) (l := fun i => l i.succ) fun i => e i.succ
    exact ⟨_, (congrArg (fun f => (eqToIso (e 0) ⊗ᵢ f) ≪≫ eqToIso _) hE).trans
      ((congrArg (· ≪≫ _) (eqToIso_tensor _ _)).trans (eqToIso_trans _ _))⟩

theorem tensorObj_eq_rowObj {n : ℕ} (l : Fin n → G × ι) :
    FurtherTheory.GraphHQFT.tensorObj (fun i => (S.action.F (l i).1).obj (V (l i).2)) =
      rowObj S V (List.ofFn l) :=
  (exists_rowIso_eq S V rfl fun _ => rfl).1

variable {S V} in
/-- **The tensor product of a family of isomorphisms, all identities but one.** -/
theorem exists_placeHom_heq : ∀ {n : ℕ} {l l' : Fin n → G × ι}
    (θ : ∀ i, (S.action.F (l i).1).obj (V (l i).2) ≅ (S.action.F (l' i).1).obj (V (l' i).2))
    (j : Fin n) (_ : ∀ i ≠ j, l i = l' i ∧ ∃ E, θ i = eqToIso E), ∃ r₁ r₂,
      List.ofFn l = r₁ ++ l j :: r₂ ∧ List.ofFn l' = r₁ ++ l' j :: r₂ ∧ r₁.length = j ∧
        (tensorIso (𝟭 C) (Y := fun i => (S.action.F (l' i).1).obj (V (l' i).2)) rfl θ).hom ≍
          placeHom S V r₂ (θ j).hom r₁
  | n + 1, l, l', θ, j, h => by
    induction j using Fin.cases with
    | zero =>
      obtain ⟨E, hE⟩ := exists_tensorIso_eq (fun i => θ i.succ) fun i => (h i.succ i.succ_ne_zero).2
      refine ⟨[], _, List.ofFn_succ, ?_, rfl, ?_⟩
      · rw [List.ofFn_succ]
        exact congrArg (fun l => _ :: List.ofFn l)
          (funext fun i => (h i.succ i.succ_ne_zero).1.symm)
      · refine (heq_of_eq (congrArg Iso.hom ((tensorIso_succ θ).trans (congrArg _ hE)))).trans ?_
        exact tensor_eqToIso_heq _ E (tensorObj_eq_rowObj S V fun i => l i.succ)
    | succ j =>
      obtain ⟨r₁, r₂, h₁, h₂, h₃, h₄⟩ := exists_placeHom_heq (fun i => θ i.succ) j
        fun i hi => h i.succ fun e => hi (Fin.succ_injective _ e)
      obtain ⟨h₀, E, hE⟩ := h 0 (Fin.succ_ne_zero j).symm
      refine ⟨l 0 :: r₁, r₂, ?_, ?_, congrArg (· + 1) h₃, ?_⟩
      · rw [List.ofFn_succ, h₁]
        rfl
      · rw [List.ofFn_succ, h₂, h₀]
        rfl
      · refine (heq_of_eq (congrArg Iso.hom ((tensorIso_succ θ).trans
          (congrArg (· ⊗ᵢ _) hE)))).trans ?_
        exact eqToIso_tensor_heq E
          ((tensorObj_eq_rowObj S V fun i => l i.succ).trans (congrArg (rowObj S V) h₁))
          ((tensorObj_eq_rowObj S V fun i => l' i.succ).trans (congrArg (rowObj S V) h₂)) h₄

end FurtherTheorems.GraphHQFT

end
