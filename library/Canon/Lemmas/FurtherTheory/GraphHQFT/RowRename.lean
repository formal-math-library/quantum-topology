/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Rename
import Canon.Lemmas.FurtherTheory.GraphHQFT.Row
import Canon.Lemmas.TensorCat.GroupAction

/-!
# Rows of strands with other names

## Main results

* `FurtherTheory.GraphHQFT.tensorIso_unitIso_rowIso`: comparisons over the neutral element before
  those with a row.
* `FurtherTheory.GraphHQFT.rowIso_rename`: the comparison of a tensor product with a row does not
  depend on the names of the labels.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι ι' : Type}

/-- Comparisons over the neutral element, before those with a row. -/
theorem tensorIso_unitIso_rowIso (V : ι → C) : ∀ {m n : ℕ} (h : m = n) {Y Z : Fin m → C}
    {l : Fin n → G × ι} (g : ∀ i, Y i ≅ (S.action.F 1).obj (Z i))
    (f : ∀ i, Z i ≅ (S.action.F (l (i.cast h)).1).obj (V (l (i.cast h)).2)),
    tensorIso (S.action.F 1) rfl g ≪≫ S.action.unitIso.app _ ≪≫ rowIso S V h f =
      rowIso S V h fun i => g i ≪≫ S.action.unitIso.app (Z i) ≪≫ f i
  | 0, 0, _, _, _, _, _, _ => by
    have hu := NatTrans.IsMonoidal.unit (τ := S.action.unitIso.hom)
    ext
    refine (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans ?_)
    exact hu
  | m + 1, n + 1, h, Y, Z, l, g, f => by
    have ih := tensorIso_unitIso_rowIso V (Nat.succ.inj h) (l := fun i => l i.succ)
      (fun i => g i.succ) (fun i => f i.succ)
    have ht := NatTrans.IsMonoidal.tensor (τ := S.action.unitIso.hom)
    have key : ∀ {A B A' B' D D' R : C} (a : A ≅ (S.action.F 1).obj A')
        (b : B ≅ (S.action.F 1).obj B') (a' : A' ≅ D) (b' : B' ≅ D') (e : D ⊗ D' ≅ R),
        ((a ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso (S.action.F 1) A' B') ≪≫ S.action.unitIso.app _ ≪≫
            (a' ⊗ᵢ b') ≪≫ e =
          ((a ≪≫ S.action.unitIso.app _ ≪≫ a') ⊗ᵢ (b ≪≫ S.action.unitIso.app _ ≪≫ b')) ≪≫ e := by
      intro A B A' B' D D' R a b a' b' e
      ext
      have ht := ht A' B'
      simp at ht ⊢
    refine (key _ _ _ _ _).trans ?_
    exact congrArg (fun j => (_ ⊗ᵢ j) ≪≫ _) ih

/-- The object of a row of labels with other names. -/
theorem rowObj_rename (f : ι → ι') {V : ι → C} {V' : ι' → C} (hV : ∀ a, V a = V' (f a))
    {m n n' : ℕ} (h : m = n) (h' : m = n') {l : Fin n → G × ι} {l' : Fin n' → G × ι'}
    (hl : ∀ i : Fin m, l' (i.cast h') = Prod.map id f (l (i.cast h))) :
    rowObj S V' (List.ofFn l') = rowObj S V (List.ofFn l) := by
  subst h h'
  obtain rfl : V = fun a => V' (f a) := funext hV
  obtain rfl : l' = fun i => Prod.map id f (l i) := funext hl
  exact (congrArg (rowObj S V') List.map_ofFn.symm).trans (rowObj_map S V' f _)

theorem rowIso_comp (f : ι → ι') (V : ι' → C) : ∀ {n : ℕ} {Y : Fin n → C} {l : Fin n → G × ι}
    (g : ∀ i, Y i ≅ (S.action.F (l i).1).obj (V (f (l i).2))),
    rowIso S V rfl (l := fun i => Prod.map id f (l i)) g ≍ rowIso S (fun a => V (f a)) rfl g
  | 0, _, _, _ => .rfl
  | n + 1, Y, l, g => by
    have key : ∀ {A B B' D D' R R' : C} (a : A ≅ B) {b : B' ≅ D} {b' : B' ≅ D'}
        (_ : D = D') (e : R = B ⊗ D) (e' : R' = B ⊗ D'), b ≍ b' →
        (a ⊗ᵢ b) ≪≫ eqToIso e.symm ≍ (a ⊗ᵢ b') ≪≫ eqToIso e'.symm := by
      rintro A B B' D _ _ _ a b _ rfl rfl rfl rfl
      rfl
    have ih := rowIso_comp f V (l := fun i => l i.succ) fun i => g i.succ
    exact key (g 0) (rowObj_rename f (fun _ => rfl) rfl rfl fun _ => rfl)
      (congrArg (rowObj S V) List.ofFn_succ)
      (congrArg (rowObj S fun a => V (f a)) List.ofFn_succ) ih

/-- The comparison of a tensor product with a row, for labels with other names. -/
theorem rowIso_rename (f : ι → ι') {V : ι → C} {V' : ι' → C} (hV : ∀ a, V a = V' (f a))
    {m n n' : ℕ} (h : m = n) (h' : m = n') {Y : Fin m → C} {l : Fin n → G × ι}
    {l' : Fin n' → G × ι'} (hl : ∀ i : Fin m, l' (i.cast h') = Prod.map id f (l (i.cast h)))
    {g : ∀ i, Y i ≅ (S.action.F (l (i.cast h)).1).obj (V (l (i.cast h)).2)}
    {g' : ∀ i, Y i ≅ (S.action.F (l' (i.cast h')).1).obj (V' (l' (i.cast h')).2)}
    (hg : ∀ i, g' i ≍ g i) : rowIso S V' h' g' ≍ rowIso S V h g := by
  subst h h'
  obtain rfl : V = fun a => V' (f a) := funext hV
  obtain rfl : l' = fun i => Prod.map id f (l i) := funext hl
  obtain rfl : g' = g := funext fun i => eq_of_heq (hg i)
  exact rowIso_comp f V' _

end FurtherTheory.GraphHQFT

end
