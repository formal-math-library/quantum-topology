import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Products

/-!
# Bases of classes in all degrees

Classes between the Tate twists on the source of a smooth map are a basis of all classes in every
degree if and only if they are a basis of the module of the classes of all degrees.

## Main results

* `WebsterWilliamson.QuotientStack.bijective_of_forall_isExtBasis`,
  `WebsterWilliamson.QuotientStack.isExtBasis_of_bijective`: the two directions.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {κ : Type*} [Fintype κ] {d : κ → ℕ}
  (z : ∀ i, TwistClasses F ℓ S (d i)) {X : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}

omit [Fintype κ] in
theorem extTerm_inverseImageClass (b : ℤ) (n : ℕ) (i : κ) (y : Classes X) :
    extTerm (inverseImage hφ ℤ_[ℓ]) (fun i ↦ inverseImageClass hφ
      (z i (b - d i) b (sub_add_cancel b _))) i (fun _ ↦ y (b - d i) (n - 2 * d i)) =
        Classes.product (z i) (Classes.pull @hφ X y) b n := by
  rw [extTerm]
  split_ifs with h
  · rw [Classes.product_apply (z i) (sub_add_cancel b _) (Nat.sub_add_cancel h), Classes.pull_apply,
      extMap_refl]
    exact (Ext.comp_assoc_of_second_deg_zero ..).symm
  · rw [Classes.product_apply_of_lt (z i) (not_le.1 h)]

theorem sum_product_apply (y : κ → Classes X) (b : ℤ) (n : ℕ) :
    (∑ i, Classes.product (z i) (Classes.pull @hφ X (y i))) b n =
      ∑ i, extTerm (inverseImage hφ ℤ_[ℓ]) (fun i ↦ inverseImageClass hφ
        (z i (b - d i) b (sub_add_cancel b _))) i fun _ ↦ y i (b - d i) (n - 2 * d i) :=
  (map_sum (Classes.component b n) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ (extTerm_inverseImageClass @hφ z b n i (y i)).symm)

variable {z}

/-- Classes that are a basis in every degree are a basis of the classes of all degrees. -/
theorem bijective_of_forall_isExtBasis (h : ∀ b n, IsExtBasis (inverseImage hφ ℤ_[ℓ])
      (fun i ↦ inverseImageClass hφ (z i (b - d i) b (sub_add_cancel b _))) X n) :
    Function.Bijective fun y : κ → Classes X ↦
      ∑ i, Classes.product (z i) (Classes.pull @hφ X (y i)) := by
  constructor
  · intro y y' hy
    have h₁ (b : ℤ) (n : ℕ) := (h b n _).unique (sum_product_apply @hφ z y b n).symm
      ((sum_product_apply @hφ z y' b n).symm.trans (congrFun (congrFun hy.symm b) n))
    funext i b n
    have h₂ := congrFun (congrFun (h₁ (b + d i) (n + 2 * d i)) i) (Nat.le_add_left _ n)
    have h₃ (b' : ℤ) (n' : ℕ) (hb : b' = b) (hn : n' = n) (h : y i b' n' = y' i b' n') :
        y i b n = y' i b n := by
      subst hb hn
      exact h
    exact h₃ _ _ (add_sub_cancel_right b _) (Nat.add_sub_cancel n _) h₂
  · intro w
    choose Y hY using fun b n ↦ (h b n (w b n)).exists
    have hy (i : κ) (b' : ℤ) (n' : ℕ) : ∃ v : Ext X (constantSheaf F ℓ ∅ b') n',
        ∀ (b : ℤ) (n : ℕ) (_ : b - d i = b') (_ : n - 2 * d i = n') (h : 2 * d i ≤ n),
          HEq (Y b n i h) v := by
      have h₁ (b : ℤ) (n : ℕ) (hb : b = b' + d i) (hn : n = n' + 2 * d i) (h : 2 * d i ≤ n) :
          HEq (Y b n i h) (Y (b' + d i) (n' + 2 * d i) i (Nat.le_add_left _ n')) := by
        subst hb hn
        rfl
      have h₂ (b₁ : ℤ) (n₁ : ℕ) (hb : b₁ = b') (hn : n₁ = n')
          (v : Ext X (constantSheaf F ℓ ∅ b₁) n₁) :
          ∃ v' : Ext X (constantSheaf F ℓ ∅ b') n', HEq v v' := by
        subst hb hn
        exact ⟨v, .rfl⟩
      obtain ⟨v, hv⟩ := h₂ _ _ (add_sub_cancel_right b' _) (Nat.add_sub_cancel n' _)
        (Y (b' + d i) (n' + 2 * d i) i (Nat.le_add_left _ n'))
      exact ⟨v, fun b n hb hn h ↦ (h₁ b n (by omega) (by omega) h).trans hv⟩
    choose y hy using hy
    refine ⟨y, funext fun b ↦ funext fun n ↦ (sum_product_apply @hφ z y b n).trans
      (.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (hY b n))⟩
    rw [extTerm, extTerm]
    split_ifs with hi
    · rw [eq_of_heq (hy i _ _ b n rfl rfl hi)]
    · rfl

/-- A basis of the classes of all degrees is a basis in every degree. -/
theorem isExtBasis_of_bijective (h : Function.Bijective fun y : κ → Classes X ↦
      ∑ i, Classes.product (z i) (Classes.pull @hφ X (y i))) (b : ℤ) (n : ℕ) :
    IsExtBasis (inverseImage hφ ℤ_[ℓ])
      (fun i ↦ inverseImageClass hφ (z i (b - d i) b (sub_add_cancel b _))) X n := by
  intro w
  obtain ⟨y, hy⟩ := h.2 (Classes.single w)
  have hw : ∑ i, extTerm (inverseImage hφ ℤ_[ℓ]) (fun i ↦ inverseImageClass hφ
      (z i (b - d i) b (sub_add_cancel b _))) i (fun _ ↦ y i (b - d i) (n - 2 * d i)) = w :=
    (sum_product_apply @hφ z y b n).symm.trans
      ((congrFun (congrFun hy b) n).trans (Classes.single_apply w))
  refine ⟨_, hw, fun Y hY ↦ ?_⟩
  let y' (i : κ) : Classes X := if h : 2 * d i ≤ n then Classes.single (Y i h) else 0
  have hy' (i : κ) (h : 2 * d i ≤ n) : y' i (b - d i) (n - 2 * d i) = Y i h :=
    (congrFun (congrFun (dif_pos h) _) _).trans (Classes.single_apply _)
  have key : y' = y := h.1 <| .trans (funext fun b₁ ↦ funext fun n₁ ↦ ?_) hy.symm
  · refine funext fun i ↦ funext fun h ↦ ?_
    rw [← hy' i h, key]
  · change (∑ i, Classes.product (z i) (Classes.pull @hφ X (y' i))) b₁ n₁ = _
    by_cases h₁ : b₁ = b ∧ n₁ = n
    · obtain ⟨rfl, rfl⟩ := h₁
      rw [Classes.single_apply, sum_product_apply, ← hY]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [extTerm, extTerm]
      split_ifs with h
      · rw [hy' i h]
      · rfl
    · rw [Classes.single_apply_of_ne w (not_and_or.1 h₁), Finset.sum_apply, Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      obtain h₂ | h₂ := lt_or_ge n₁ (2 * d i)
      · exact Classes.product_apply_of_lt _ h₂ _
      · refine Classes.product_apply_eq_zero (z i) (sub_add_cancel b₁ _) (Nat.sub_add_cancel h₂) ?_
        by_cases h : 2 * d i ≤ n
        · have h₃ : b₁ - d i ≠ b - d i ∨ n₁ - 2 * d i ≠ n - 2 * d i := by omega
          rw [show y' i = _ from dif_pos h, Classes.pull_single]
          exact Classes.single_apply_of_ne _ h₃
        · rw [show y' i = _ from dif_neg h, map_zero]
          rfl

end WebsterWilliamson.QuotientStack
