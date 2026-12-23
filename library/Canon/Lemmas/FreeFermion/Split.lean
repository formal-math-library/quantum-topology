import Canon.Lemmas.FreeFermion.Phases
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Splitting off a summand on which the two Hamiltonians agree

If the matrices of a pair are block diagonal for the image of an injection of index sets and the
two Hamiltonians agree off the image, the class is that of the pair on the image.
-/

namespace FreeFermion

open Matrix

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {k l : Type} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]

/-- A matrix is block diagonal for a set of indices. -/
def IsSplit (s : Set l) (A : Matrix l l ℂ) : Prop := ∀ a b, (a ∈ s ↔ b ∉ s) → A a b = 0

/-- A block diagonal matrix, renamed along the decomposition, is the sum of its blocks. -/
lemma IsSplit.submatrix_eq {f : k → l} {A : Matrix l l ℂ}
    (h : IsSplit (Set.range f) A) (e : k ⊕ {b // b ∉ Set.range f} ≃ l)
    (he₁ : ∀ a, e (Sum.inl a) = f a) (he₂ : ∀ b, e (Sum.inr b) = b.1) :
    A.submatrix e e = fromBlocks (A.submatrix f f) 0 0 (A.submatrix Subtype.val Subtype.val) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [he₁, he₂]
  · exact h _ _ (by simp [b.2])
  · exact h _ _ ⟨fun ha => (a.2 ha).elim, fun hb => (hb ⟨b, rfl⟩).elim⟩

/-- Splitting off the complement of an injection. -/
lemma Phases.cls_of_injection (d : Data G τ Y l) (d' : Data G τ Y k) (f : k → l)
    (hf : Function.Injective f)
    (hU : ∀ i, IsSplit (Set.range f) (d.rep.U i)) (hH : ∀ x, IsSplit (Set.range f) (d.H x))
    (hH₀ : ∀ x, IsSplit (Set.range f) (d.H₀ x))
    (hU' : ∀ i, d'.rep.U i = (d.rep.U i).submatrix f f)
    (hH' : ∀ x, d'.H x = (d.H x).submatrix f f) (hH₀' : ∀ x, d'.H₀ x = (d.H₀ x).submatrix f f)
    (hrest : ∀ x a b, a ∉ Set.range f → b ∉ Set.range f → d.H x a b = d.H₀ x a b) :
    Phases.cls d = Phases.cls d' := by
  classical
  let e : k ⊕ {b // b ∉ Set.range f} ≃ l :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
      (Equiv.sumCompl fun b => b ∈ Set.range f)
  have he₁ : ∀ a, e (Sum.inl a) = f a := fun a => rfl
  have he₂ : ∀ b, e (Sum.inr b) = b.1 := fun b => rfl
  let W : Matrix (k ⊕ {b // b ∉ Set.range f}) {b // b ∉ Set.range f} ℂ := fromRows 0 1
  have hW : Wᴴ * W = 1 := by
    simp [W, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
  have hcj : ∀ b, cj b W = W := fun b => by
    cases b
    · rfl
    · ext a c; cases a <;> simp [W, cj, one_apply, apply_ite]
  let r := d.reindex e
  let S : Rep G {b // b ∉ Set.range f} :=
    r.rep.restrict W hW (fun i => (d.rep.U i).submatrix Subtype.val Subtype.val) fun i => by
      rw [hcj]
      simp [r, W, Rep.reindex, (hU i).submatrix_eq e he₁ he₂, fromRows_mul,
        fromBlocks_mul_fromRows]
  have key : ∀ {H : X → Matrix l l ℂ}, (∀ x, IsSplit (Set.range f) (H x)) →
      IsHam d.rep τ H → IsHam S τ fun x => (H x).submatrix Subtype.val Subtype.val := by
    intro H hs hH
    refine (hH.reindex e).restrict W hW (fun i => ?_) fun x => ?_
    · rw [hcj]
      simp [S, Rep.restrict, W, Rep.reindex, (hU i).submatrix_eq e he₁ he₂, fromRows_mul,
        fromBlocks_mul_fromRows]
    · simp [W, (hs x).submatrix_eq e he₁ he₂, fromRows_mul, fromBlocks_mul_fromRows]
  let rest : Data G τ Y {b // b ∉ Set.range f} :=
    { rep := S
      H := fun x => (d.H x).submatrix Subtype.val Subtype.val
      H₀ := fun x => (d.H₀ x).submatrix Subtype.val Subtype.val
      ham := key hH d.ham
      ham₀ := key hH₀ d.ham₀
      eqOn := fun x hx => by simp only [d.eqOn hx] }
  have hsum : Data.IsIso r (d'.sum rest) 1 := by
    refine ⟨by simp, by simp, fun i => ?_, fun x => ?_, fun x => ?_⟩
    · rw [cj_one, Matrix.one_mul, Matrix.mul_one]
      show fromBlocks (d'.rep.U i) 0 0 _ = _
      rw [hU' i]
      exact ((hU i).submatrix_eq e he₁ he₂).symm
    · simp only [Matrix.one_mul, Matrix.mul_one, Data.sum_H, hH' x, rest, r, Data.reindex_H]
      exact ((hH x).submatrix_eq e he₁ he₂).symm
    · simp only [Matrix.one_mul, Matrix.mul_one, Data.sum_H₀, hH₀' x, rest, r, Data.reindex_H₀]
      exact ((hH₀ x).submatrix_eq e he₁ he₂).symm
  rw [← Phases.cls_reindex d e, Phases.cls_iso hsum, Phases.cls_sum,
    Phases.cls_eq_zero rest (funext fun x => Matrix.ext fun a b => hrest x _ _ a.2 b.2), add_zero]

end FreeFermion
