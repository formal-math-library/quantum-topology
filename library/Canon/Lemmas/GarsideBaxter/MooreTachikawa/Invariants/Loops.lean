/-
Contractions of vectors, covectors and matrices.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Option
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Contractions of vectors and matrices

A contraction of vectors and matrices is a product of traces of words in the matrices and of
contractions of vectors multiplied by words.  So it lies in a subalgebra that contains these, as
soon as the vectors allowed are stable under the matrices allowed.

## Main results

* `GarsideBaxter.MooreTachikawa.loopSum_mem`: the reduction to contractions without matrices.
-/

namespace GarsideBaxter.MooreTachikawa

open Matrix Function

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n : Type*} [Fintype n]
  {P Z O : Type} [Fintype P] [Fintype O]

/-- The product of the entries of vectors and matrices at the row indices `i` and the column
indices `j`. -/
def slotRows (v : P → n → A) (M : O → Matrix n n A) (i : P ⊕ O → n) (j : O → n) : A :=
  (∏ p, v p (i (.inl p))) * ∏ r, M r (i (.inr r)) (j r)

/-- The sum over the indices of the rows, the column indices being those of the rows to which `σ`
sends them and `Ψ` taking the free ones. -/
def loopSum [DecidableEq P] [DecidableEq O] (v : P → n → A) (M : O → Matrix n n A)
    (σ : Z ⊕ O ≃ P ⊕ O) (Ψ : (Z → n) → A) : A :=
  ∑ i : P ⊕ O → n, slotRows v M i (i ∘ σ ∘ Sum.inr) * Ψ (i ∘ σ ∘ Sum.inl)

variable [DecidableEq P] [DecidableEq O]

/-- Exchanging a summation index with one coordinate. -/
theorem sum_update_swap {X : Type} [Fintype X] [DecidableEq X] (y : X)
    (G : n → (X → n) → A) :
    ∑ a, ∑ i : X → n, G a i = ∑ i : X → n, ∑ b, G (i y) (update i y b) := by
  rw [← Fintype.sum_prod_type' G, Finset.sum_comm, ← Fintype.sum_prod_type'
    (fun b i => G (i y) (update i y b))]
  let e : n × (X → n) ≃ n × (X → n) :=
    ⟨fun p => (p.2 y, update p.2 y p.1), fun p => (p.2 y, update p.2 y p.1),
      fun p => by simp, fun p => by simp⟩
  exact Fintype.sum_equiv e _ _ fun p => by simp [e]

/-- A contraction of vectors from a stable set and matrices from a multiplicatively closed set
lies in every subalgebra containing the traces and the contractions without matrices. -/
theorem loopSum_mem (S : Subalgebra R A) (V : Set (n → A))
    (𝓜 : Set (Matrix n n A)) (hmul : ∀ M ∈ 𝓜, ∀ M' ∈ 𝓜, M * M' ∈ 𝓜)
    (htr : ∀ M ∈ 𝓜, M.trace ∈ S) (hvec : ∀ M ∈ 𝓜, ∀ v ∈ V, M *ᵥ v ∈ V)
    (Ψ : (Z → n) → A)
    (hΨ : ∀ (v : P → n → A) (σ : Z ≃ P), (∀ p, v p ∈ V) →
      ∑ i : P → n, (∏ p, v p (i p)) * Ψ (i ∘ σ) ∈ S)
    (v : P → n → A) (hv : ∀ p, v p ∈ V) (M : O → Matrix n n A) (hM : ∀ r, M r ∈ 𝓜)
    (σ : Z ⊕ O ≃ P ⊕ O) : loopSum v M σ Ψ ∈ S := by
  classical
  induction hd : Fintype.card O using Nat.strong_induction_on generalizing O v with
  | _ d ih =>
    rcases isEmpty_or_nonempty O with h | ⟨⟨r₀⟩⟩
    · have := hΨ v ((Equiv.sumEmpty Z O).symm.trans (σ.trans (Equiv.sumEmpty P O))) hv
      convert this using 1
      refine Fintype.sum_equiv ((Equiv.arrowCongr (Equiv.sumEmpty P O) (Equiv.refl n))) _ _
        fun i => ?_
      simp only [slotRows, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      refine congrArg₂ (· * ·) rfl (congrArg Ψ (funext fun z => ?_))
      simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Equiv.coe_trans, Equiv.symm_apply_apply]
      rfl
    let E : Option {r // r ≠ r₀} ≃ O := Equiv.optionSubtypeNe r₀
    let O' := {r // r ≠ r₀}
    have hcard : Fintype.card O' < d := by
      rw [← hd]
      exact Fintype.card_subtype_lt (x := r₀) (by simp)
    let split : ∀ X : Type, X ⊕ O ≃ Option (X ⊕ O') := fun X =>
      { toFun := Sum.elim (some ∘ Sum.inl) fun r => (E.symm r).map Sum.inr
        invFun := fun o => o.elim (.inr r₀) (Sum.elim Sum.inl fun r => .inr r.1)
        left_inv := by
          rintro (p | r)
          · rfl
          · rcases eq_or_ne r r₀ with rfl | hr
            · simp [E]
            · simp [E, hr]
        right_inv := by
          rintro (_ | p | ⟨r, hr⟩)
          · simp [E]
          · rfl
          · simp [E, hr] }
    let FP := split P
    let FZ := split Z
    let τ : Option (Z ⊕ O') ≃ Option (P ⊕ O') := FZ.symm.trans (σ.trans FP)
    -- the sum with the index of the removed row in front
    have hsum : loopSum v M σ Ψ = ∑ a, ∑ i : P ⊕ O' → n,
        M r₀ a ((τ none).elim a i) * (slotRows v (fun r : O' => M r) i
          (fun r => (τ (some (.inr r))).elim a i) *
            Ψ fun z => (τ (some (.inl z))).elim a i) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv ((Equiv.arrowCongr FP (Equiv.refl n)).trans
        Equiv.piOptionEquivProd) _ _ fun i => ?_
      have hi : ∀ o, i (FP.symm o) = o.elim (i (.inr r₀)) fun x => i (FP.symm (some x)) :=
        fun o => by cases o <;> rfl
      simp only [slotRows]
      rw [← E.prod_comp (fun r => M r (i (.inr r)) _), Fintype.prod_option]
      have hτ : ∀ o, FP.symm (τ o) = σ (FZ.symm o) := fun o => by simp [τ]
      have e0 : i (σ (.inr r₀)) = (τ none).elim (i (.inr r₀)) fun x => i (FP.symm (some x)) := by
        rw [← hi, hτ]; rfl
      have e1 : ∀ r : O', i (σ (.inr r.1)) =
          (τ (some (.inr r))).elim (i (.inr r₀)) fun x => i (FP.symm (some x)) := fun r => by
        rw [← hi, hτ]; rfl
      have e2 : ∀ z : Z, i (σ (.inl z)) =
          (τ (some (.inl z))).elim (i (.inr r₀)) fun x => i (FP.symm (some x)) := fun z => by
        rw [← hi, hτ]; rfl
      change _ * (M r₀ _ (i (σ (.inr r₀))) * ∏ r : O', M r.1 _ (i (σ (.inr r.1)))) * _ = _
      rw [e0, show (i ∘ σ ∘ Sum.inl) = _ from funext e2]
      simp only [e1]
      simp only [Equiv.trans_apply, Equiv.piOptionEquivProd_apply, Equiv.arrowCongr_apply,
        Equiv.refl_apply, Function.comp_apply, Equiv.optionSubtypeNe_none,
        Equiv.optionSubtypeNe_some, E]
      have f1 : ∀ p, FP.symm (some (.inl p)) = .inl p := fun p => rfl
      have f2 : ∀ r : O', FP.symm (some (.inr r)) = .inr r.1 := fun r => rfl
      simp only [show FP.symm none = Sum.inr r₀ from rfl, f1, f2]
      ring
    rw [hsum]
    by_cases hn : τ none = none
    · have hs : ∀ x, τ (some x) = some (τ.removeNone x) := fun x =>
        (Equiv.removeNone_some τ (Option.ne_none_iff_exists'.1
          fun h => Option.some_ne_none x (τ.injective (h.trans hn.symm)))).symm
      simp only [hn, hs, Option.elim_none, Option.elim_some, ← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_mem (htr _ (hM r₀))
        (ih _ hcard (O := O') v hv (fun r => M r) (fun r => hM r) τ.removeNone rfl)
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨x₀, hx₀⟩ : ∃ x, τ (some x) = none := by
      obtain ⟨o, ho⟩ := τ.surjective none
      cases o with
      | none => exact absurd ho hn
      | some x => exact ⟨x, ho⟩
    have hy₀ : τ.removeNone x₀ = y :=
      Option.some_injective _ ((Equiv.removeNone_none τ hx₀).trans hy)
    have helim : ∀ (a : n) (i : P ⊕ O' → n) x,
        (τ (some x)).elim a i = update i y a (τ.removeNone x) := fun a i x => by
      by_cases hx : x = x₀
      · subst hx; rw [hx₀, hy₀, update_self]; rfl
      · rw [update_of_ne (hy₀ ▸ τ.removeNone.injective.ne hx),
          ← Equiv.removeNone_some τ (Option.ne_none_iff_exists'.1 fun h =>
            hx (Option.some_injective _ (τ.injective (h.trans hx₀.symm))))]
        rfl
    simp only [helim, hy, Option.elim_some]
    rw [sum_update_swap y]
    simp only [update_self, update_idem, update_eq_self, ← mul_assoc, ← Finset.sum_mul]
    rcases y with p | r
    · -- the removed matrix multiplies a vector
      have key := ih _ hcard (O := O') (update v p (M r₀ *ᵥ v p)) (fun q => ?_) (fun r => M r)
        (fun r => hM r) τ.removeNone rfl
      refine (congrArg (· ∈ S) ?_).mpr key
      · refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
        simp only [slotRows]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun q => update v p (M r₀ *ᵥ v p) q (i (.inl q))) (Finset.mem_univ p), update_self]
        rw [show (M r₀ *ᵥ v p) (i (.inl p)) = ∑ b, M r₀ (i (.inl p)) b * v p b from rfl,
          Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), update_self]
        have e : ∀ q ∈ Finset.univ.erase p, v q (update i (.inl p) b (.inl q)) =
            update v p (M r₀ *ᵥ v p) q (i (.inl q)) := fun q hq => by
          rw [update_of_ne (Sum.inl_injective.ne (Finset.ne_of_mem_erase hq)),
            update_of_ne (Finset.ne_of_mem_erase hq)]
        rw [Finset.prod_congr rfl e]
        simp only [update_of_ne Sum.inr_ne_inl, Function.comp_apply]
        ring
      · by_cases hq : q = p
        · subst hq; rw [update_self]; exact hvec _ (hM r₀) _ (hv q)
        · rw [update_of_ne hq]; exact hv q
    · -- the removed matrix multiplies another one
      have key := ih _ hcard (O := O') v hv (update (fun r : O' => M r) r (M r₀ * M r))
        (fun q => ?_) τ.removeNone rfl
      refine (congrArg (· ∈ S) ?_).mpr key
      · refine Finset.sum_congr rfl fun i _ => congrArg (· * _) ?_
        simp only [slotRows, update_of_ne Sum.inl_ne_inr]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), update_self,
          mul_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), update_self]
        have e : ∀ q ∈ Finset.univ.erase r, M q.1 (update i (.inr r) b (.inr q))
              (i (τ.removeNone (.inr q))) =
            update (fun r : O' => M r.1) r (M r₀ * M r.1) q (i (.inr q))
              (i (τ.removeNone (.inr q))) := fun q hq => by
          rw [update_of_ne (Sum.inr_injective.ne (Finset.ne_of_mem_erase hq)),
            update_of_ne (Finset.ne_of_mem_erase hq)]
        rw [Finset.prod_congr rfl e]
        simp only [Function.comp_apply]
        ring
      · by_cases hq : q = r
        · subst hq; rw [update_self]; exact hmul _ (hM r₀) _ (hM q.1)
        · rw [update_of_ne hq]; exact hM q

end GarsideBaxter.MooreTachikawa
