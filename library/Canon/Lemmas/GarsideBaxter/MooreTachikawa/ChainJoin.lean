/-
Chains of trinions glue to chains.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Chain
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.CotangentUnit

/-!
# Gluing chains

Two chains with `m + 1` and `n + 1` legs joined along any legs give the chain with `m + n` legs.

## Main definitions

* `GarsideBaxter.MooreTachikawa.Trinion.IsChain D n X`: `X` is the chain with `n` legs, its legs
  named by another type.

## Main results

* `GarsideBaxter.MooreTachikawa.Trinion.IsChain.join`: joins of chains are chains.
-/

noncomputable section

open RightComodule TensorProduct
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β γ δ : Type}

namespace Trinion

variable [Algebra.Smooth ℂ G.functions] (D : Trinion G) {μ : G.functions →ₗ[ℂ] ℂ}

/-- The algebra `X` is the chain with `n` legs for some naming of its legs. -/
def IsChain (n : ℕ) (X : HamiltonianAlgebra fun _ : α ↦ G) : Prop :=
  ∃ σ : α ≃ Fin n, X.Isomorphic ((D.chain n).reindex σ)

variable {D} {n m : ℕ} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {Y : HamiltonianAlgebra fun _ : β ↦ G}

/-- A chain is the chain for every naming of its legs. -/
theorem IsChain.isomorphic (hμ : IsNormalizedIntegral μ) (h : D.IsChain n X) (σ : α ≃ Fin n) :
    X.Isomorphic ((D.chain n).reindex σ) := by
  obtain ⟨τ, hτ⟩ := h
  refine isomorphic_trans hτ (isomorphic_trans
    (isomorphic_reindex (D.chain_symm hμ n (τ.symm.trans σ)) τ) ?_)
  refine isomorphic_trans (reindex_reindex _ _ _) ?_
  rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  exact isomorphic_refl _

/-- Chains with the same legs are isomorphic. -/
theorem IsChain.unique (hμ : IsNormalizedIntegral μ) {X' : HamiltonianAlgebra fun _ : α ↦ G}
    (h : D.IsChain n X) (h' : D.IsChain n X') : X.Isomorphic X' := by
  obtain ⟨σ, hσ⟩ := h
  exact isomorphic_trans hσ (isomorphic_symm (h'.isomorphic hμ σ))

/-- A relabelled chain is a chain. -/
theorem IsChain.reindex (h : D.IsChain n X) (τ : γ ≃ α) : D.IsChain n (X.reindex τ) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨τ.trans σ, isomorphic_trans (isomorphic_reindex hσ τ) (reindex_reindex _ _ _)⟩

/-- An algebra isomorphic to a chain is a chain. -/
theorem IsChain.of_isomorphic {X' : HamiltonianAlgebra fun _ : α ↦ G} (h : D.IsChain n X)
    (hX : X'.Isomorphic X) : D.IsChain n X' := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, isomorphic_trans hX hσ⟩

/-- The chain is a chain. -/
theorem isChain_chain (n : ℕ) : D.IsChain n (D.chain n) :=
  ⟨Equiv.refl _, reindex_refl _⟩

/-- A chain stays one when the number of its legs is rewritten. -/
theorem IsChain.cast {n' : ℕ} (h : D.IsChain n X) (hn : n = n') : D.IsChain n' X := hn ▸ h

/-- A chain with `n` legs has `n` legs. -/
theorem IsChain.card_eq (h : D.IsChain n X) : Nat.card α = n := by
  obtain ⟨σ, -⟩ := h
  rw [Nat.card_congr σ, Nat.card_fin]

/-- The legs of a chain are finite. -/
theorem IsChain.finite (h : D.IsChain n X) : Finite α :=
  Finite.of_equiv _ h.choose.symm

/-- Chains are of finite type. -/
theorem IsChain.finiteType (hμ : IsNormalizedIntegral μ) (h : D.IsChain n X) :
    Algebra.FiniteType ℂ X.carrier := by
  obtain ⟨σ, hf⟩ := h
  obtain ⟨f, -⟩ := isomorphic_iff.1 hf
  have := D.finiteType_chain hμ n
  have : Algebra.FiniteType ℂ ((D.chain n).reindex σ).carrier := ‹_›
  exact Algebra.FiniteType.equiv this f.symm

/-- Chains are reduced. -/
theorem IsChain.isReduced (h : D.IsChain n X) : IsReduced X.carrier := by
  obtain ⟨σ, hf⟩ := h
  obtain ⟨f, -⟩ := isomorphic_iff.1 hf
  have := D.isReduced_chain n
  have : IsReduced ((D.chain n).reindex σ).carrier := ‹_›
  exact isReduced_of_injective f f.injective

/-- A join of chains is the join of the standard chains, relabelled. -/
theorem IsChain.isJoin_chain (hμ : IsNormalizedIntegral μ) (hX : D.IsChain m X)
    (hY : D.IsChain n Y) (σ : α ≃ Fin m) (τ : β ≃ Fin n) {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    {a : α} {b : β} {e : γ → α ⊕ β} (h : IsJoin D.involution X Y a b e Z) :
    IsJoin D.involution (D.chain m) (D.chain n) (σ a) (τ b) (fun c ↦ (e c).map σ τ) Z := by
  have h₁ := h.of_isomorphic_source (isomorphic_symm (hX.isomorphic hμ σ))
    (isomorphic_symm (hY.isomorphic hμ τ))
  have h₂ := (h₁.reindex_left (σ := σ.symm) (a' := σ a) (e' := fun c ↦ (e c).map σ id)
    (σ.symm_apply_apply a) fun c ↦ by cases e c <;> simp).reindex_right (τ := τ.symm)
      (b' := τ b) (e' := fun c ↦ (e c).map σ τ) (τ.symm_apply_apply b)
      fun c ↦ by cases e c <;> simp
  refine h₂.of_isomorphic_source ?_ ?_
  · refine isomorphic_symm (isomorphic_trans (reindex_reindex _ _ _) ?_)
    rw [Equiv.symm_trans_self]
    exact isomorphic_symm (reindex_refl _)
  · refine isomorphic_symm (isomorphic_trans (reindex_reindex _ _ _) ?_)
    rw [Equiv.symm_trans_self]
    exact isomorphic_symm (reindex_refl _)

variable (D) in
/-- Joins of chains with `m + 1` and `n + 1` legs are chains with `m + n` legs. -/
def JoinsTo (m n : ℕ) : Prop :=
  ∀ (α β γ : Type) (X : HamiltonianAlgebra fun _ : α ↦ G) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    (Z : HamiltonianAlgebra fun _ : γ ↦ G) (a : α) (b : β) (e : γ → α ⊕ β),
    D.IsChain (m + 1) X → D.IsChain (n + 1) Y → IsJoinPairing a b e →
    IsJoin D.involution X Y a b e Z →
    D.IsChain (m + n) Z

/-- It is enough to exhibit one join of the standard chains. -/
theorem joinsTo_of_isJoin (hμ : IsNormalizedIntegral μ) {a : Fin (m + 1)} {b : Fin (n + 1)}
    {Z : HamiltonianAlgebra fun _ : γ ↦ G} {e : γ → Fin (m + 1) ⊕ Fin (n + 1)}
    (he : IsJoinPairing a b e) (h : IsJoin D.involution (D.chain (m + 1)) (D.chain (n + 1)) a b e Z)
    (hZ : D.IsChain (m + n) Z) : D.JoinsTo m n := by
  intro α β γ' X Y Z' a' b' e' hX hY he' h'
  obtain ⟨σ₀, -⟩ := id hX
  obtain ⟨τ₀, -⟩ := id hY
  let σ := σ₀.trans (Equiv.swap (σ₀ a') a)
  let τ := τ₀.trans (Equiv.swap (τ₀ b') b)
  have hσ : σ a' = a := Equiv.swap_apply_left _ _
  have hτ : τ b' = b := Equiv.swap_apply_left _ _
  have hj := hX.isJoin_chain hμ hY σ τ h'
  rw [hσ, hτ] at hj
  have hp : IsJoinPairing a b (fun c ↦ (e' c).map σ τ) := by
    have := (σ.sumCongr τ).bijective.comp he'
    rwa [Sum.comp_elim, Sum.comp_elim,
      show (σ.sumCongr τ) ∘ (fun _ : Unit ↦ Sum.inl a') = fun _ ↦ Sum.inl a from
        funext fun _ ↦ congrArg Sum.inl hσ,
      show (σ.sumCongr τ) ∘ (fun _ : Unit ↦ Sum.inr b') = fun _ ↦ Sum.inr b from
        funext fun _ ↦ congrArg Sum.inr hτ] at this
  obtain ⟨ρ, hρ⟩ := he.exists_equiv hp
  have := h.reindex ρ
  rw [hρ] at this
  exact (hZ.reindex ρ).of_isomorphic (hj.isomorphic this)

/-- The order of the two chains does not matter. -/
theorem JoinsTo.symm (h : D.JoinsTo n m) : D.JoinsTo m n := by
  intro α β γ X Y Z a b e hX hY he hj
  have hp : IsJoinPairing b a (Sum.swap ∘ e) := by
    have hfin : Finite α := hX.finite
    have : Finite β := hY.finite
    have : Finite γ := Finite.of_injective e
      fun x y hxy ↦ Sum.inl_injective (he.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) hxy)
    refine IsJoinPairing.of_injective (Sum.swap_leftInverse.injective.comp ?_)
      (fun c ↦ ⟨fun hc ↦ (he.ne c).2 ?_, fun hc ↦ (he.ne c).1 ?_⟩) ?_
    · exact fun x y hxy ↦ Sum.inl_injective (he.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) hxy)
    · simpa using congrArg Sum.swap hc
    · simpa using congrArg Sum.swap hc
    · rw [he.card_add_two, Nat.card_sum, add_comm]
  exact add_comm n m ▸ h _ _ _ Y X Z b a _ hY hX hp (hj.comm he.injective)

/-- Joining with a chain of two legs changes nothing. -/
theorem joinsTo_one (hμ : IsNormalizedIntegral μ) (m : ℕ) : D.JoinsTo m 1 := by
  refine JoinsTo.symm ?_
  let τ : Unit ⊕ Unit ≃ Fin 2 :=
    (finOneEquiv.symm.sumCongr finOneEquiv.symm).trans finSumFinEquiv
  let T := (D.chain 2).reindex τ
  have hT : (twist D.involution T Sum.isRight).split.IsCotangent := by
    refine D.pants_cap T ?_
    have := D.isJoin_chain_two.reindex τ
    rwa [show cappedLegs ∘ τ = Sum.elim (fun _ ↦ Sum.inl 0) (fun _ ↦ Sum.inl 1) from
      funext fun x ↦ by rcases x with u | u <;> rfl] at this
  have := D.finiteType_chain hμ (m + 1)
  have := D.isReduced_chain (m + 1)
  have h := isJoin_cotangent D.involution hT (D.chain (m + 1)) (0 : Fin (m + 1))
  let e : Fin (m + 1) → Fin 2 ⊕ Fin (m + 1) := fun b ↦
    if b = 0 then Sum.inl 1 else Sum.inr b
  have h' : IsJoin D.involution (D.chain 2) (D.chain (m + 1)) 0 0 e (D.chain (m + 1)) := by
    refine IsJoin.of_isomorphic_source ?_ (isomorphic_trans (reindex_refl _) ?_)
      (isomorphic_refl _) (X := T.reindex τ.symm)
    · refine IsJoin.reindex_left (a := (Sum.inl () : Unit ⊕ Unit)) h (by decide) fun c ↦ ?_
      simp only [e]
      by_cases hc : c = 0
      · simp only [hc, if_pos, Sum.map_inl]; rfl
      · simp [hc]
    · refine isomorphic_symm (isomorphic_trans (reindex_reindex _ _ _) ?_)
      rw [Equiv.symm_trans_self]
      exact isomorphic_refl _
  refine joinsTo_of_isJoin (m := 1) (n := m) hμ ?_ h' (by rw [add_comm]; exact isChain_chain _)
  refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp; omega)
  · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [e]
  · by_cases hc : c = 0 <;> simp [e, hc]

/-- Joining with a trinion adds a leg. -/
theorem joinsTo_two (hμ : IsNormalizedIntegral μ) : ∀ m, D.JoinsTo m 2
  | 0 => by
    refine JoinsTo.symm ?_
    have hp : D.pants = D.chain 3 := by rw [chain]
    have h := hp ▸ D.isJoin_chain_two
    refine joinsTo_of_isJoin (m := 2) (n := 0) hμ
      (e := fun x ↦ (cappedLegs x).map id finOneEquiv.symm) (a := 2) (b := 0) ?_ ?_
      (isChain_chain 2)
    · refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp)
      · fin_cases x <;> fin_cases y <;> simp_all [cappedLegs]
      · fin_cases c <;> simp [cappedLegs]
    · rw [show D.chain (0 + 1) = D.cap.reindex finOneEquiv from by rw [chain]]
      exact h.reindex_right (finOneEquiv.apply_symm_apply ()) fun c ↦ by
        rw [Sum.map_map]; fin_cases c <;> rfl
  | 1 => (joinsTo_one hμ 2).symm
  | k + 2 => by
    have h := D.isJoin_chain_succ k
    rw [show D.pants = D.chain 3 by rw [chain]] at h
    exact joinsTo_of_isJoin (m := k + 2) (n := 2) hμ (isJoinPairing_chainLegs (k + 2)) h
      (isChain_chain _)

/-- Joining two caps gives the chain without legs. -/
theorem joinsTo_zero_zero (hμ : IsNormalizedIntegral μ) : D.JoinsTo 0 0 := by
  have hc : D.chain 1 = D.cap.reindex finOneEquiv := by rw [chain]
  refine joinsTo_of_isJoin (m := 0) (n := 0) hμ (a := 0) (b := 0)
    (e := (Fin.elim0 : Fin 0 → Fin 1 ⊕ Fin 1)) ?_ ?_ (isChain_chain 0)
  · exact IsJoinPairing.of_injective (fun x ↦ x.elim0) (fun c ↦ c.elim0) (by simp)
  · rw [show D.chain (0 + 1) = D.cap.reindex finOneEquiv from hc]
    exact (D.isJoin_chain_zero.reindex_left (e' := fun c : Fin 0 ↦ c.elim0)
      (finOneEquiv.apply_symm_apply ()) fun c ↦ c.elim0).reindex_right
        (finOneEquiv.apply_symm_apply ()) fun c ↦ c.elim0

/-- A longer second chain, through associativity. -/
theorem joinsTo_succ (hμ : IsNormalizedIntegral μ) (m k : ℕ) (hk : D.JoinsTo m (k + 2)) :
    D.JoinsTo m (k + 3) := by
  have hW : D.pants = D.chain 3 := by rw [chain]
  have := D.finiteType_chain hμ (m + 1)
  have := D.isReduced_chain (m + 1)
  have := D.finiteType_chain hμ (k + 3)
  have := D.finiteType_pants
  have := D.isReduced_pants
  -- the first chain joined with all but the last trinion
  let a : Fin (m + 1) := 0
  let eU : Fin (m + (k + 2)) → Fin (m + 1) ⊕ Fin (k + 3) :=
    Fin.addCases (fun x ↦ Sum.inl x.succ) fun x ↦ Sum.inr x.succ
  have hpU : IsJoinPairing a (0 : Fin (k + 3)) eU := by
    refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp; omega)
    · induction x using Fin.addCases <;> induction y using Fin.addCases <;> simp_all [eU]
    · induction c using Fin.addCases <;> simp [eU, a]
  obtain ⟨U, hU⟩ := exists_isJoin D.involution (D.chain (m + 1)) (D.chain (k + 3)) hpU.injective
  have hUc : D.IsChain (m + k + 1 + 1) U :=
    (hk _ _ _ _ _ U _ _ eU (isChain_chain _) (isChain_chain _) hpU hU).cast (by omega)
  let u : Fin (m + (k + 2)) := Fin.natAdd m (Fin.last (k + 1))
  have hu : eU u = Sum.inr (Fin.last (k + 2)) := by simp [eU, u, -Fin.natAdd_last]
  let g : Fin (m + (k + 3)) → Fin (m + (k + 2)) ⊕ Fin 3 :=
    Fin.addCases (fun x ↦ Sum.inl (Fin.castAdd (k + 2) x))
      (Fin.lastCases (Sum.inr 2) (Fin.lastCases (Sum.inr 1)
        fun x ↦ Sum.inl (Fin.natAdd m x.castSucc)))
  let h : Fin (m + (k + 3)) → Fin (m + 1) ⊕ Fin (k + 4) :=
    Fin.addCases (fun x ↦ Sum.inl x.succ) fun x ↦ Sum.inr x.succ
  have hpg : IsJoinPairing u (0 : Fin 3) g := by
    refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp; omega)
    · have key : ∀ x, Sum.elim Fin.val (fun t : Fin 3 ↦ m + k + (t : ℕ)) (g x) = (x : ℕ) :=
        fun x ↦ by
        induction x using Fin.addCases with
        | left x => simp [g]
        | right x =>
          induction x using Fin.lastCases with
          | last => simp [g, -Fin.natAdd_last]; omega
          | cast x =>
            induction x using Fin.lastCases <;> simp [g, -Fin.natAdd_last]
            omega
      exact Fin.ext ((key x).symm.trans ((congrArg _ hxy).trans (key y)))
    · induction c using Fin.addCases with
      | left x => have := x.isLt; simp [g, u, Fin.ext_iff]; omega
      | right x =>
        induction x using Fin.lastCases with
        | last => simp [g, -Fin.natAdd_last]
        | cast x =>
          induction x using Fin.lastCases with
          | last => simp [g, -Fin.natAdd_last]
          | cast x => have := x.isLt; simp [g, u, Fin.ext_iff, -Fin.natAdd_last]; omega
  obtain ⟨P, hP⟩ := exists_isJoin D.involution U D.pants hpg.injective
  have hPc : D.IsChain (m + k + 1 + 2) P :=
    joinsTo_two hμ _ _ _ _ U D.pants P u 0 g hUc (by rw [hW]; exact isChain_chain 3) hpg hP
  have hph : IsJoinPairing a (0 : Fin (k + 4)) h := by
    refine IsJoinPairing.of_injective (fun x y hxy ↦ ?_) (fun c ↦ ?_) (by simp; omega)
    · induction x using Fin.addCases <;> induction y using Fin.addCases <;> simp_all [h]
    · induction c using Fin.addCases <;> simp [h, a]
  obtain ⟨Q, hQ⟩ := exists_isJoin D.involution (D.chain (m + 1)) (D.chain (k + 4)) hph.injective
  have h0 : chainLegs (k + 2) 0 = Sum.inl 0 := by
    rw [show (0 : Fin (k + 4)) = (0 : Fin (k + 2)).castSucc.castSucc from rfl,
      chainLegs_castSucc_castSucc]
    rfl
  have hiso := IsJoin.assoc hμ hU hP (D.isJoin_chain_succ k) hQ hu h0 hpU.injective
    hpg.injective (isJoinPairing_chainLegs (k + 2)).injective hph.injective fun x ↦ by
      induction x using Fin.addCases with
      | left x => simp [g, h, eU]
      | right x =>
        induction x using Fin.lastCases with
        | last => simp [g, h, -Fin.natAdd_last]
        | cast x =>
          induction x using Fin.lastCases with
          | last =>
            simp only [g, h, Fin.addCases_right, Fin.lastCases_castSucc, Fin.lastCases_last,
              Sum.map_inr, Fin.succ_castSucc, Fin.succ_last, Equiv.sumAssoc_apply_inr]
            simp
          | cast x =>
            simp only [g, h, eU, Fin.addCases_right, Fin.lastCases_castSucc, Sum.map_inl,
              Sum.map_inr, Fin.succ_castSucc, Equiv.sumAssoc_apply_inl_inr,
              chainLegs_castSucc_castSucc]
  exact joinsTo_of_isJoin hμ hph (hQ.of_isomorphic (isomorphic_symm hiso))
    (hPc.cast (by omega))

/-- Joins of chains are chains. -/
theorem IsChain.join (hμ : IsNormalizedIntegral μ) {Z : HamiltonianAlgebra fun _ : γ ↦ G}
    {a : α} {b : β} {e : γ → α ⊕ β} (hX : D.IsChain (m + 1) X) (hY : D.IsChain (n + 1) Y)
    (he : IsJoinPairing a b e) (h : IsJoin D.involution X Y a b e Z) : D.IsChain (m + n) Z := by
  have two : ∀ n m, D.JoinsTo m (n + 2) := fun n ↦ by
    induction n with
    | zero => exact joinsTo_two hμ
    | succ n ih => exact fun m ↦ joinsTo_succ hμ m n (ih m)
  have all : D.JoinsTo m n := by
    rcases n with _ | _ | n
    · rcases m with _ | _ | m
      · exact joinsTo_zero_zero hμ
      · exact (joinsTo_one hμ 0).symm
      · exact (two m 0).symm
    · exact joinsTo_one hμ m
    · exact two n m
  exact all _ _ _ X Y Z a b e hX hY he h

end Trinion

end GarsideBaxter.MooreTachikawa
