/-
The crossings in the blocks of the generator of a box.
-/
import Canon.KLR.DividedSequenceIdempotent
import Canon.Lemmas.FurtherTheory.KLR.NilSplitter
import Canon.Lemmas.FloerLinks.Webster.CapCoherenceSequence
import Canon.Lemmas.KLR.DividedSequenceIdempotent
import Canon.Lemmas.KLR.NilHeckeBothEnds

/-!
# The blocks of the generator of a box

The idempotent of a sequence of divided powers kills the crossings in each block, and what these
crossings kill is in the image of the longest crossings of the blocks of one label.

## Main results

* `FurtherNotions.Webster.exists_seq_dividedSeqIdem`: the crossings in the blocks are killed.
* `FurtherNotions.Webster.exists_blocksLong_eq`: the image of the longest crossings.
-/

open scoped TensorProduct

namespace FurtherNotions.Webster

open KLRAlgebra FloerLinks.Webster

/-- The labels of two sequences in a row. -/
theorem blockLabels_append {I : Type*} (s t : List (I × ℕ)) :
    blockLabels (s ++ t) = blockLabels s ++ blockLabels t := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [blockLabels, ih]

/-- The labels of a sequence make up its content. -/
theorem coe_blockLabels {I : Type*} (s : List (I × ℕ)) :
    (blockLabels s : Multiset I) = KLRAlgebra.divContent s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [KLRAlgebra.divContent, blockLabels, ← Multiset.coe_add, ih, Multiset.nsmul_singleton]
    rfl

section Generator

variable {I : Type*} {k : Type*} [Field k] {N : Type*} [AddCommGroup N]
  [Module k N] {Q : I → I → MvPolynomial (Fin 2) k} {O : StrandOps I k N} {n : ℕ}

/-- The staircase of the restrictions of maps is that of the maps. -/
theorem coe_nilStair_restrict {p : Submodule k N} {F : ℕ → Module.End k N}
    (hF : ∀ r, ∀ v ∈ p, F r v ∈ p) (m : ℕ) (v : p) :
    (nilStair (fun r => (F r).restrict (hF r)) m v : N) = nilStair F m v := by
  have hd : ∀ (c : ℕ) (u : p),
      (nilDots (fun r => (F r).restrict (hF r)) c u : N) = nilDots F c u := by
    intro c
    induction c with
    | zero => intro u; rfl
    | succ c ih =>
      intro u
      simp only [nilDots, Module.End.mul_apply]
      rw [ih]
      rfl
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [nilStair, Module.End.mul_apply]
    rw [hd, ih]

/-- A vector killed by the crossings within the blocks of label `i` is in the image of their
longest words. -/
theorem exists_blocksLong_eq [DecidableEq I] (h : O.IsKLR Q 1 n) {L : ℕ → I} (i : I) :
    ∀ (s : List (I × ℕ)) (q : ℕ), q + (blockLabels s).length ≤ n →
      (∀ r (hr : r < (blockLabels s).length), L (q + 1 + r) = (blockLabels s)[r]) →
      ∀ G ∈ O.state L, (∀ s₁ p s₂, s = s₁ ++ p :: s₂ → p.1 = i → ∀ r, r + 1 < p.2 →
          O.T (q + 1 + ((blockLabels s₁).length + r)) G = 0) →
        ∃ v ∈ O.state L, blocksLong O.T i s q v = G
  | [], _, _, _, G, hG, _ => ⟨G, hG, rfl⟩
  | p :: s, q, hqn, hlab, G, hG, hkill => by
    rw [length_blockLabels_cons] at hqn
    have hlab' : ∀ r (hr : r < (blockLabels s).length),
        L (q + p.2 + 1 + r) = (blockLabels s)[r] := fun r hr => by
      rw [show q + p.2 + 1 + r = q + 1 + (p.2 + r) by omega,
        hlab (p.2 + r) (by rw [length_blockLabels_cons]; omega)]
      simp only [blockLabels]
      rw [List.getElem_append_right (by simp)]
      simp
    have hkill' : ∀ (G' : N), (∀ s₁ p' s₂, s = s₁ ++ p' :: s₂ → p'.1 = i → ∀ r, r + 1 < p'.2 →
        O.T (q + p.2 + 1 + ((blockLabels s₁).length + r)) G' = 0) → G' ∈ O.state L →
          ∃ v ∈ O.state L, blocksLong O.T i s (q + p.2) v = G' := fun G' hk hG' =>
      exists_blocksLong_eq h i s (q + p.2) (by omega) hlab' G' hG' hk
    have hrest : ∀ s₁ p' s₂, s = s₁ ++ p' :: s₂ → p'.1 = i → ∀ r, r + 1 < p'.2 →
        O.T (q + p.2 + 1 + ((blockLabels s₁).length + r)) G = 0 := by
      intro s₁ p' s₂ he hp r hr
      have := hkill (p :: s₁) p' s₂ (by rw [he]; rfl) hp r hr
      rwa [length_blockLabels_cons, show q + 1 + (p.2 + (blockLabels s₁).length + r) =
        q + p.2 + 1 + ((blockLabels s₁).length + r) by omega] at this
    have hone : (p.1 ≠ i ∨ p.2 = 0) → ∃ v ∈ O.state L, blocksLong O.T i (p :: s) q v = G := by
      intro hp
      obtain ⟨v, hv, he⟩ := hkill' G hrest hG
      refine ⟨v, hv, ?_⟩
      rcases hp with hp | hp
      · simpa [blocksLong, hp] using he
      · by_cases hp' : p.1 = i <;> simpa [blocksLong, hp, hp'] using he
    by_cases hi : p.1 = i
    swap
    · exact hone (.inl hi)
    rcases Nat.eq_zero_or_pos p.2 with h0 | h0
    · exact hone (.inr h0)
    obtain ⟨b, hb⟩ : ∃ b, p.2 = b + 1 := ⟨p.2 - 1, by omega⟩
    have hc : ∀ r ≤ b, L (q + 1 + r) = i := fun r hr => by
      rw [hlab r (by rw [length_blockLabels_cons]; omega), ← hi]
      simp only [blockLabels]
      rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
    have hH := h.isNilHecke_resT (q := q + 1) (a := b) (Nat.le_add_left 1 q) (by omega) hc
    have hm := h.T_mem_block (q := q + 1) (a := b) (Nat.le_add_left 1 q) (by omega) hc
    set Y : ℕ → Module.End k N := fun r => O.ev (MvPolynomial.X (q + 1 + r)) with hY
    have hYm : ∀ r, ∀ v ∈ O.state L, Y r v ∈ O.state L := fun r => h.ev_mem _ L
    set G' := nilStair Y p.2 G
    have hG' : G' ∈ O.state L := by
      have := (nilStair (fun r => (Y r).restrict (hYm r)) p.2 ⟨G, hG⟩).2
      rwa [coe_nilStair_restrict] at this
    obtain ⟨v, hv, he⟩ := hkill' G' (fun s₁ p' s₂ hs hp r hr => by
      have hlen := congrArg (fun t => (blockLabels t).length) hs
      simp only [blockLabels_append, List.length_append, length_blockLabels_cons] at hlen
      have hcm : Commute (O.T (q + p.2 + 1 + ((blockLabels s₁).length + r))) (nilStair Y p.2) :=
        FurtherTheory.commute_nilStair fun c hc' =>
          h.T_dot _ _ (by omega) (by omega) (by omega) (by omega)
      rw [← Module.End.mul_apply, hcm.eq, Module.End.mul_apply, hrest s₁ p' s₂ hs hp r hr,
        map_zero]) hG'
    refine ⟨v, hv, ?_⟩
    rw [blocksLong, if_pos hi, Module.End.mul_apply, he]
    rcases eq_or_ne (⟨G, hG⟩ : O.state L) 0 with hzero | hne
    · have : G = 0 := congrArg Subtype.val hzero
      simp [G', this]
    · obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hne
      set y : Module.End k (O.state L) :=
        LinearMap.smulRight ((φ ⟨G, hG⟩)⁻¹ • φ) (⟨G, hG⟩ : O.state L)
      have hy : y ⟨G, hG⟩ = ⟨G, hG⟩ := by simp [y, inv_mul_cancel₀ hφ]
      have hT : ∀ a, a + 1 < b + 1 → O.resT L (q + 1) a * y = 0 := fun a ha => by
        refine LinearMap.ext fun u => Subtype.ext ?_
        have hk : O.T (q + 1 + a) G = 0 := by
          simpa [blockLabels] using hkill [] p s rfl hi a (by omega)
        simp [y, Module.End.mul_apply, StrandOps.coe_resT (hm a (by omega)), hk]
      have h1 := congrArg (fun F : Module.End k (O.state L) => ((F ⟨G, hG⟩ : O.state L) : N))
        (hH.nilLong_mul_nilStair_mul y hT)
      simp only [Module.End.mul_apply, hy] at h1
      rw [StrandOps.coe_nilLong_resT (fun a ha => hm a (by omega)), coe_nilStair_restrict hYm,
        ← hb] at h1
      exact h1

end Generator

section Sequence

variable {I : Type*} {k : Type*} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The idempotent of a divided-power sequence absorbs the vertical strands with its labels and
kills the crossings within a block. -/
theorem exists_seq_dividedSeqIdem :
    ∀ w : List (I × ℕ), ∃ s : Seq (divContent w), List.ofFn s.1 = blockLabels w ∧
      dividedSeqIdem Q w * idem Q s = dividedSeqIdem Q w ∧
      ∀ w₁ p w₂, w = w₁ ++ p :: w₂ → ∀ r, r + 1 < p.2 →
        ∀ a : Fin (Multiset.card (divContent w) - 1), (a : ℕ) = (blockLabels w₁).length + r →
          dividedSeqIdem Q w * cross Q a s = 0 := by
  intro w
  induction w with
  | nil =>
    obtain ⟨s⟩ := Seq.nonempty (divContent ([] : List (I × ℕ)))
    refine ⟨s, List.ofFn_zero, ?_, fun w₁ p w₂ h => by simp at h⟩
    show (1 : KLRAlgebra Q (divContent ([] : List (I × ℕ)))) * idem Q s = 1
    exact (one_mul _).trans
      (idem_eq_one_of_forall_eq Q (fun x hx => absurd hx (Multiset.notMem_zero x)) s)
  | cons q w ih =>
    obtain ⟨s, hs, hidem, hkill⟩ := ih
    obtain ⟨t⟩ := Seq.nonempty (q.2 • ({q.1} : Multiset I))
    have hall := forall_eq_nsmul_singleton q.1 q.2
    have ht : idem Q t = 1 := idem_eq_one_of_forall_eq Q hall t
    have ht' : List.ofFn t.1 = List.replicate q.2 q.1 := by
      refine List.eq_replicate_iff.2
        ⟨by rw [List.length_ofFn, card_nsmul_singleton], fun x hx => ?_⟩
      obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      have hm : ∀ y ∈ q.2 • ({q.1} : Multiset I), y = q.1 := fun y hy => by
        rw [Multiset.nsmul_singleton] at hy
        exact Multiset.eq_of_mem_replicate hy
      exact hm _ (t.mem a)
    have hlen : Multiset.card (divContent w) = (blockLabels w).length := by
      rw [← hs, List.length_ofFn]
    have key : List.ofFn (t.append s).1 = blockLabels (q :: w) ∧
        juxt Q _ _ (nilIdem Q q.1 q.2 ⊗ₜ[k] dividedSeqIdem Q w) * idem Q (t.append s) =
          juxt Q _ _ (nilIdem Q q.1 q.2 ⊗ₜ[k] dividedSeqIdem Q w) ∧
        ∀ w₁ p w₂, q :: w = w₁ ++ p :: w₂ → ∀ r, r + 1 < p.2 →
          ∀ a : Fin (Multiset.card (q.2 • ({q.1} : Multiset I) + divContent w) - 1),
            (a : ℕ) = (blockLabels w₁).length + r →
              juxt Q _ _ (nilIdem Q q.1 q.2 ⊗ₜ[k] dividedSeqIdem Q w) *
                cross Q a (t.append s) = 0 := by
      refine ⟨?_, ?_, ?_⟩
      · have happ : List.ofFn (t.append s).1 = List.ofFn t.1 ++ List.ofFn s.1 := by
          rw [← List.ofFn_fin_append]
          exact (List.ofFn_congr (Multiset.card_add _ _) _).trans rfl
        rw [happ, hs, ht']
        rfl
      · rw [← juxt_idem_tmul_idem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, ht, mul_one,
          hidem]
      · intro w₁ p w₂ he r hr a ha
        rcases w₁ with _ | ⟨q', w₁⟩
        · obtain ⟨rfl, -⟩ := List.cons.inj he
          have hr' : r < Multiset.card (q.2 • ({q.1} : Multiset I)) - 1 := by
            rw [card_nsmul_singleton]; omega
          rw [show a = crossLeft _ _ ⟨r, hr'⟩ from Fin.ext (by simpa [blockLabels] using ha),
            ← juxt_cross_tmul_idem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
            ← crossSum_mul_idem, ← mul_assoc]
          rw [show nilIdem Q q.1 q.2 * crossSum Q ⟨r, hr'⟩ = 0 by
            rw [nilIdem, mul_assoc, longCross_mul_crossSum Q hall, mul_zero], zero_mul,
            TensorProduct.zero_tmul, map_zero]
        · obtain ⟨rfl, he'⟩ := List.cons.inj he
          have hb : (blockLabels w₁).length + r < Multiset.card (divContent w) - 1 := by
            rw [hlen, show blockLabels w = blockLabels w₁ ++ blockLabels (p :: w₂) from
              he' ▸ blockLabels_append _ _, List.length_append]
            simp only [blockLabels, List.length_append, List.length_replicate]
            omega
          rw [show a = crossRight _ _ ⟨_, hb⟩ from Fin.ext (by
              rw [crossRight_val, ha]
              simp [blockLabels]; omega),
            ← juxt_idem_tmul_cross, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
            hkill w₁ p w₂ he' r hr ⟨_, hb⟩ rfl, TensorProduct.tmul_zero, map_zero]
    exact ⟨t.append s, key⟩

end Sequence

end FurtherNotions.Webster
