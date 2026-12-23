/-
The weight traces and the singular weights of the tensor powers of the monomial model.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.Formula
import Canon.Lemmas.Homfly.SymmetricColoured.ModelBraiding
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.TypeACabling.PairMatrix

/-!
# The tensor powers of the monomial model

On the `k`-th tensor power of `Homfly.SymColour.symRep m n s` the states of monomials are weight
vectors, of the weight of their content.  So the trace of the operator of a braid word on the
weight space of a content is `s ^ (-n² writhe)` times the weight trace of the monomials.  A
singular vector has content supported on the first `k` colours: if its last factor `b` is of
greatest path weight among those that occur, the rest is singular, so by induction has no box from
the colour `k - 1` on, and then neither can `b` have one from the colour `k` on.

## Main results

* `Homfly.SymColour.trace_weightProj_mul_wordOp_symRep`.
* `Homfly.SymColour.exists_content_of_singularVectors_ne_bot`.
-/

noncomputable section

open Finsupp (single)
open QuantumGroup QuantumInvariant QuantumGroup.CartanDatum
open scoped Matrix

namespace Homfly.SymColour

variable {K : Type*} [Field K] {m n k : ℕ} (s : Kˣ)

/-- The number of boxes of each colour of a tuple of monomials. -/
def monoContent (f : Fin k → Mono m n) : ℕ →₀ ℕ :=
  ∑ j, (f j).1

/-- A content has no colour beyond `m`. -/
theorem monoContent_apply_eq_zero (f : Fin k → Mono m n) {c : ℕ} (hc : m < c) :
    monoContent f c = 0 := by
  rw [monoContent, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun j _ => (f j).apply_eq_zero hc

/-- A content has `k n` boxes. -/
theorem sum_monoContent (f : Fin k → Mono m n) :
    ∑ i : Fin (m + 1), (monoContent f (i : ℕ) : ℤ) = (k * n : ℕ) := by
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range fun i => monoContent f i]
  simp only [monoContent, Finsupp.finsetSum_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ =>
    (Finset.mem_finsuppAntidiag.1 (f j).2).1]
  simp

/-- The content with a last factor. -/
theorem monoContent_snoc (u : Fin k → Mono m n) (b : Mono m n) :
    monoContent (Fin.snoc u b : Fin (k + 1) → Mono m n) = monoContent u + b.1 := by
  simp [monoContent, Fin.sum_univ_castSucc]

/-- The diagonal entries of `K_i ^ t` on the tensor power. -/
theorem powOp_monoK_apply (v : Kˣ) (i : ℕ) (t : ℤ) (f g : Fin k → Mono m n) :
    IsLinkValue.powOp (monoK v i t) f g =
      if f = g then
        ((v ^ (t * ((monoContent f i : ℤ) - monoContent f (i + 1))) : Kˣ) : K) else 0 := by
  classical
  simp only [IsLinkValue.powOp, Matrix.of_apply, monoK, Matrix.shiftMatrix, add_zero]
  split_ifs with h
  · subst h
    rw [monoContent, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ (Units.ne_zero v), ← ih]
      simp [Mono.vec, occ]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun hh => hj (Mono.vec_injective hh))

/-- The operator of `K_i` on the tensor power. -/
theorem tensorPowRep_symRep_K_mulVec (i : Fin m) (x : (Fin k → Mono m n) → K)
    (f : Fin k → Mono m n) :
    (tensorPowRep (typeA m) s (symRep m n s) k
        (Uq.K K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) (single i 1)) *ᵥ x) f =
      (((s ^ (typeA m).index) ^ monoWeight m (occ (monoContent f)) i : Kˣ) : K) * x f := by
  rw [tensorPowRep_K, symRep_K]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single f (fun g _ hg => by
    rw [powOp_monoK_apply, if_neg (Ne.symm hg), zero_mul]) (by simp), powOp_monoK_apply,
    if_pos rfl, one_mul, monoWeight_apply]
  rfl

/-- A state is a weight vector of the weight of its content. -/
theorem isWeightVector_single_state (f : Fin k → Mono m n) :
    IsWeightVector (typeA m) s (tensorPowRep (typeA m) s (symRep m n s) k)
      (monoWeight m (occ (monoContent f))) (Pi.single f 1) := by
  intro i
  funext g
  rw [tensorPowRep_symRep_K_mulVec, Pi.smul_apply, smul_eq_mul]
  have hd : ((typeA m).d i : ℤ) = 1 := rfl
  rcases eq_or_ne g f with rfl | hg
  · rw [hd, one_mul]
  · simp [hg]

variable {s}

/-- The states of a weight vector have its weight. -/
theorem monoWeight_eq_of_isWeightVector (hs : ¬ IsOfFinOrder s) {μ : Fin m → ℤ}
    {x : (Fin k → Mono m n) → K}
    (hx : IsWeightVector (typeA m) s (tensorPowRep (typeA m) s (symRep m n s) k) μ x)
    {f : Fin k → Mono m n} (hf : x f ≠ 0) : monoWeight m (occ (monoContent f)) = μ := by
  funext i
  have h := congrFun (hx i) f
  rw [tensorPowRep_symRep_K_mulVec, Pi.smul_apply, smul_eq_mul] at h
  have hd : ((typeA m).d i : ℤ) = 1 := rfl
  rw [hd, one_mul] at h
  exact injective_zpow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_index s hs)
    (Units.ext (mul_right_cancel₀ hf h))

/-- Two vectors of colours of the same total and weight agree. -/
theorem monoContent_eq_of_weight {c : Fin (m + 1) → ℤ} (hc : ∑ i, c i = (k * n : ℕ))
    {f : Fin k → Mono m n} :
    monoWeight m (occ (monoContent f)) = typeAWeight m c ↔
      ∀ i : Fin (m + 1), (monoContent f (i : ℕ) : ℤ) = c i :=
  ⟨fun h i => congrFun (typeAWeight_injective ((sum_monoContent f).trans hc.symm) h) i,
    fun h => congrArg (typeAWeight m) (funext h)⟩

/-- The monomial module is the sum of its weight spaces. -/
theorem iSup_weightVectors_symRep (hs : ¬ IsOfFinOrder s) :
    ⨆ μ, weightVectors (typeA m) s (symRep m n s) μ = ⊤ :=
  (isHighestWeightSum_symRep s (not_isOfFinOrder_index s hs)).iSup_weightVectors_eq_top
    (pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs)

/-- **The trace of a braid word on a weight space of the monomial model.** -/
theorem trace_weightProj_mul_wordOp_symRep (hs : ¬ IsOfFinOrder s) {w₀ : List (Fin m)}
    (hw₀ : (typeA m).IsLongestWord w₀) (u : List (Fin (k - 1) × Bool))
    {c : Fin (m + 1) → ℤ} (hc : ∑ i, c i = (k * n : ℕ)) :
    Matrix.trace (weightProj (typeA m) s (tensorPowRep (typeA m) s (symRep m n s) k)
        (typeAWeight m c) * IsLinkValue.wordOp (symBraiding n s w₀) u) =
      ((s ^ (-((n : ℤ) ^ 2) * wordWrithe u) : Kˣ) : K) *
        weightTraceInt (s ^ (typeA m).index) n u c := by
  classical
  set ρ := tensorPowRep (typeA m) s (symRep m n s) k
  set Z := IsLinkValue.wordOp (symBraiding n s w₀) u with hZ
  have hq := pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs
  have hW : ⨆ μ, weightVectors (typeA m) s ρ μ = ⊤ :=
    iSup_weightVectors_tensorPowRep (iSup_weightVectors_symRep hs) k
  have hdiag : ∀ f, (Z * weightProj (typeA m) s ρ (typeAWeight m c)) f f =
      if ∀ i : Fin (m + 1), (monoContent f (i : ℕ) : ℤ) = c i then Z f f else 0 := by
    intro f
    have hf : Pi.single f 1 ∈ weightVectors (typeA m) s ρ (monoWeight m (occ (monoContent f))) :=
      isWeightVector_single_state s f
    have h1 : (Z * weightProj (typeA m) s ρ (typeAWeight m c)) f f =
        (Z *ᵥ (weightProj (typeA m) s ρ (typeAWeight m c) *ᵥ Pi.single f 1)) f := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    rw [h1]
    by_cases h : monoWeight m (occ (monoContent f)) = typeAWeight m c
    · rw [if_pos ((monoContent_eq_of_weight hc).1 h), ← h, weightProj_mulVec_of_mem hq hW hf,
        Matrix.mulVec_single_one]
      rfl
    · rw [if_neg fun hh => h ((monoContent_eq_of_weight hc).2 hh),
        weightProj_mulVec_of_mem_of_ne hq hW hf h, Matrix.mulVec_zero]
      rfl
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag, hdiag]
  rw [← Finset.sum_filter, weightTraceInt]
  split_ifs with hpos
  · rw [weightTrace, Finset.mul_sum]
    refine Finset.sum_nbij stateVal (fun f hf => ?_) stateVal_injective.injOn (fun e he => ?_)
      fun f _ => by rw [hZ, wordOp_symRep_apply s hs hw₀]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [contentStates, Finset.mem_filter, Finset.mem_piAntidiag]
      refine ⟨⟨?_, fun j _ => Finset.mem_univ j⟩, fun j => (f j).sum_eq⟩
      ext i
      rw [show Finset.univ.sum (stateVal f) = monoContent f from rfl, content,
        Finsupp.onFinset_apply]
      by_cases hi : i < m + 1
      · rw [dif_pos hi, ← hf ⟨i, hi⟩, Int.toNat_natCast]
      · rw [dif_neg hi, monoContent_apply_eq_zero f (by omega)]
    · simp only [contentStates, Finset.mem_coe, Finset.mem_filter, Finset.mem_piAntidiag] at he
      obtain ⟨⟨hsum, -⟩, hn⟩ := he
      have hmem : ∀ j, e j ∈ (Finset.range (m + 1)).finsuppAntidiag n := fun j => by
        refine mem_mono.2 ⟨hn j, fun i hi => ?_⟩
        have h1 : e j i ≤ (Finset.univ.sum e) i := by
          rw [Finsupp.finsetSum_apply]
          exact Finset.single_le_sum (f := fun j => e j i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
        rw [hsum, content, Finsupp.onFinset_apply, dif_neg (by omega)] at h1
        omega
      refine ⟨fun j => ⟨e j, hmem j⟩, ?_, rfl⟩
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      intro i
      rw [monoContent, hsum, content, Finsupp.onFinset_apply, dif_pos i.isLt]
      exact Int.toNat_of_nonneg (hpos i)
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun f hf => absurd (fun i => ?_) hpos
    rw [← (Finset.mem_filter.1 hf).2 i]
    exact Int.natCast_nonneg _

variable (s) in
/-- An entry of `E_i`. -/
theorem symRep_E_apply (i : Fin m) (r c : Mono m n) :
    symRep m n s (Uq.E K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) i) r c =
      if r.1 = raiseMono i c.1 then qInt (s ^ (typeA m).index) (c.1 ((i : ℕ) + 1)) else 0 := by
  classical
  rw [symRep_E, monoE, Matrix.shiftMatrix, Matrix.of_apply]
  by_cases h : c.1 ((i : ℕ) + 1) = 0
  · simp only [Mono.vec, occ, h, Nat.cast_zero, qInt_zero]
    split_ifs <;> rfl
  · rw [Mono.vec, Mono.vec, ← occ_raiseMono h]
    exact if_congr occ_injective.eq_iff rfl rfl

/-- **Vectors killed by the `E_i`, `i ≥ j`, have no box from the colour `j + k` on.** -/
theorem content_eq_zero_of_slotE (hs : ¬ IsOfFinOrder s) :
    ∀ {k : ℕ} (x : (Fin k → Mono m n) → K) (μ : ℕ →₀ ℕ), x ≠ 0 →
      (∀ f, x f ≠ 0 → monoContent f = μ) → ∀ j : ℕ,
      (∀ i : Fin m, j ≤ (i : ℕ) → slotE (typeA m) s (symRep m n s) i k *ᵥ x = 0) →
      ∀ c, j + k ≤ c → μ c = 0
  | 0, x, μ, hx, hμ, j, _, c, _ => by
    obtain ⟨f, hf⟩ := Function.ne_iff.1 hx
    rw [← hμ f hf, monoContent, Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  | k + 1, x, μ, hx, hμ, j, hker, c, hc => by
    classical
    let y : Mono m n → (Fin k → Mono m n) → K := fun b u => x (Fin.snoc u b)
    have hne : (Finset.univ.filter fun b => y b ≠ 0).Nonempty := by
      obtain ⟨f, hf⟩ := Function.ne_iff.1 hx
      refine ⟨f (Fin.last k), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hf ?_⟩⟩
      have := congrFun h (Fin.init f)
      simpa [y, Fin.snoc_init_self] using this
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image _ (fun b : Mono m n => pathWeight b.1) hne
    have hb0 : y b ≠ 0 := (Finset.mem_filter.1 hb).2
    -- the components of `E_i x`
    have hcomp : ∀ (i : Fin m) (b' : Mono m n) (u : Fin k → Mono m n),
        (slotE (typeA m) s (symRep m n s) i (k + 1) *ᵥ x) (Fin.snoc u b') =
          (slotE (typeA m) s (symRep m n s) i k *ᵥ y b') u +
            ∑ z : Mono m n,
              symRep m n s (Uq.E K (s ^ (typeA m).index) (RootDatum.rootLattice (typeA m)) i) b' z *
                ((((s ^ (typeA m).index) ^ monoWeight m (occ (monoContent u)) i : Kˣ) : K) *
                  y z u) := by
      intro i b' u
      simp only [Matrix.mulVec, dotProduct]
      rw [← (Fin.snocEquiv fun _ => Mono m n).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, slotE_snoc, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single b' (fun z _ hz => Finset.sum_eq_zero fun w _ => by
          rw [if_neg (Ne.symm hz), zero_mul]) (by simp)]
        simp [y]
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single u (fun w _ hw => by
          rw [symRep_K, powOp_monoK_apply, if_neg (Ne.symm hw), zero_mul, zero_mul]) (by simp),
          symRep_K, powOp_monoK_apply, if_pos rfl, one_mul, monoWeight_apply]
        simp only [occ, y]
        ring
    -- the last factor of greatest path weight leaves a vector killed by the same `E_i`
    have hkerb : ∀ i : Fin m, j ≤ (i : ℕ) →
        slotE (typeA m) s (symRep m n s) i k *ᵥ y b = 0 := by
      intro i hi
      funext u
      have h := congrFun (hker i hi) (Fin.snoc u b)
      rw [hcomp, Finset.sum_eq_zero fun z _ => ?_, add_zero] at h
      · exact h
      · rw [symRep_E_apply]
        split_ifs with hz
        · by_cases hzi : z.1 ((i : ℕ) + 1) = 0
          · simp [hzi]
          · have : y z = 0 := by
              by_contra h0
              have h1 := hmax z (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)
              have h2 := pathWeight_raiseMono_lt hzi
              rw [← hz] at h2
              omega
            simp [this]
        · rw [zero_mul]
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hb0
    have hrest : ∀ f, y b f ≠ 0 → monoContent f = monoContent u := fun f hf => by
      have h1 := hμ _ hf
      rw [← hμ _ hu, monoContent_snoc, monoContent_snoc] at h1
      exact add_right_cancel h1
    have hind := content_eq_zero_of_slotE hs (y b) (monoContent u) hb0 hrest j hkerb
    rw [← hμ _ hu, monoContent_snoc, Finsupp.add_apply, hind c (by omega), zero_add]
    by_contra hbc
    obtain ⟨i', rfl⟩ : ∃ i', c = i' + 1 := ⟨c - 1, by omega⟩
    have hi' : i' < m := by
      by_contra h
      exact hbc (b.apply_eq_zero (by omega))
    let b' : Mono m n := ⟨_, raiseMono_mem b hbc⟩
    have h := congrFun (hker ⟨i', hi'⟩ (by simp only; omega)) (Fin.snoc u b')
    rw [hcomp, Finset.sum_eq_single b (fun z _ hz => ?_) (by simp), symRep_E_apply, if_pos rfl,
      Pi.zero_apply] at h
    · have hne2 : (slotE (typeA m) s (symRep m n s) ⟨i', hi'⟩ k *ᵥ y b') u ≠ 0 := fun h0 => by
        rw [h0, zero_add] at h
        exact mul_ne_zero (qInt_ne_zero (not_isOfFinOrder_index s hs) (by simpa using hbc))
          (mul_ne_zero (Units.ne_zero _) hu) h
      simp only [Matrix.mulVec, dotProduct] at hne2
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
      have h1 := hμ _ (right_ne_zero_of_mul hw)
      rw [← hμ _ hu, monoContent_snoc, monoContent_snoc] at h1
      have h2 := DFunLike.congr_fun h1 i'
      simp only [Finsupp.add_apply, b', raiseMono_apply_self] at h2
      have h3 := hind i' (by omega)
      omega
    · rw [symRep_E_apply]
      split_ifs with hzb
      · by_cases hzi : z.1 (i' + 1) = 0
        · simp [hzi]
        · refine absurd ?_ hz
          apply Subtype.ext
          rw [← lowerMono_raiseMono hzi, ← lowerMono_raiseMono hbc]
          exact congrArg _ hzb.symm
      · rw [zero_mul]

/-- **The weights of singular vectors have at most `k` rows.** -/
theorem exists_content_of_singularVectors_ne_bot (hs : ¬ IsOfFinOrder s) (μ : Fin m → ℤ)
    (hμ : singularVectors (typeA m) s (tensorPowRep (typeA m) s (symRep m n s) k) μ ≠ ⊥) :
    ∃ c : Fin (m + 1) → ℕ, Antitone c ∧ (∀ i : Fin (m + 1), k ≤ (i : ℕ) → c i = 0) ∧
      ∑ i, c i = k * n ∧ typeAWeight m (fun i => (c i : ℤ)) = μ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
  obtain ⟨hwt, hsing⟩ := mem_singularVectors.1 hx
  obtain ⟨f, hf⟩ := Function.ne_iff.1 hx0
  have hμf := monoWeight_eq_of_isWeightVector hs hwt hf
  have hsame : ∀ g, x g ≠ 0 → monoContent g = monoContent f := fun g hg => by
    have h := (monoContent_eq_of_weight (sum_monoContent f) (f := g)).1
      ((monoWeight_eq_of_isWeightVector hs hwt hg).trans hμf.symm)
    ext i
    by_cases hi : i < m + 1
    · exact_mod_cast h ⟨i, hi⟩
    · rw [monoContent_apply_eq_zero g (by omega), monoContent_apply_eq_zero f (by omega)]
  have hzero := content_eq_zero_of_slotE hs x (monoContent f) hx0 hsame 0 fun i _ => by
    rw [← tensorPowRep_E]
    exact hsing i
  have hdom : ∀ i, 0 ≤ μ i := nonneg_of_isWeightVector_of_isSingular
    (pow_index_pow_ne_one _ s (isFiniteType_typeA m) hs)
    (iSup_weightVectors_tensorPowRep (iSup_weightVectors_symRep hs) k) hx0 hwt hsing
  refine ⟨fun i => monoContent f i, Fin.antitone_iff_succ_le.2 fun i => ?_,
    fun i hi => hzero i (by omega), by exact_mod_cast sum_monoContent f, hμf⟩
  have h := hdom i
  rw [← hμf, monoWeight_apply] at h
  simp only [occ] at h
  simp only [Fin.val_castSucc, Fin.val_succ]
  omega

end Homfly.SymColour
