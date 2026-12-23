/-
Markings with powers of their cotangent classes on the vertices of a localisation graph.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.Localization.Vertex
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.ForgetPoint
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.GraphSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Descendant insertions at a vertex

The dilaton equation holds at every vertex of a localisation graph, the unstable ones included, and
a flag with the parameter `y` is the generating series of the descendants of the class of the fixed
point.

## Main results

* `FurtherTheory.TorusKnotBrane.markedVertexContribution_one_cons`: the dilaton equation.
* `FurtherTheory.TorusKnotBrane.hasSum_markedVertexContribution`: the insertion `1 / (y - ψ)`.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane

namespace FurtherTheory.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {h m : ℕ} {w : Fin 3 → K} {z : Fin m → K}
  {c : Multiset ℕ}

/-- The sum of a vertex with markings, cut off at `N`. -/
def stableSum (h : ℕ) (w : Fin 3 → K) {m : ℕ} (z : Fin m → K) (c : Multiset ℕ) (N : ℕ) : K :=
  ∑ k ∈ Fintype.piFinset fun _ : Fin m => range N, (∏ j, (z j)⁻¹ ^ (k j + 1)) *
    hodgeIntegral h (univ.val.map k + c) (∏ i, dualHodgePolynomial h (w i))

/-- The cut-off does not matter above the dimension. -/
theorem stableSum_eq_of_le {N M : ℕ} (hN : 3 * h + m + c.card < N + 3) (hNM : N ≤ M) :
    stableSum h w z c M = stableSum h w z c N := by
  refine (sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
  · exact Fintype.mem_piFinset.2 fun j => range_mono hNM (Fintype.mem_piFinset.1 hk j)
  obtain ⟨j, hj⟩ : ∃ j, N ≤ k j := by
    by_contra hc
    push Not at hc
    exact hk' (Fintype.mem_piFinset.2 fun j => mem_range.2 (hc j))
  refine mul_eq_zero_of_right _ (hodgeIntegral_prod_dualHodgePolynomial_eq_zero h _ w ?_)
  have : k j ≤ ∑ i, k i := single_le_sum (fun i _ => Nat.zero_le _) (mem_univ j)
  simp only [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
    Multiset.sum_add]
  rw [← Finset.sum_eq_multiset_sum]
  omega

/-- The sum over functions into `Fin N` is the cut-off sum. -/
theorem sum_fin_eq_stableSum (N : ℕ) :
    (∑ k : Fin m → Fin N, (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) *
      hodgeIntegral h ((univ.val.map fun j => (k j : ℕ)) + c)
        (∏ i, dualHodgePolynomial h (w i))) = stableSum h w z c N := by
  refine sum_bij (fun k _ j => (k j : ℕ)) (fun k _ => Fintype.mem_piFinset.2 fun j => by simp)
    (fun a _ b _ e => funext fun j => Fin.ext (congrFun e j)) (fun k hk => ?_) fun _ _ => rfl
  exact ⟨fun j => ⟨k j, mem_range.1 (Fintype.mem_piFinset.1 hk j)⟩, mem_univ _, rfl⟩

/-- Off the vertices with at most two flags and markings in genus zero the contribution is the
cut-off sum. -/
theorem markedVertexContribution_eq_stableSum (h1 : ¬(h = 0 ∧ m = 1 ∧ c.card ≤ 1))
    (h2 : ¬(h = 0 ∧ m = 2 ∧ c = 0)) {N : ℕ} (hN : 3 * h + m + c.card < N) :
    markedVertexContribution h w z c = (∏ i, w i) ^ ((m : ℤ) - 1) * stableSum h w z c N := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [vertex_eq_sum h w z fun hh => ⟨fun hm => h1 ⟨hh, hm, by simp⟩, fun hm => h2 ⟨hh, hm, rfl⟩⟩,
      stableSum_eq_of_le (N := 3 * h + m + 1) (by simp; omega) (by simpa using hN),
      ← sum_fin_eq_stableSum]
    simp
  · rw [markedVertexContribution, if_neg hc, if_neg (by omega),
      stableSum_eq_of_le (N := 3 * h + m + c.card) (by omega) hN.le, sum_fin_eq_stableSum]

/-- **The dilaton equation at a vertex**: an insertion of `ψ` with the class `1` counts the flags
and markings, up to `2h - 2`. -/
theorem markedVertexContribution_one_cons (he : ¬(h = 1 ∧ m = 0 ∧ c = 0)) :
    markedVertexContribution h w z (1 ::ₘ c) =
      (2 * h - 2 + (m + c.card : K)) * markedVertexContribution h w z c := by
  have hd : ∀ k : Fin m → ℕ, ¬(h = 1 ∧ univ.val.map k + c = 0) := fun k hk => by
    have := congrArg Multiset.card hk.2
    simp at this
    exact he ⟨hk.1, this.1, this.2⟩
  have hL : ¬(h = 0 ∧ m = 1 ∧ c = 0) → ∀ N, 3 * h + m + c.card + 1 < N →
      markedVertexContribution h w z (1 ::ₘ c) = (2 * h - 2 + (m + c.card : K)) *
        ((∏ i, w i) ^ ((m : ℤ) - 1) * stableSum h w z c N) := fun h0 N hN => by
    rw [markedVertexContribution_eq_stableSum (N := N) (by
      rw [Multiset.card_cons]
      rintro ⟨h1, h2, h3⟩
      exact h0 ⟨h1, h2, Multiset.card_eq_zero.1 (by omega)⟩) (by simp)
      (by rw [Multiset.card_cons]; omega), mul_left_comm]
    refine congrArg (_ * ·) ?_
    rw [stableSum, stableSum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Multiset.add_cons, hodgeIntegral_one_cons _ _ (hd k)]
    simp only [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
      Nat.cast_add]
    ring
  by_cases h0 : h = 0 ∧ m = 1 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h0
    rw [vertex_zero_one]
    simp [markedVertexContribution]
    ring
  rw [hL h0 _ (Nat.lt_succ_self _)]
  by_cases h1 : (h = 0 ∧ m = 1 ∧ c.card ≤ 1) ∨ (h = 0 ∧ m = 2 ∧ c = 0)
  · have : (2 * h - 2 + (m + c.card : K)) = 0 := by
      rcases h1 with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl⟩
      · have : c.card = 1 := by
          have : c.card ≠ 0 := fun hc => h0 ⟨rfl, rfl, Multiset.card_eq_zero.1 hc⟩
          omega
        rw [this]
        norm_num
      · norm_num
    rw [this, zero_mul, zero_mul]
  · push Not at h1
    rw [← markedVertexContribution_eq_stableSum (fun h => (h1.1 h.1 h.2.1).not_ge h.2.2)
      (fun h => h1.2 h.1 h.2.1 h.2.2) (by omega)]

/-- A descendant insertion above the dimension is zero at a stable vertex. -/
theorem markedVertexContribution_cons_eq_zero (h0 : ¬(h = 0 ∧ m = 1 ∧ c = 0)) {k : ℕ}
    (hk : 3 * h + m + c.card ≤ k) : markedVertexContribution h w z (k ::ₘ c) = 0 := by
  rw [markedVertexContribution_eq_stableSum (N := 3 * h + m + c.card + 2) (by
      rw [Multiset.card_cons]
      rintro ⟨h1, h2, h3⟩
      exact h0 ⟨h1, h2, Multiset.card_eq_zero.1 (by omega)⟩) (by simp)
      (by rw [Multiset.card_cons]; omega), stableSum, sum_eq_zero, mul_zero]
  refine fun j _ => mul_eq_zero_of_right _ (hodgeIntegral_prod_dualHodgePolynomial_eq_zero h _ w ?_)
  simp only [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
    Multiset.sum_add, Multiset.card_cons, Multiset.sum_cons]
  omega

/-- The cut-off sum with one more flag is a sum over the power of its cotangent class. -/
theorem stableSum_cons (y : K) (N : ℕ) :
    stableSum h w (Fin.cons y z : Fin (m + 1) → K) c N =
      ∑ k ∈ range N, y⁻¹ ^ (k + 1) * stableSum h w z (k ::ₘ c) N := by
  simp only [stableSum, mul_sum]
  rw [← sum_product', ← Finset.sum_equiv (Fin.consEquiv fun _ => ℕ) (s := range N ×ˢ
    Fintype.piFinset fun _ : Fin m => range N) (fun k => by
      simp [Fin.consEquiv, Fin.forall_fin_succ]) fun k _ => ?_]
  have hk : univ.val.map (Fin.consEquiv (fun _ => ℕ) k) = k.1 ::ₘ univ.val.map k.2 := by
    simp [Fin.consEquiv, Fin.univ_succ]
  have hp : ∏ j, ((Fin.cons y z : Fin (m + 1) → K) j)⁻¹ ^ (Fin.consEquiv (fun _ => ℕ) k j + 1) =
      y⁻¹ ^ (k.1 + 1) * ∏ j, (z j)⁻¹ ^ (k.2 j + 1) := Fin.prod_univ_succ _
  rw [hk, hp, Multiset.cons_add, Multiset.add_cons, mul_assoc]

/-- **The insertion `1 / (y - ψ)` at a vertex** is the generating series of the descendants. -/
theorem hasSum_markedVertexContribution {w : Fin 3 → ℚ} {z : Fin m → ℚ} (hw : ∏ i, w i ≠ 0)
    {y : ℚ} (hy : y ≠ 0)
    (h0 : ¬(h = 0 ∧ m = 0 ∧ c.card ≤ 1))
    (h1 : h = 0 → m = 1 → c = 0 → ∀ j, z j ≠ 0 ∧ |z j| < |y|) :
    HasSum (fun k => (y⁻¹) ^ (k + 1) * ((∏ i, w i) * markedVertexContribution h w z (k ::ₘ c)))
      (markedVertexContribution h w (Fin.cons y z) c) := by
  by_cases hs : h = 0 ∧ m = 1 ∧ c = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hs
    obtain ⟨hz0, hz⟩ := h1 rfl rfl rfl 0
    have hyz : y + z 0 ≠ 0 := fun h => by
      rw [eq_neg_of_add_eq_zero_left h, abs_neg] at hz
      exact lt_irrefl _ hz
    have hg := (hasSum_geometric_of_norm_lt_one (K := ℚ) (ξ := -z 0 / y) (by
      rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hy), ← Rat.norm_cast_real,
        ← Rat.norm_cast_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact_mod_cast hz)).mul_left ((∏ i, w i) / y)
    have hf : (fun k => y⁻¹ ^ (k + 1) * ((∏ i, w i) * markedVertexContribution 0 w z (k ::ₘ 0))) =
        fun k => (∏ i, w i) / y * (-z 0 / y) ^ k := funext fun k => by
      simp [markedVertexContribution, div_pow]
      field_simp
      ring
    have hv : markedVertexContribution 0 w (Fin.cons y z : Fin 2 → ℚ) 0 =
        (∏ i, w i) / y * (1 - -z 0 / y)⁻¹ := by
      have hq : 1 - -z 0 / y = (y + z 0) / y := by
        field_simp
        ring
      rw [hq, vertex_zero_two w (Fin.forall_fin_two.2 ⟨hy, hz0⟩), inv_div, div_mul_div_cancel₀ hy,
        Fin.prod_univ_three]
      rfl
    rw [hf, hv]
    exact hg
  · have hN : ∀ k, markedVertexContribution h w z (k ::ₘ c) =
      (∏ i, w i) ^ ((m : ℤ) - 1) * stableSum h w z (k ::ₘ c) (3 * h + m + c.card + 2) := fun k =>
      markedVertexContribution_eq_stableSum (by
        rw [Multiset.card_cons]
        rintro ⟨h1, h2, h3⟩
        exact hs ⟨h1, h2, Multiset.card_eq_zero.1 (by omega)⟩) (by simp)
        (by rw [Multiset.card_cons]; omega)
    have hr : markedVertexContribution h w (Fin.cons y z) c =
        ∑ k ∈ range (3 * h + m + c.card + 2),
          y⁻¹ ^ (k + 1) * ((∏ i, w i) * markedVertexContribution h w z (k ::ₘ c)) := by
      rw [markedVertexContribution_eq_stableSum (N := 3 * h + m + c.card + 2) (by omega)
        (fun h' => hs ⟨h'.1, by omega, h'.2.2⟩) (by omega), stableSum_cons, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hN, ← mul_assoc (∏ i, w i), ← zpow_one_add₀ hw]
      push_cast
      ring_nf
    rw [hr]
    refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
    rw [markedVertexContribution_cons_eq_zero hs (by rw [mem_range] at hk; omega), mul_zero,
      mul_zero]

/-- A vertex without flags. -/
theorem markedVertexContribution_no_flag (h : ℕ) (w : Fin 3 → K) (z : Fin 0 → K) (c : Multiset ℕ) :
    markedVertexContribution h w z c =
      (∏ i, w i)⁻¹ * hodgeIntegral h c (∏ i, dualHodgePolynomial h (w i)) := by
  rw [markedVertexContribution_eq_stableSum (by simp) (by simp) (Nat.lt_succ_self _), stableSum]
  simp

/-! ### Numberings of the flags -/

/-- With markings the vertex contribution does not see the numbering of the flags. -/
theorem markedVertexContribution_comp_equiv (h : ℕ) (w : Fin 3 → K) {m m' : ℕ} (f : Fin m ≃ Fin m')
    (z : Fin m' → K) (c : Multiset ℕ) :
    markedVertexContribution h w (fun j => z (f j)) c = markedVertexContribution h w z c := by
  obtain rfl : m = m' := by simpa using Fintype.card_congr f
  rcases eq_or_ne c 0 with rfl | hc
  · exact vertex_comp_equiv h w f z
  simp only [markedVertexContribution, if_neg hc, f.prod_comp fun j => (-z j) ^ c.sum]
  split_ifs
  · rfl
  refine congrArg (_ * ·) (Fintype.sum_equiv (f.arrowCongr (Equiv.refl _)) _ _ fun k => ?_)
  refine congrArg₂ (· * ·) (Fintype.prod_equiv f _ _ fun j => by simp) ?_
  refine congrArg (fun s => hodgeIntegral h (s + c) _) ?_
  conv_rhs => rw [← Finset.map_univ_equiv f, Finset.map_val, Multiset.map_map]
  simp [Function.comp_def]

/-- A vertex with markings in any numbering of its flags. -/
theorem flagVertex_eq (w : Fin 2 → Fin 3 → K) (α : Fin 2) (h : ℕ) {ι : Type} [Fintype ι] {m : ℕ}
    (f : Fin m ≃ ι) (z : ι → K) (c : Multiset ℕ) :
    flagVertex w α h z c = markedVertexContribution h (w α) (fun j => z (f j)) c := by
  rw [flagVertex, ← markedVertexContribution_comp_equiv h _ (f.trans (Fintype.equivFin ι))]
  simp

/-- Flags of the same parameters in two types of numbers. -/
theorem flagVertex_congr (w : Fin 2 → Fin 3 → K) (α : Fin 2) (h : ℕ) {ι κ : Type} [Fintype ι]
    [Fintype κ] (f : ι ≃ κ) {x : κ → K} {y : ι → K} (hf : ∀ i, x (f i) = y i) (c : Multiset ℕ) :
    flagVertex w α h x c = flagVertex w α h y c := by
  rw [flagVertex_eq w α h ((Fintype.equivFin ι).symm.trans f)]
  simp [hf, flagVertex]

/-- One flag more. -/
theorem flagVertex_option (w : Fin 2 → Fin 3 → K) (α : Fin 2) (h : ℕ) {ι κ : Type} [Fintype ι]
    [Fintype κ] (f : Option ι ≃ κ) {x : κ → K} {y : K} {z : ι → K} (h0 : x (f none) = y)
    (hf : ∀ i, x (f (some i)) = z i) (c : Multiset ℕ) :
    flagVertex w α h x c = markedVertexContribution h (w α)
      (Fin.cons y fun j => z ((Fintype.equivFin ι).symm j)) c := by
  rw [flagVertex_eq w α h ((finSuccEquiv _).trans
    ((Equiv.optionCongr (Fintype.equivFin ι).symm).trans f))]
  refine congrArg (fun z => markedVertexContribution _ _ z c) (funext fun j => ?_)
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [Equiv.trans_apply, finSuccEquiv_zero, finSuccEquiv_succ]
  exacts [h0, hf _]

end FurtherTheory.TorusKnotBrane
