import Canon.Lemmas.FurtherNotions.FredholmK.OneBundle.Rows
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Sites that an operator does not join

An operator on infinitely many copies of a Hilbert space of finite dimension is compact from a
sparse set of copies to another one.

## Main results

* `FurtherNotions.Copies.exists_isCompactOperator`: this, for a continuous family over a compact space.
-/

noncomputable section

open scoped InnerProductSpace
open Filter Topology

namespace FurtherNotions.Copies

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- On a compact set the values at distant sites are small. -/
lemma eventually_norm_apply_le {K : Set (Copies ℕ V)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f ∈ K, ‖f i‖ ≤ ε := by
  obtain ⟨t, -, ht, hc⟩ := hK.finite_cover_balls (half_pos hε)
  have h (f : Copies ℕ V) : ∀ᶠ i in atTop, ‖f i‖ ≤ ε / 2 := by
    have h₁ := (hasSum_norm_sq f).summable.tendsto_atTop_zero
    filter_upwards [h₁.eventually_le_const (by positivity : 0 < (ε / 2) ^ 2)] with i hi
    exact le_of_sq_le_sq hi (half_pos hε).le
  filter_upwards [(ht.eventually_all).2 fun f _ => h f] with i hi f hf
  obtain ⟨g, hg, hfg⟩ := Set.mem_iUnion₂.1 (hc hf)
  have h₂ : ‖(f - g) i‖ ≤ ‖f - g‖ := lp.norm_apply_le_norm (by norm_num) (f - g) i
  have h₃ : f i = (f - g) i + g i := (sub_add_cancel (f i) (g i)).symm
  rw [h₃]
  linarith [norm_add_le ((f - g) i) (g i), hi g hg, mem_ball_iff_norm.1 hfg]

/-- The part of an operator that leads from one site to another. -/
def entry (A : Copies ℕ V →L[ℂ] Copies ℕ V) (m n : ℕ) : V →L[ℂ] V := eval m ∘L A ∘L single n

/-- The adjoint leads back. -/
lemma norm_entry_adjoint [CompleteSpace V] (A : Copies ℕ V →L[ℂ] Copies ℕ V) (m n : ℕ) :
    ‖entry A.adjoint n m‖ = ‖entry A m n‖ := by
  rw [← (ContinuousLinearMap.adjoint (𝕜 := ℂ)).norm_map (entry A m n)]
  congr 1
  refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  show ⟪A.adjoint (single m v) n, w⟫_ℂ = ⟪v, A (single n w) m⟫_ℂ
  rw [← inner_single, ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, inner_single,
    inner_conj_symm]

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [FiniteDimensional ℂ V]
  {A : Y → Copies ℕ V →L[ℂ] Copies ℕ V}

/-- A family of operators leads less and less to distant sites. -/
lemma eventually_norm_entry_le (hA : Continuous A) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y, ‖entry (A y) i n‖ ≤ ε := by
  have := FiniteDimensional.proper ℂ V
  have hK : IsCompact ((fun p : Y × V => A p.1 (single n p.2)) ''
      (Set.univ ×ˢ Metric.closedBall 0 1)) :=
    (isCompact_univ.prod (isCompact_closedBall 0 1)).image (by fun_prop)
  filter_upwards [eventually_norm_apply_le hK hε] with i hi y
  exact ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun v hv =>
    hi _ ⟨(y, v), ⟨trivial, by simp [hv]⟩, rfl⟩

/-- Two sequences of sites between which a family of operators leads less and less. -/
lemma exists_norm_entry_le (hA : Continuous A) : ∃ p q : ℕ → ℕ, Function.Injective p ∧
    Function.Injective q ∧ ∀ y k l, ‖entry (A y) (q k) (p l)‖ ≤ (1 / 2) ^ (k + l) := by
  have := FiniteDimensional.complete ℂ V
  have hA' : Continuous fun y => (A y).adjoint :=
    (ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp hA
  obtain ⟨g, -, hg⟩ := exists_seq_of_forall_finset_exists (α := ℕ × ℕ) (fun _ => True)
    (fun a b => a.1 < b.1 ∧ a.2 < b.2 ∧ ∀ y, ‖entry (A y) b.2 a.2‖ ≤ (1 / 2) ^ b.1 ∧
      ‖entry (A y) a.2 b.2‖ ≤ (1 / 2) ^ b.1) fun s _ => by
    obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ s, a.1 < m :=
      ⟨s.sup Prod.fst + 1, fun a ha => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) ha)⟩
    have hε : (0 : ℝ) < (1 / 2) ^ m := by positivity
    obtain ⟨i, hi⟩ := ((s.eventually_all).2 fun a _ => (eventually_gt_atTop a.2).and
      ((eventually_norm_entry_le hA a.2 hε).and (eventually_norm_entry_le hA' a.2 hε))).exists
    exact ⟨(m, i), trivial, fun a ha => ⟨hm a ha, (hi a ha).1, fun y => ⟨(hi a ha).2.1 y,
      (norm_entry_adjoint _ _ _).symm.trans_le ((hi a ha).2.2 y)⟩⟩⟩
  have h₁ : StrictMono fun n => (g n).1 := fun m n h => (hg m n h).1
  have h₂ : StrictMono fun n => (g n).2 := fun m n h => (hg m n h).2.1
  have h₃ (i n : ℕ) (h : i ≤ n) : (1 / 2 : ℝ) ^ (g n).1 ≤ (1 / 2) ^ i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (h.trans (h₁.le_apply))
  refine ⟨fun l => (g (2 * l)).2, fun k => (g (2 * k + 1)).2, fun a b h => ?_, fun a b h => ?_,
    fun y k l => ?_⟩
  · have := h₂.injective h
    omega
  · have := h₂.injective h
    omega
  · rcases lt_or_ge (2 * l) (2 * k + 1) with h | h
    · exact ((hg _ _ h).2.2 y).1.trans (h₃ _ _ (by omega))
    · exact ((hg _ _ (h.lt_of_ne (by omega))).2.2 y).2.trans (h₃ _ _ (by omega))

/-- An operator that leads less and less from distant sites to distant sites is compact. -/
lemma isCompactOperator_of_norm_entry_le {B : Copies ℕ V →L[ℂ] Copies ℕ V}
    (h : ∀ k l, ‖entry B k l‖ ≤ (1 / 2) ^ (k + l)) : IsCompactOperator B := by
  have := FiniteDimensional.proper ℂ V
  have := FiniteDimensional.complete ℂ V
  have hs (f : Copies ℕ V) : HasSum (fun i => single i (f i)) f :=
    lp.hasSum_single (E := fun _ : ℕ => V) (by norm_num) f
  have hn (l : ℕ) : ‖B ∘L single l ∘L eval l‖ ≤ 2 * (1 / 2) ^ l := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    have hg : HasSum (fun k => (1 / 2 : ℝ) ^ (k + l) * ‖f l‖) (2 * (1 / 2) ^ l * ‖f l‖) := by
      simpa only [pow_add, mul_assoc] using hasSum_geometric_two.mul_right ((1 / 2) ^ l * ‖f l‖)
    refine ((hs (B (single l (f l)))).norm_le_of_bounded hg fun k => ?_).trans
      (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) f l) (by positivity))
    refine (lp.norm_single (E := fun _ : ℕ => V) (by norm_num) k _).trans_le ?_
    exact ((entry B k l).le_opNorm (f l)).trans (mul_le_mul_of_nonneg_right (h k l) (norm_nonneg _))
  have hB : HasSum (fun l => B ∘L single l ∘L eval l) B := by
    have hsum := (Summable.of_norm_bounded (summable_geometric_two.mul_left 2) hn).hasSum
    have e : ∑' l, B ∘L single l ∘L eval l = B := ContinuousLinearMap.ext fun f => by
      have h₁ : HasSum (fun l => B (single l (f l))) (B f) := (hs f).mapL B
      have h₂ := hsum.mapL (ContinuousLinearMap.apply ℂ (Copies ℕ V) f)
      exact h₂.unique h₁
    rwa [e] at hsum
  refine isCompactOperator_of_tendsto hB (.of_forall fun s => ?_)
  refine Submodule.sum_mem (compactOperator (.id ℂ) (Copies ℕ V) (Copies ℕ V)) fun l _ => ?_
  have h₁ : IsCompactOperator (B ∘L single l) := isCompactOperator_of_locallyCompactSpace_rng _
  exact h₁.comp_clm (eval l)

omit [FiniteDimensional ℂ V] in
/-- A vector at one site is moved to another. -/
lemma push_single [CompleteSpace V] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {j : ι → κ}
    (hj : Function.Injective j) (i : ι) (v : V) : push hj (single i v) = single (j i) v :=
  ext_inner_right ℂ fun g => by
    rw [inner_push, ← inner_conj_symm, inner_single, inner_conj_symm,
      ← inner_conj_symm (single _ _), inner_single, inner_conj_symm, pull_apply]

/-- **A family of operators is compact from some infinite set of sites to another.** -/
lemma exists_isCompactOperator (hA : Continuous A) :
    have := FiniteDimensional.complete ℂ V
    ∃ (p q : ℕ → ℕ) (hp : Function.Injective p) (hq : Function.Injective q),
      ∀ y, IsCompactOperator (pull q hq ∘L A y ∘L push hp) := by
  have := FiniteDimensional.complete ℂ V
  obtain ⟨p, q, hp, hq, h⟩ := exists_norm_entry_le hA
  refine ⟨p, q, hp, hq, fun y => isCompactOperator_of_norm_entry_le fun k l => ?_⟩
  have e : entry (pull q hq ∘L A y ∘L push hp) k l = entry (A y) (q k) (p l) := by
    refine ContinuousLinearMap.ext fun v => ?_
    show A y (push hp (single l v)) (q k) = A y (single (p l) v) (q k)
    rw [push_single]
  rw [e]
  exact h y k l

end FurtherNotions.Copies
