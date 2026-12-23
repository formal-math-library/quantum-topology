/-
The finest vector space topology on the finite sequences of real numbers.
-/
import Canon.Topology.InfiniteGrassmannian
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The topology of the space `ℝ^∞` of finite sequences

The finest topology that makes `ℝ^∞` a topological vector space contains all boxes.  Hence a set of
tuples of finite sequences is open when it is open among the tuples of vectors of every `ℝ^q`.

## Main results

* `FurtherTheorems.TangentialFibration.eventually_abs_sub_lt`: the boxes are neighbourhoods.
* `FurtherTheorems.TangentialFibration.mem_nhds_of_isOpen`: neighbourhoods from the spaces `ℝ^q`.
-/

open Set Filter Topology TopCat Function

noncomputable section

namespace FurtherTheorems.TangentialFibration

/-- The finest topology that makes `ℝ^∞` a topological vector space. -/
abbrev finiteSequenceTopology : TopologicalSpace (ℕ →₀ ℝ) :=
  moduleTopology ℝ (ℕ →₀ ℝ)

attribute [local instance] finiteSequenceTopology

/-- The boxes around a finite sequence are neighbourhoods. -/
theorem eventually_abs_sub_lt {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (w : ℕ →₀ ℝ) :
    ∀ᶠ v in 𝓝 w, ∀ n, |v n - w n| < δ n := by
  let φ : (ℕ →₀ ℝ) →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
    Finsupp.linearCombination ℝ fun n ↦ lp.single ⊤ n (δ n)⁻¹
  have hφ : ∀ v n, φ v n = v n * (δ n)⁻¹ := fun v n ↦ by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg, add_mul]
    | single m a =>
      rw [Finsupp.linearCombination_single]
      by_cases h : m = n
      · subst h
        simp
      · simp [Ne.symm h]
  have hc : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  filter_upwards [hc.continuousAt (Metric.ball_mem_nhds (φ w) one_pos)] with v hv n
  have h := (lp.norm_apply_le_norm ENNReal.top_ne_zero (φ v - φ w) n).trans_lt
    (mem_ball_iff_norm.1 hv)
  rw [lp.coeFn_sub, Pi.sub_apply, hφ, hφ, ← sub_mul, norm_mul, norm_inv, Real.norm_eq_abs,
    Real.norm_of_nonneg (hδ n).le, ← div_eq_mul_inv, div_lt_one (hδ n)] at h
  exact h

variable {ι : Type*} [Finite ι]

/-- **Neighbourhoods of tuples of finite sequences.**  A set of tuples is a neighbourhood of its
members when it is open among the tuples of vectors of every `ℝ^q`. -/
theorem mem_nhds_of_isOpen {A : Set (ι → ℕ →₀ ℝ)}
    (hA : ∀ q, IsOpen {c : ι → EuclideanSpace ℝ (Fin q) | (fun i ↦ finiteCoordinates q (c i)) ∈ A})
    {w : ι → ℕ →₀ ℝ} (hw : w ∈ A) : A ∈ 𝓝 w := by
  classical
  let P (q : ℕ) (δ : ℕ → ℝ) : Prop := ∀ v : ι → ℕ →₀ ℝ,
    (∀ i n, |v i n - w i n| ≤ if n < q then δ n else 0) → v ∈ A
  have h₀ : P 0 1 := fun v hv ↦ by
    obtain rfl : v = w := funext fun i ↦ Finsupp.ext fun n ↦
      sub_eq_zero.1 (abs_nonpos_iff.1 ((hv i n).trans_eq (if_neg n.not_lt_zero)))
    exact hw
  have h₁ : ∀ q δ, (∀ n, 0 < δ n) → P q δ → ∃ x > 0, P (q + 1) (update δ q x) := fun q δ hδ hP ↦ by
    obtain ⟨N, hqN, hN⟩ : ∃ N > q, ∀ n ≥ N, ∀ i, w i n = 0 := by
      have hfin : (⋃ i, ((w i).support : Set ℕ)).Finite :=
        finite_iUnion fun i ↦ Finset.finite_toSet _
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine ⟨max (q + 1) (N + 1), by omega, fun n hn i ↦ by_contra fun h ↦ ?_⟩
      have := hN (mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
      omega
    let cut (c : ι → ℕ → ℝ) (i : ι) : ℕ →₀ ℝ :=
      finiteCoordinates N (WithLp.toLp 2 fun m : Fin N ↦ c i m)
    have hcut : ∀ c i n, cut c i n = if n < N then c i n else 0 := fun c i n ↦
      finiteCoordinates_apply N _ n
    let V (k : ℕ) : Set (ι → ℕ → ℝ) := univ.pi fun i ↦ univ.pi fun n ↦ Metric.closedBall (w i n)
      (if n < q then δ n else if n = q then 1 / (k + 1) else 0)
    have hV : ∀ k, IsCompact (V k) := fun k ↦ isCompact_univ_pi fun i ↦ isCompact_univ_pi fun n ↦
      isCompact_closedBall _ _
    have hanti : Antitone V := fun k l h ↦ pi_mono fun i _ ↦ pi_mono fun n _ ↦
      Metric.closedBall_subset_closedBall (by split_ifs <;> first | rfl | gcongr)
    obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' (U := cut ⁻¹' A) hanti.directed_ge hV
      (fun k ↦ (hV k).isClosed) fun c hc ↦ by
        have hcont : Continuous fun (c : ι → ℕ → ℝ) (i : ι) ↦
            (WithLp.toLp 2 fun m : Fin N ↦ c i m : EuclideanSpace ℝ (Fin N)) := by fun_prop
        refine ((hA N).preimage hcont).mem_nhds (hP _ fun i n ↦ ?_)
        change |cut c i n - w i n| ≤ _
        rw [hcut]
        split_ifs with h h' h'
        · exact mem_closedBall_iff_norm.1
            (by simpa [h'] using mem_iInter.1 hc 0 i trivial n trivial)
        · have hc' : ∀ k : ℕ, |c i n - w i n| ≤ 1 / ((k : ℝ) + 1) := fun k ↦ by
            have := mem_closedBall_iff_norm.1 (mem_iInter.1 hc k i trivial n trivial)
            rw [if_neg h'] at this
            refine this.trans ?_
            split_ifs
            · rfl
            · positivity
          exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hc'
        · omega
        · simp [hN n (not_lt.1 h)]
    refine ⟨1 / (k + 1), by positivity, fun v hv ↦ ?_⟩
    have h : cut (fun i n ↦ v i n) ∈ A := hk fun i _ n _ ↦ mem_closedBall_iff_norm.2 <|
      (hv i n).trans_eq <| by
        rcases lt_trichotomy n q with h | h | h
        · simp [h, h.ne, h.trans q.lt_succ_self]
        · simp [h]
        · simp [h.not_gt, h.ne', Nat.not_lt.2 (Nat.succ_le_of_lt h)]
    have e : cut (fun i n ↦ v i n) = v := funext fun i ↦ Finsupp.ext fun n ↦ by
      rw [hcut fun i n ↦ v i n, ite_eq_left_iff]
      intro h
      have := hv i n
      rw [if_neg (by omega), hN n (not_lt.1 h), sub_zero] at this
      exact (abs_nonpos_iff.1 this).symm
    exact e ▸ h
  choose! x hx hP using h₁
  let D : ∀ q, {δ : ℕ → ℝ // (∀ n, 0 < δ n) ∧ P q δ} := fun q ↦ Nat.rec ⟨1, fun _ ↦ one_pos, h₀⟩
    (fun q δ ↦ ⟨update δ.1 q (x q δ.1), fun n ↦ by
      by_cases h : n = q
      · subst h
        simpa using hx _ _ δ.2.1 δ.2.2
      · simpa [h] using δ.2.1 n, hP _ _ δ.2.1 δ.2.2⟩) q
  have hD : ∀ q n, n < q → (D q).1 n = (D (n + 1)).1 n := fun q n h ↦ by
    induction q, h using Nat.le_induction with
    | base => rfl
    | succ q hq ih => exact (update_of_ne (by omega) _ _).trans ih
  have h₂ := eventually_all.2 fun i ↦ (continuous_apply i).continuousAt.eventually
    (eventually_abs_sub_lt (fun n ↦ (D (n + 1)).2.1 n) (w i))
  filter_upwards [h₂] with v hv
  have hfin : (⋃ i, ((v i).support ∪ (w i).support : Finset ℕ) : Set ℕ).Finite :=
    finite_iUnion fun i ↦ Finset.finite_toSet _
  obtain ⟨q, hq⟩ := hfin.bddAbove
  refine (D (q + 1)).2.2 v fun i n ↦ ?_
  split_ifs with h
  · rw [hD _ _ h]
    exact (hv i n).le
  · have hn : n ∉ (v i).support ∪ (w i).support := fun hn ↦
      h (Nat.lt_succ_of_le (hq (mem_iUnion.2 ⟨i, hn⟩)))
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
    simp [hn]

end FurtherTheorems.TangentialFibration
