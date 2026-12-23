/-
Vector fields bent towards the normals of a surface and of discs: a path of fields which points away
from them is changed such that it arrives there in given directions.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.UrysohnsLemma

/-!
# Fields bent towards the normals

A path of vector fields points away from a closed surface `S` and from discs with their rims on `S`,
where it is not defined. At both ends of the path the fields arrive at `S` in the directions of the
normals `N` and have limits at both sides of the discs. The path is changed near `S` and the discs,
and not at its ends, such that it does so at all times.

## Main results

* `FurtherProofs.KuperbergFramed.exists_bent_unit_fields`: the statement for fields of length one;
* `FurtherProofs.KuperbergFramed.exists_bent_fields`: the statement for fields without zeros.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function which is one on a closed set and zero off a neighbourhood of it, both up to a closed
set, where it may be discontinuous. -/
theorem exists_collar_function [TopologicalSpace.MetrizableSpace M] {P F O : Set M}
    (hF : IsClosed F) (hO : IsOpen O) (hFO : F \ P ⊆ O) :
    ∃ ρ : M → ℝ, ContinuousOn ρ Pᶜ ∧ (∀ q, ρ q ∈ Icc 0 1) ∧ (∀ q ∈ F \ P, ρ q = 1) ∧
      ∀ q ∉ O, ρ q = 0 := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    (X := (Pᶜ : Set M)) (hO.isClosed_compl.preimage continuous_subtype_val)
    (hF.preimage continuous_subtype_val)
    (disjoint_left.2 fun q hq hq' => hq (hFO ⟨hq', q.2⟩))
  refine ⟨fun q => if h : q ∈ Pᶜ then f ⟨q, h⟩ else 0, ?_, fun q => ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine f.continuous.congr fun q => ?_
    rw [domRestrict_apply, dif_pos q.2]
  · dsimp only
    split_ifs with h
    exacts [hf _, by simp]
  · exact (dif_pos hq.2).trans (hf1 hq.1)
  · dsimp only
    split_ifs with h
    exacts [hf0 hq, rfl]

/-- A field along a closed surface which points away from the discs near their base points. -/
theorem exists_push_field [NormalSpace M] [T1Space M] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {U : Set M} {K : Fin g → Set M}
    (hK : ∀ j, IsOpen (K j)) (hKK : Pairwise fun i j => Disjoint (K i) (K j)) {b : Fin g → M}
    (hbe : ∀ j, b j ∈ (e j).target) (hbK : ∀ j, b j ∈ K j)
    (hUs : ∀ j, ∀ᶠ q in 𝓝 (b j), q ∈ U → ((e j).symm q).2 ≠ 0)
    {η : M → E →L[ℝ] ℝ} (hη : Continuous η) {ξ : Fin g → M → E →L[ℝ] ℝ}
    (hξ : ∀ j, ContinuousOn (ξ j) (e j).target) (hξ0 : ∀ j, ξ j (b j) ≠ 0)
    {n : M → E} (hn : Continuous n) (hηn : ∀ j, 0 < η (b j) (n (b j)))
    (hξn : ∀ j, ξ j (b j) (n (b j)) = 0) :
    ∃ a : M → E, ContinuousOn a U ∧ (∃ C, ∀ q, ‖a q‖ ≤ C) ∧ (∀ q, η q (a q) = 0) ∧
      (∀ j, ∀ q ∈ K j, 0 ≤ ((e j).symm q).2 * ξ j q (a q)) ∧
      ∀ j, ∃ α > 0, ∀ᶠ q in 𝓝 (b j),
        α * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q (a q) := by
  -- the fields near the base points
  have h1 (j : Fin g) : ∃ a : M → E, Continuous a ∧ (∀ q, η q (a q) = 0) ∧
      0 < ξ j (b j) (a (b j)) := by
    obtain ⟨w, hw⟩ : ∃ w, ξ j (b j) w ≠ 0 := by
      by_contra! h
      exact hξ0 j (ContinuousLinearMap.ext h)
    refine ⟨fun q => η q (n q) • (ξ j (b j) w • w) - η q (ξ j (b j) w • w) • n q, by fun_prop,
      fun q => ?_, ?_⟩
    · simp only [map_sub, map_smul, smul_eq_mul]
      ring
    · simp only [map_sub, map_smul, smul_eq_mul, hξn, mul_zero, sub_zero]
      exact mul_pos (hηn j) (mul_self_pos.2 hw)
  choose a ha hηa hξa using h1
  have hξc (j : Fin g) : ContinuousAt (fun q => ξ j q (a j q)) (b j) :=
    ((hξ j).continuousAt ((e j).open_target.mem_nhds (hbe j))).clm_apply (ha j).continuousAt
  have h2 (j : Fin g) : ∃ O : Set M, IsOpen O ∧ b j ∈ O ∧ ∀ q ∈ O, q ∈ K j ∧ q ∈ (e j).target ∧
      0 < ξ j q (a j q) ∧ ‖a j q‖ < ‖a j (b j)‖ + 1 ∧ (q ∈ U → ((e j).symm q).2 ≠ 0) := by
    have h3 : ∀ᶠ q in 𝓝 (b j), q ∈ K j ∧ q ∈ (e j).target ∧
        0 < ξ j q (a j q) ∧ ‖a j q‖ < ‖a j (b j)‖ + 1 ∧ (q ∈ U → ((e j).symm q).2 ≠ 0) :=
      ((hK j).eventually_mem (hbK j)).and (((e j).open_target.eventually_mem (hbe j)).and
        (((hξc j).eventually (lt_mem_nhds (hξa j))).and
          (((ha j).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).and (hUs j))))
    obtain ⟨O, hO, hOo, hb⟩ := eventually_nhds_iff.1 h3
    exact ⟨O, hOo, hb, hO⟩
  choose O hO hbO hOK using h2
  have h3 (j : Fin g) : ∃ χ : C(M, ℝ), (∀ q ∉ O j, χ q = 0) ∧ χ (b j) = 1 ∧ ∀ q, χ q ∈ Icc 0 1 := by
    obtain ⟨χ, h0, h1, hχ⟩ := exists_continuous_zero_one_of_isClosed (hO j).isClosed_compl
      (isClosed_singleton (x := b j)) (disjoint_singleton_right.2 fun h => h (hbO j))
    exact ⟨χ, h0, h1 rfl, hχ⟩
  choose χ hχ0 hχ1 hχ using h3
  let s : Fin g → M → ℝ := fun j q => ((e j).symm q).2
  let ε : Fin g → M → ℝ := fun j q => s j q / |s j q|
  have hε (j : Fin g) (q : M) : s j q * ε j q = |s j q| := by
    rcases eq_or_ne (s j q) 0 with h | h
    · simp [h]
    · simp only [ε]
      rw [mul_div_assoc', ← abs_mul_abs_self, mul_div_cancel_right₀ _ (abs_ne_zero.2 h)]
  have hε1 (j : Fin g) (q : M) : ‖ε j q‖ ≤ 1 := by
    simp only [ε]
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact div_self_le_one _
  have hsum (j : Fin g) (q : M) (hq : q ∈ K j) :
      ∑ i, (χ i q * ε i q) • a i q = (χ j q * ε j q) • a j q := by
    refine Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)
    rw [hχ0 i q fun h => disjoint_left.1 (hKK hi) (hOK i q h).1 hq, zero_mul, zero_smul]
  have hle (j : Fin g) (q : M) : ‖(χ j q * ε j q) • a j q‖ ≤ χ j q * ‖a j q‖ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (hχ j q).1]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hχ j q).1 (hε1 j q)) (norm_nonneg _)
  refine ⟨fun q => ∑ j, (χ j q * ε j q) • a j q, ?_, ⟨∑ j, (‖a j (b j)‖ + 1), fun q => ?_⟩,
    fun q => ?_, fun j q hq => ?_, fun j => ?_⟩
  · refine continuousOn_finsetSum _ fun j _ q hq => ContinuousAt.continuousWithinAt ?_
    by_cases h : q ∈ O j
    · have h1 : ContinuousAt (s j) q := ((e j).continuousAt_symm (hOK j q h).2.1).snd
      have h2 : s j q ≠ 0 := (hOK j q h).2.2.2.2 hq
      exact ((χ j).continuous.continuousAt.mul (h1.div h1.abs (abs_ne_zero.2 h2))).smul
        (ha j).continuousAt
    · have h1 : (χ j q * ε j q) • a j q = 0 := by rw [hχ0 j q h, zero_mul, zero_smul]
      rw [ContinuousAt, h1]
      refine squeeze_zero_norm (fun q => hle j q) ?_
      have h2 : Tendsto (fun q => χ j q * ‖a j q‖) (𝓝 q) (𝓝 (χ j q * ‖a j q‖)) :=
        ((χ j).continuous.mul (ha j).norm).tendsto q
      rwa [hχ0 j q h, zero_mul] at h2
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (hle j q).trans ?_)
    by_cases h : q ∈ O j
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hχ j q).2).trans (hOK j q h).2.2.2.1.le
    · rw [hχ0 j q h, zero_mul]
      positivity
  · simp only [map_sum, map_smul, hηa, smul_zero, Finset.sum_const_zero]
  · dsimp only
    rw [hsum j q hq, map_smul, smul_eq_mul]
    by_cases h : q ∈ O j
    · have h1 := mul_nonneg (mul_nonneg (hχ j q).1 (abs_nonneg (s j q))) (hOK j q h).2.2.1.le
      rw [← hε] at h1
      linarith
    · rw [hχ0 j q h, zero_mul, zero_mul, mul_zero]
  · refine ⟨ξ j (b j) (a j (b j)) / 2, half_pos (hξa j), ?_⟩
    have h1 : ∀ᶠ q in 𝓝 (b j), ξ j (b j) (a j (b j)) / 2 < χ j q * ξ j q (a j q) :=
      (((χ j).continuous.continuousAt (x := b j)).mul (hξc j)).eventually (lt_mem_nhds
        (by simpa [hχ1] using hξa j))
    filter_upwards [h1, (hK j).eventually_mem (hbK j)] with q h1 h2
    rw [hsum j q h2, map_smul, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_right h1.le (abs_nonneg (s j q))
    refine h3.trans_eq ?_
    rw [← hε]
    simp only [s]
    ring

/-- On the way from `w` to `v` the vector makes a detour in the direction of `a`. -/
noncomputable def detour (w v a : E) (r : ℝ) : E :=
  (1 - r) • w + r • v + (r * (1 - r) * ‖w - v‖) • a

section Detour

variable {w v a : E} {r : ℝ} {φ : E →L[ℝ] ℝ}

/-- There is no detour from a vector to itself. -/
theorem detour_self (w a : E) (r : ℝ) : detour w w a r = w := by
  simp [detour, ← add_smul]

/-- The detour begins at its first vector. -/
theorem detour_zero (w v a : E) : detour w v a 0 = w := by
  simp [detour]

/-- The detour stays on the side where its ends are. -/
theorem detour_pos (hr : r ∈ Icc (0 : ℝ) 1) (hw : 0 < φ w) (hv : 0 < φ v) (ha : 0 ≤ φ a) :
    0 < φ (detour w v a r) := by
  have h0 : 0 ≤ r * (1 - r) * ‖w - v‖ * φ a :=
    mul_nonneg (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (norm_nonneg _)) ha
  simp only [detour, map_add, map_smul, smul_eq_mul]
  rcases hr.1.eq_or_lt with rfl | h
  · simpa using hw
  · have := mul_nonneg (sub_nonneg.2 hr.2) hw.le
    have := mul_pos h hv
    linarith

/-- The detour does not lead much further to the wrong side than its ends are. -/
theorem le_detour (hr : r ∈ Icc (0 : ℝ) 1) (hw1 : ‖w‖ = 1) (hv1 : 1 / 2 ≤ ‖v‖) {c α C : ℝ}
    (hα : 0 < α) (hw : -c ≤ φ w) (hv : -c ≤ φ v) (ha : α ≤ φ a) (haC : ‖a‖ ≤ C)
    (hc : 0 ≤ c) (hcα : c * (2 + C) ≤ α / 4) :
    -(4 * c) * ‖detour w v a r‖ ≤ φ (detour w v a r) := by
  obtain ⟨m, hm⟩ : ∃ m, m = r * (1 - r) * ‖w - v‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (norm_nonneg _)
  have h1 : -c + m * α ≤ φ (detour w v a r) := by
    simp only [detour, map_add, map_smul, smul_eq_mul, ← hm]
    nlinarith [mul_le_mul_of_nonneg_left hw (sub_nonneg.2 hr.2), mul_le_mul_of_nonneg_left hv hr.1,
      mul_le_mul_of_nonneg_left ha hm0]
  rcases le_or_gt c (m * α) with h2 | h2
  · have := mul_nonneg (mul_nonneg zero_le_four hc) (norm_nonneg (detour w v a r))
    linarith
  · have hC : 0 ≤ C := (norm_nonneg a).trans haC
    have h3 : 1 / 2 - m * (2 + C) ≤ ‖detour w v a r‖ := by
      have hma : ‖m • a‖ ≤ m * C := by
        rw [norm_smul, Real.norm_of_nonneg hm0]
        exact mul_le_mul_of_nonneg_left haC hm0
      rcases le_total r (1 / 2) with h | h
      · have h4 : ‖r • (w - v)‖ ≤ 2 * m := by
          rw [norm_smul, Real.norm_of_nonneg hr.1, hm]
          nlinarith [norm_nonneg (w - v), hr.1, mul_nonneg hr.1 (norm_nonneg (w - v))]
        have h5 : w = detour w v a r + r • (w - v) - m • a := by
          rw [detour, ← hm]
          module
        have h6 := norm_sub_le (detour w v a r + r • (w - v)) (m • a)
        have h7 := norm_add_le (detour w v a r) (r • (w - v))
        rw [← h5, hw1] at h6
        linarith
      · have h4 : ‖(1 - r) • (v - w)‖ ≤ 2 * m := by
          rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2), hm, norm_sub_rev]
          nlinarith [norm_nonneg (w - v), hr.2,
            mul_nonneg (sub_nonneg.2 hr.2) (norm_nonneg (w - v))]
        have h5 : v = detour w v a r + (1 - r) • (v - w) - m • a := by
          rw [detour, ← hm]
          module
        have h6 := norm_sub_le (detour w v a r + (1 - r) • (v - w)) (m • a)
        have h7 := norm_add_le (detour w v a r) ((1 - r) • (v - w))
        rw [← h5] at h6
        linarith
    have h4 : m * (2 + C) ≤ 1 / 4 := by
      have h5 : m * α * (2 + C) ≤ c * (2 + C) := mul_le_mul_of_nonneg_right h2.le (by linarith)
      have h6 : m * (2 + C) * α ≤ 1 / 4 * α := by linarith
      exact le_of_mul_le_mul_right h6 hα
    nlinarith [mul_nonneg hm0 hα.le]

end Detour


/-- Near its end the detour is near its second vector. -/
theorem tendsto_detour {X : Type*} {l : Filter X} {w v a : X → E} {r : X → ℝ} {v₀ : E} {C : ℝ}
    (hw : ∀ᶠ x in l, ‖w x‖ ≤ 1) (hv : Tendsto v l (𝓝 v₀)) (ha : ∀ x, ‖a x‖ ≤ C)
    (hr : ∀ x, r x ∈ Icc (0 : ℝ) 1) (hr1 : Tendsto r l (𝓝 1)) :
    Tendsto (fun x => detour (w x) (v x) (a x) (r x)) l (𝓝 v₀) := by
  have h1 : Tendsto (fun x => (1 - r x) • (w x + (r x * ‖w x - v x‖) • a x)) l (𝓝 0) := by
    refine Tendsto.zero_smul_isBoundedUnder_le
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr1)
      (isBoundedUnder_of_eventually_le (a := 1 + (1 + (‖v₀‖ + 1)) * C) ?_)
    filter_upwards [hw, hv.norm.eventually (gt_mem_nhds (lt_add_one _))] with x h1 h2
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    have h3 := norm_sub_le (w x) (v x)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (hr x).1, norm_norm]
    refine mul_le_mul ?_ (ha x) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (hr x).2).trans (by linarith)
  have h2 := h1.add (hr1.smul hv)
  rw [zero_add, one_smul] at h2
  refine h2.congr fun x => ?_
  rw [detour]
  module

/-- The path `N` of fields, changed such that it begins and ends like the path `W`. -/
noncomputable def bent (N W : I × M → E) (p : I × M) : E :=
  N p + ((1 - p.1 : ℝ) • (W (0, p.2) - N (0, p.2)) + (p.1 : ℝ) • (W (1, p.2) - N (1, p.2)))

section Bent

variable {N W : I × M → E} {l : Filter M} {p : M} {v₀ v₁ : E}

omit [TopologicalSpace M] in
/-- The bent path begins like `W`. -/
theorem bent_zero (q : M) : bent N W (0, q) = W (0, q) := by
  simp [bent]

omit [TopologicalSpace M] in
/-- The bent path ends like `W`. -/
theorem bent_one (q : M) : bent N W (1, q) = W (1, q) := by
  simp [bent]

/-- The limits of the bent path at a point where `W` has limits at both ends. -/
theorem tendsto_bent (hN : Continuous N) (hl : l ≤ 𝓝 p)
    (h0 : Tendsto (fun q => W (0, q)) l (𝓝 v₀)) (h1 : Tendsto (fun q => W (1, q)) l (𝓝 v₁))
    (t : I) : Tendsto (bent N W) (𝓝 t ×ˢ l)
      (𝓝 (N (t, p) + ((1 - t : ℝ) • (v₀ - N (0, p)) + (t : ℝ) • (v₁ - N (1, p))))) := by
  have ht : Tendsto (fun q : I × M => (q.1 : ℝ)) (𝓝 t ×ˢ l) (𝓝 t) :=
    (continuous_subtype_val.tendsto t).comp tendsto_fst
  have h2 (t : I) : Tendsto (fun q => N (t, q)) l (𝓝 (N (t, p))) :=
    ((hN.comp (Continuous.prodMk_right t)).tendsto p).mono_left hl
  refine Tendsto.add ?_ (((tendsto_const_nhds.sub ht).smul ((h0.sub (h2 0)).comp tendsto_snd)).add
    (ht.smul ((h1.sub (h2 1)).comp tendsto_snd)))
  exact (hN.tendsto (t, p)).mono_left (nhds_prod_eq (x := t) (y := p) ▸ prod_mono le_rfl hl)

omit [TopologicalSpace M] in
/-- What holds near every time holds at all times. -/
theorem eventually_forall_time {Q : I × M → Prop} (h : ∀ t, ∀ᶠ q in 𝓝 t ×ˢ l, Q q) :
    ∀ᶠ q in l, ∀ t, Q (t, q) := by
  have h1 := isCompact_univ.mem_nhdsSet_prod_of_forall (s := {q | Q q}) fun t _ => h t
  rw [nhdsSet_univ] at h1
  have h2 : ∀ᶠ q in (⊤ : Filter I) ×ˢ l, Q q := h1
  rw [prod_comm, eventually_map] at h2
  exact mem_prod_top.1 h2

/-- If `W` stays on one side and `N` between the sides, then the limits of the bent path are on that
side. -/
theorem exists_tendsto_bent (hN : Continuous N) (hl : l ≤ 𝓝 p) {φ : M → E →L[ℝ] ℝ}
    (hφ : ContinuousAt φ p) (hφ0 : φ p ≠ 0) (hφN : ∀ t, φ p (N (t, p)) = 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ q in l, ∀ t, c ≤ φ q (W (t, q)))
    (h0 : Tendsto (fun q => W (0, q)) l (𝓝 v₀)) (h1 : Tendsto (fun q => W (1, q)) l (𝓝 v₁))
    (t : I) : ∃ v, Tendsto (bent N W) (𝓝 t ×ˢ l) (𝓝 v) ∧ 0 < φ p v := by
  rcases l.eq_or_neBot with rfl | hl'
  · obtain ⟨w, hw⟩ : ∃ w, φ p w ≠ 0 := by
      by_contra! h
      exact hφ0 (ContinuousLinearMap.ext h)
    refine ⟨φ p w • w, by simp, ?_⟩
    rw [map_smul]
    exact mul_self_pos.2 hw
  · have hφl {w : M → E} {v : E} (hw : Tendsto w l (𝓝 v)) :
        Tendsto (fun q => φ q (w q)) l (𝓝 (φ p v)) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (φ p, v)).comp
        ((hφ.tendsto.mono_left hl).prodMk_nhds hw)
    have h2 : c ≤ φ p v₀ := ge_of_tendsto (hφl h0) (h.mono fun q hq => hq 0)
    have h3 : c ≤ φ p v₁ := ge_of_tendsto (hφl h1) (h.mono fun q hq => hq 1)
    refine ⟨_, tendsto_bent hN hl h0 h1 t, ?_⟩
    simp only [map_add, map_sub, map_smul, hφN, smul_eq_mul, sub_zero, zero_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left h3 t.2.1]

end Bent

/-- **A path of unit fields bent towards the normals.** The fields `W` point away from the surface
`S` and from the discs; at both ends they arrive at the surface in the directions of `N`, and have
limits at both sides of the discs. They are changed such that they do so at all times. The points of
`P` are exceptional: there the discs are based, or nothing depends on the time. -/
theorem exists_bent_unit_fields [TopologicalSpace.MetrizableSpace M] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, closedBall 0 1 ×ˢ {0} ⊆ (e j).source)
    (hd : Pairwise fun i j =>
      Disjoint (e i '' (closedBall 0 1 ×ˢ {0})) (e j '' (closedBall 0 1 ×ˢ {0})))
    {U S P : Set M} (hS : IsClosed S) (hUS : Disjoint U S)
    (hUs : ∀ j, ∀ᶠ q in 𝓝ˢ (e j '' (closedBall 0 1 ×ˢ {0})), q ∈ U → ((e j).symm q).2 ≠ 0)
    (hrim : ∀ j z, ‖z‖ ≤ 1 → (e j (z, 0) ∈ S ↔ ‖z‖ = 1))
    {u : Fin g → ℂ} (hu : ∀ j, ‖u j‖ = 1) (hP : P.Finite) (hPS : P ⊆ S)
    {η : M → E →L[ℝ] ℝ} (hη : Continuous η) {ξ : Fin g → M → E →L[ℝ] ℝ}
    (hξ : ∀ j, ContinuousOn (ξ j) (e j).target) (hξ0 : ∀ j z, ‖z‖ ≤ 1 → ξ j (e j (z, 0)) ≠ 0)
    {W N : I × M → E} (hW : ContinuousOn W (univ ×ˢ U)) (hW1 : ∀ t, ∀ q ∈ U, ‖W (t, q)‖ = 1)
    (hWS : ∀ p ∈ S \ P, ∀ᶠ q in 𝓝 p, q ∈ U → ∀ t, 0 < η q (W (t, q)))
    (hWD : ∀ j z, ‖z‖ < 1 → ∃ c > 0, ∀ᶠ q in 𝓝 (e j (z, 0)), q ∈ U → ∀ t,
      c * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q (W (t, q)))
    (hWP : ∀ j, ∀ c > 0, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t,
      -c * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q (W (t, q)))
    (hN : Continuous N) (hNS : ∀ t, ∀ p ∈ S, ‖N (t, p)‖ = 1 ∧ 0 < η p (N (t, p)))
    (hND : ∀ t j z, ‖z‖ ≤ 1 → ξ j (e j (z, 0)) (N (t, e j (z, 0))) = 0)
    (h01S : ∀ t, t = 0 ∨ t = 1 → ∀ p ∈ S \ P,
      Tendsto (fun q => W (t, q)) (𝓝[U] p) (𝓝 (N (t, p))))
    (h01D : ∀ t, t = 0 ∨ t = 1 → ∀ j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto (fun q => W (t, q)) (𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0))) (𝓝 v))
    (hP0 : ∀ p ∈ P, (∀ j, p ≠ e j (u j, 0)) → ∀ᶠ q in 𝓝 p, ∀ t, N (t, q) = N (0, q) ∧
      (q ∈ U → W (t, q) = W (0, q))) :
    ∃ V : I × M → E, ContinuousOn V (univ ×ˢ U) ∧ (∀ t, ∀ q ∈ U, ‖V (t, q)‖ = 1) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ q ∈ U, V (t, q) = W (t, q)) ∧
      (∀ t, ∀ p ∈ S \ P, Tendsto V (𝓝[univ ×ˢ U] (t, p)) (𝓝 (N (t, p)))) ∧
      (∀ t j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
        Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2}] (t, e j (z, 0))) (𝓝 v) ∧
          0 < ε * ξ j (e j (z, 0)) v) ∧
      (∀ j, ∀ c > 0, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t,
        -c * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q (V (t, q))) ∧
      ∀ p ∈ P, (∀ j, p ≠ e j (u j, 0)) → ∀ᶠ q in 𝓝 p, q ∈ U → ∀ t, V (t, q) = W (0, q) := by
  classical
  let := TopologicalSpace.metrizableSpaceMetric M
  -- neighbourhoods of the discs
  have hDc (j : Fin g) : IsCompact (e j '' (closedBall 0 1 ×ˢ {0})) :=
    ((isCompact_closedBall 0 1).prod isCompact_singleton).image_of_continuousOn
      ((e j).continuousOn.mono (he j))
  have hK : Pairwise (Function.onFun Disjoint fun j => 𝓝ˢ (e j '' (closedBall 0 1 ×ˢ {0}))) :=
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hDc i) (hDc j) (hd hij))
  obtain ⟨K, hK, hKK⟩ := hK.exists_mem_filter_basis_of_disjoint fun j => hasBasis_nhdsSet _
  have hmem {j : Fin g} {z : ℂ} (hz : ‖z‖ ≤ 1) : e j (z, 0) ∈ e j '' (closedBall 0 1 ×ˢ {0}) :=
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have htarget {j : Fin g} {z : ℂ} (hz : ‖z‖ ≤ 1) : e j (z, 0) ∈ (e j).target :=
    (e j).map_source (he j ⟨mem_closedBall_zero_iff.2 hz, rfl⟩)
  have hUs' {j : Fin g} {z : ℂ} (hz : ‖z‖ ≤ 1) :
      ∀ᶠ q in 𝓝 (e j (z, 0)), q ∈ U → ((e j).symm q).2 ≠ 0 :=
    (hUs j).filter_mono (nhds_le_nhdsSet (hmem hz))
  have hbS (j : Fin g) : e j (u j, 0) ∈ S := (hrim j _ (hu j).le).2 (hu j)
  obtain ⟨a, hac, ⟨C, hC⟩, hηa, haK, hab⟩ := exists_push_field (fun j => (hK j).1) hKK
    (b := fun j => e j (u j, 0)) (fun j => htarget (hu j).le) (fun j => (hK j).2 (hmem (hu j).le))
    (fun j => hUs' (hu j).le) hη hξ (fun j => hξ0 j _ (hu j).le)
    (hN.comp (Continuous.prodMk_right 0)) (fun j => (hNS 0 _ (hbS j)).2)
    (fun j => hND 0 j _ (hu j).le)
  -- the bent fields near the surface and near the discs
  have hbS' (p : M) (hp : p ∈ S \ P) (t : I) :
      Tendsto (bent N W) (𝓝 t ×ˢ 𝓝[U] p) (𝓝 (N (t, p))) := by
    simpa using tendsto_bent hN nhdsWithin_le_nhds (h01S 0 (Or.inl rfl) p hp)
      (h01S 1 (Or.inr rfl) p hp) t
  have hbD (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (t : I) : ∃ v,
      Tendsto (bent N W) (𝓝 t ×ˢ 𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0))) (𝓝 v) ∧
        0 < ε * ξ j (e j (z, 0)) v := by
    obtain ⟨c, hc, h1⟩ := hWD j z hz
    obtain ⟨v₀, h2⟩ := h01D 0 (Or.inl rfl) j z hz ε hε
    obtain ⟨v₁, h3⟩ := h01D 1 (Or.inr rfl) j z hz ε hε
    have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> simp
    refine exists_tendsto_bent hN nhdsWithin_le_nhds (φ := fun q => ε • ξ j q)
      (((hξ j).continuousAt ((e j).open_target.mem_nhds (htarget hz.le))).const_smul ε)
      (smul_ne_zero hε0 (hξ0 j z hz.le)) (fun t => by simp [hND t j z hz.le]) hc ?_ h2 h3 t
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h1] with q h5 h6 t
    have h7 := h5 h6.1 t
    refine le_of_mul_le_mul_right ?_ h6.2
    rcases hε with rfl | rfl
    · rw [abs_of_pos (by simpa using h6.2)] at h7
      simpa [mul_comm] using h7
    · rw [abs_of_neg (by simpa using h6.2)] at h7
      simpa [mul_comm] using h7
  -- near them the bent fields point to the same sides as `W`
  have hS2 (p : M) (hp : p ∈ S \ P) : ∀ᶠ q in 𝓝 p, q ∈ U →
      ∀ t, 0 < η q (bent N W (t, q)) ∧ 1 / 2 ≤ ‖bent N W (t, q)‖ := by
    refine eventually_nhdsWithin_iff.1 (eventually_forall_time
      (Q := fun q => 0 < η q.2 (bent N W q) ∧ 1 / 2 ≤ ‖bent N W q‖) fun t => ?_)
    have h1 : Tendsto (fun q : I × M => η q.2 (bent N W q)) (𝓝 t ×ˢ 𝓝[U] p)
        (𝓝 (η p (N (t, p)))) :=
      ((continuous_fst.clm_apply continuous_snd).tendsto (η p, N (t, p))).comp
        ((((hη.tendsto p).mono_left nhdsWithin_le_nhds).comp tendsto_snd).prodMk_nhds
          (hbS' p hp t))
    filter_upwards [h1.eventually (lt_mem_nhds (hNS t p hp.1).2),
      (hbS' p hp t).norm.eventually
        (lt_mem_nhds (a := (1 / 2 : ℝ)) (by rw [(hNS t p hp.1).1]; norm_num))] with q h2 h3
    exact ⟨h2, h3.le⟩
  have hD2 (j : Fin g) (z : ℂ) (hz : ‖z‖ < 1) : ∀ᶠ q in 𝓝 (e j (z, 0)), q ∈ U →
      ∀ t, 0 < ((e j).symm q).2 * ξ j q (bent N W (t, q)) := by
    have h1 (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∀ᶠ q in 𝓝 (e j (z, 0)),
        q ∈ U ∧ 0 < ε * ((e j).symm q).2 → ∀ t, 0 < ε * ξ j q (bent N W (t, q)) := by
      refine eventually_nhdsWithin_iff.1 (eventually_forall_time
        (Q := fun q => 0 < ε * ξ j q.2 (bent N W q)) fun t => ?_)
      obtain ⟨v, hv, h2⟩ := hbD j z hz ε hε t
      have h3 : Tendsto (fun q : I × M => ε * ξ j q.2 (bent N W q))
          (𝓝 t ×ˢ 𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0)))
          (𝓝 (ε * ξ j (e j (z, 0)) v)) :=
        (((continuous_fst.clm_apply continuous_snd).tendsto (ξ j (e j (z, 0)), v)).comp
          ((((((hξ j).continuousAt ((e j).open_target.mem_nhds (htarget hz.le))).tendsto.mono_left
            nhdsWithin_le_nhds).comp tendsto_snd)).prodMk_nhds hv)).const_mul ε
      exact h3.eventually (lt_mem_nhds h2)
    filter_upwards [h1 1 (Or.inl rfl), h1 (-1) (Or.inr rfl), hUs' hz.le] with q h2 h3 h4 hq t
    rcases (h4 hq).lt_or_gt with h5 | h5
    · have := h3 ⟨hq, by linarith⟩ t
      exact mul_pos_of_neg_of_neg h5 (by linarith)
    · have := h2 ⟨hq, by linarith⟩ t
      exact mul_pos h5 (by linarith)
  -- the neighbourhood of the surface and the discs where the fields are changed
  obtain ⟨A, hA⟩ : ∃ A : Set M, A = {q | q ∈ U → (∀ t, 0 < η q (W (t, q)) ∧
      0 < η q (bent N W (t, q)) ∧ 1 / 2 ≤ ‖bent N W (t, q)‖) ∨ ∃ j, q ∈ K j ∧ ∀ t,
        0 < ((e j).symm q).2 * ξ j q (W (t, q)) ∧
        0 < ((e j).symm q).2 * ξ j q (bent N W (t, q))} := ⟨_, rfl⟩
  have hSA {p : M} (hp : p ∈ S \ P) : p ∈ interior A := by
    rw [mem_interior_iff_mem_nhds, hA]
    filter_upwards [hWS p hp, hS2 p hp] with q h1 h2 hq
    exact Or.inl fun t => ⟨h1 hq t, h2 hq t⟩
  have hDA {j : Fin g} {z : ℂ} (hz : ‖z‖ < 1) : e j (z, 0) ∈ interior A := by
    rw [mem_interior_iff_mem_nhds, hA]
    obtain ⟨c, hc, h1⟩ := hWD j z hz
    filter_upwards [h1, hD2 j z hz, hUs' hz.le, (hK j).1.mem_nhds ((hK j).2 (hmem hz.le))]
      with q h1 h2 h3 h4 hq
    exact Or.inr ⟨j, h4, fun t =>
      ⟨(mul_pos hc (abs_pos.2 (h3 hq))).trans_le (h1 hq t), h2 hq t⟩⟩
  have hF : IsClosed (S ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ {0})) :=
    hS.union (isClosed_iUnion_of_finite fun j => (hDc j).isClosed)
  obtain ⟨ρ, hρc, hρ, hρ1, hρ0⟩ := exists_collar_function (P := P) hF (isOpen_interior (s := A)) (by
    rintro q ⟨hq | hq, hqP⟩
    · exact hSA ⟨hq, hqP⟩
    · obtain ⟨j, ⟨z, s⟩, ⟨hz, hs⟩, rfl⟩ := mem_iUnion.1 hq
      obtain rfl : s = 0 := hs
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      rcases hz1.lt_or_eq with h | h
      · exact hDA h
      · exact hSA ⟨(hrim j z hz1).2 h, hqP⟩)
  -- the new fields, up to their lengths
  obtain ⟨x, hx⟩ : ∃ x : I × M → E, ∀ t q,
      x (t, q) = detour (W (t, q)) (bent N W (t, q)) (a q) (ρ q) :=
    ⟨fun q => detour (W q) (bent N W q) (a q.2) (ρ q.2), fun _ _ => rfl⟩
  have hW0 {t : I} {q : M} (hq : q ∈ U) : W (t, q) ≠ 0 := by
    rw [← norm_ne_zero_iff, hW1 t q hq]
    exact one_ne_zero
  have hx0 {t : I} {q : M} (hq : q ∈ U) : x (t, q) ≠ 0 := by
    rw [hx]
    by_cases h : q ∈ interior A
    · have h1 := interior_subset h
      rw [hA] at h1
      rcases h1 hq with h1 | ⟨j, hj, h1⟩ <;> intro h2
      · have h3 := detour_pos (hρ q) (h1 t).1 (h1 t).2.1 (hηa q).ge
        rw [h2, map_zero] at h3
        exact h3.false
      · have h3 := detour_pos (φ := ((e j).symm q).2 • ξ j q) (hρ q) (h1 t).1 (h1 t).2 (haK j q hj)
        rw [h2, map_zero] at h3
        exact h3.false
    · rw [hρ0 q h, detour_zero]
      exact hW0 hq
  have hWc (t : I) : ContinuousOn (fun q : I × M => W (t, q.2)) (univ ×ˢ U) :=
    hW.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩
  have hbc : ContinuousOn (bent N W) (univ ×ˢ U) := by
    have h1 (t : I) : Continuous (fun q : I × M => N (t, q.2)) := by fun_prop
    have h2 : Continuous (fun q : I × M => (q.1 : ℝ)) := by fun_prop
    exact hN.continuousOn.add (((continuousOn_const.sub h2.continuousOn).smul
      ((hWc 0).sub (h1 0).continuousOn)).add (h2.continuousOn.smul
        ((hWc 1).sub (h1 1).continuousOn)))
  have hUP : U ⊆ Pᶜ := fun q hq hqP => disjoint_left.1 hUS hq (hPS hqP)
  have hxc : ContinuousOn x (univ ×ˢ U) := by
    have h1 : ContinuousOn (fun q : I × M => ρ q.2) (univ ×ˢ U) :=
      hρc.comp continuousOn_snd fun q hq => hUP hq.2
    have h2 : ContinuousOn (fun q : I × M => a q.2) (univ ×ˢ U) :=
      hac.comp continuousOn_snd fun q hq => hq.2
    refine ContinuousOn.congr ?_ fun q _ => hx q.1 q.2
    exact (((continuousOn_const.sub h1).smul hW).add (h1.smul hbc)).add
      (((h1.mul (continuousOn_const.sub h1)).mul (hW.sub hbc).norm).smul h2)
  have hlim {t : I} {p : M} (hp : p ∈ (S ∪ ⋃ j, e j '' (closedBall 0 1 ×ˢ {0})) \ P)
      {l : Filter M} (hl : l ≤ 𝓝 p) (hlU : ∀ᶠ q in l, q ∈ U) {v : E}
      (hv : Tendsto (bent N W) (𝓝 t ×ˢ l) (𝓝 v)) : Tendsto x (𝓝 t ×ˢ l) (𝓝 v) := by
    refine (tendsto_detour (w := W) (a := fun q => a q.2) (r := fun q => ρ q.2) (C := C) ?_ hv
      (fun q => hC _) (fun q => hρ _) ?_).congr fun q => (hx q.1 q.2).symm
    · filter_upwards [tendsto_snd.eventually hlU] with q hq
      exact (hW1 q.1 q.2 hq).le
    · have h1 := (hρc.continuousAt (hP.isClosed.isOpen_compl.mem_nhds hp.2)).tendsto
      rw [hρ1 p hp] at h1
      exact (h1.mono_left hl).comp tendsto_snd
  refine ⟨fun q => ‖x q‖⁻¹ • x q, ?_, fun t q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hxc.norm.inv₀ fun q hq => norm_ne_zero_iff.2 (hx0 hq.2)).smul hxc
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx0 hq))]
  · intro t ht q hq
    have h1 : x (t, q) = W (t, q) := by
      rw [hx]
      rcases ht with rfl | rfl
      · rw [bent_zero, detour_self]
      · rw [bent_one, detour_self]
    simp only [h1, hW1 t q hq, inv_one, one_smul]
  · intro t p hp
    have h1 : Tendsto x (𝓝 t ×ˢ 𝓝[U] p) (𝓝 (N (t, p))) :=
      hlim ⟨Or.inl hp.1, hp.2⟩ nhdsWithin_le_nhds eventually_mem_nhdsWithin (hbS' p hp t)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    have h2 := (h1.norm.inv₀ (norm_ne_zero_iff.2 fun h => ?_)).smul h1
    · rwa [(hNS t p hp.1).1, inv_one, one_smul] at h2
    · have := (hNS t p hp.1).1
      rw [h, norm_zero] at this
      exact zero_ne_one this
  · intro t j z hz ε hε
    obtain ⟨v, hv, h1⟩ := hbD j z hz ε hε t
    have h2 := hlim ⟨Or.inr (mem_iUnion.2 ⟨j, hmem hz.le⟩), fun h => hz.ne
      ((hrim j z hz.le).1 (hPS h))⟩ nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun q hq => hq.1) hv
    have h3 : v ≠ 0 := by
      rintro rfl
      simp at h1
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · have h4 : {q : I × M | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2} =
          univ ×ˢ {q | q ∈ U ∧ 0 < ε * ((e j).symm q).2} := by
        rw [univ_prod]
        rfl
      rw [h4, nhdsWithin_prod_eq, nhdsWithin_univ]
      exact (h2.norm.inv₀ (norm_ne_zero_iff.2 h3)).smul h2
    · rw [map_smul, smul_eq_mul, mul_left_comm]
      exact mul_pos (inv_pos.2 (norm_pos_iff.2 h3)) h1
  · intro j c hc
    obtain ⟨α, hα, h1⟩ := hab j
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (e j (u j, 0)))
    obtain ⟨d, hd0, hdc, hdα⟩ : ∃ d > 0, 4 * d ≤ c ∧ d * (2 + C) ≤ α / 4 := by
      refine ⟨min (c / 4) (α / 4 / (2 + C)), by positivity, ?_, ?_⟩
      · linarith [min_le_left (c / 4) (α / 4 / (2 + C))]
      · exact (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have h2 : ∀ᶠ q in 𝓝 (e j (u j, 0)), ∀ t, |ξ j q (N (t, q))| < d / 4 := by
      refine eventually_forall_time (Q := fun q => |ξ j q.2 (N q)| < d / 4) fun t => ?_
      have h3 : Tendsto (fun q : I × M => ξ j q.2 (N q)) (𝓝 t ×ˢ 𝓝 (e j (u j, 0)))
          (𝓝 (ξ j (e j (u j, 0)) (N (t, e j (u j, 0))))) := by
        rw [← nhds_prod_eq]
        exact ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
          ((((hξ j).continuousAt ((e j).open_target.mem_nhds (htarget (hu j).le))).tendsto.comp
            (continuous_snd.tendsto _)).prodMk_nhds (hN.tendsto _))
      rw [hND t j _ (hu j).le] at h3
      exact h3.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
    filter_upwards [h1, h2, hWP j (d / 4) (by positivity), hUs' (hu j).le,
      (hK j).1.mem_nhds ((hK j).2 (hmem (hu j).le))] with q h1 h2 h3 h4 h5 hq t
    obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : E →L[ℝ] ℝ,
        (∀ w, ((e j).symm q).2 * ξ j q w = |((e j).symm q).2| * φ w) ∧
        ∀ w, |φ w| = |ξ j q w| := by
      rcases (h4 hq).lt_or_gt with h | h
      · exact ⟨-ξ j q, fun w => by simp [abs_of_neg h], fun w => by simp⟩
      · exact ⟨ξ j q, fun w => by simp [abs_of_pos h], fun w => rfl⟩
    have hs : 0 < |((e j).symm q).2| := abs_pos.2 (h4 hq)
    have hle {c : ℝ} {w : E} :
        c * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q w ↔ c ≤ φ w := by
      rw [hφ, mul_comm, mul_le_mul_iff_right₀ hs]
    have hpos {w : E} : 0 < ((e j).symm q).2 * ξ j q w ↔ 0 < φ w := by
      rw [hφ, mul_pos_iff_of_pos_left hs]
    have hφW (t : I) : -(d / 4) ≤ φ (W (t, q)) := hle.1 (h3 hq t)
    rw [hle, map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.2 (hx0 hq)), hx]
    by_cases h : q ∈ interior A
    · have h6 := interior_subset h
      rw [hA] at h6
      rcases h6 hq with h6 | ⟨i, hi, h6⟩
      · have hφb : -d ≤ φ (bent N W (t, q)) := by
          have hφN (t : I) : |φ (N (t, q))| ≤ d / 4 := (hφ' _).trans_le (h2 t).le
          simp only [bent, map_add, map_sub, map_smul, smul_eq_mul]
          nlinarith [hφW 0, hφW 1, abs_le.1 (hφN t), abs_le.1 (hφN 0), abs_le.1 (hφN 1), t.2.1,
            t.2.2]
        have h7 := le_detour (hρ q) (hW1 t q hq) (h6 t).2.2 hα (by linarith [hφW t]) hφb
          (hle.1 h1) (hC q) hd0.le hdα
        refine le_trans ?_ h7
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      · obtain rfl : i = j := by
          by_contra hij
          exact disjoint_left.1 (hKK hij) hi h5
        have h7 := detour_pos (hρ q) (hpos.1 (h6 t).1) (hpos.1 (h6 t).2)
          (hα.le.trans (hle.1 h1))
        refine le_trans ?_ h7.le
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    · rw [hρ0 q h, detour_zero, hW1 t q hq, mul_one]
      linarith [hφW t]
  · intro p hp hpb
    filter_upwards [hP0 p hp hpb] with q h1 hq t
    have h2 : bent N W (t, q) = W (0, q) := by
      simp only [bent, (h1 t).1, (h1 1).1, (h1 1).2 hq]
      module
    have h3 : x (t, q) = W (0, q) := by
      rw [hx, h2, (h1 t).2 hq, detour_self]
    simp only [h3, hW1 0 q hq, inv_one, one_smul]

/-- **A path of vector fields bent towards the normals.** The fields `V` without zeros point away
from the surface `S` and from the discs; at both ends their directions tend at the surface to `N`,
and have limits at both sides of the discs. They are changed such that they do so at all times. -/
theorem exists_bent_fields [TopologicalSpace.MetrizableSpace M] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, closedBall 0 1 ×ˢ {0} ⊆ (e j).source)
    (hd : Pairwise fun i j =>
      Disjoint (e i '' (closedBall 0 1 ×ˢ {0})) (e j '' (closedBall 0 1 ×ˢ {0})))
    {U S P : Set M} (hS : IsClosed S) (hUS : Disjoint U S)
    (hUs : ∀ j, ∀ᶠ q in 𝓝ˢ (e j '' (closedBall 0 1 ×ˢ {0})), q ∈ U → ((e j).symm q).2 ≠ 0)
    (hrim : ∀ j z, ‖z‖ ≤ 1 → (e j (z, 0) ∈ S ↔ ‖z‖ = 1))
    {u : Fin g → ℂ} (hu : ∀ j, ‖u j‖ = 1) (hP : P.Finite) (hPS : P ⊆ S)
    {η : M → E →L[ℝ] ℝ} (hη : Continuous η) {ξ : Fin g → M → E →L[ℝ] ℝ}
    (hξ : ∀ j, ContinuousOn (ξ j) (e j).target) (hξ0 : ∀ j z, ‖z‖ ≤ 1 → ξ j (e j (z, 0)) ≠ 0)
    {V N : I × M → E} (hV : ContinuousOn V (univ ×ˢ U)) (hV0 : ∀ t, ∀ q ∈ U, V (t, q) ≠ 0)
    (hVS : ∀ p ∈ S \ P, ∃ c > 0, ∀ᶠ q in 𝓝 p, q ∈ U → ∀ t, c * ‖V (t, q)‖ ≤ η q (V (t, q)))
    (hVD : ∀ j z, ‖z‖ < 1 → ∃ c > 0, ∀ᶠ q in 𝓝 (e j (z, 0)), q ∈ U → ∀ t,
      c * |((e j).symm q).2| * ‖V (t, q)‖ ≤ ((e j).symm q).2 * ξ j q (V (t, q)))
    (hVP : ∀ j, ∀ c > 0, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t,
      -c * |((e j).symm q).2| * ‖V (t, q)‖ ≤ ((e j).symm q).2 * ξ j q (V (t, q)))
    (hN : Continuous N) (hNS : ∀ t, ∀ p ∈ S, ‖N (t, p)‖ = 1 ∧ 0 < η p (N (t, p)))
    (hND : ∀ t j z, ‖z‖ ≤ 1 → ξ j (e j (z, 0)) (N (t, e j (z, 0))) = 0)
    (h01S : ∀ t, t = 0 ∨ t = 1 → ∀ p ∈ S \ P,
      Tendsto (fun q => ‖V (t, q)‖⁻¹ • V (t, q)) (𝓝[U] p) (𝓝 (N (t, p))))
    (h01D : ∀ t, t = 0 ∨ t = 1 → ∀ j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto (fun q => ‖V (t, q)‖⁻¹ • V (t, q)) (𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}]
        (e j (z, 0))) (𝓝 v))
    (hP0 : ∀ p ∈ P, (∀ j, p ≠ e j (u j, 0)) → ∀ᶠ q in 𝓝 p, ∀ t, N (t, q) = N (0, q) ∧
      (q ∈ U → ∃ c : ℝ, 0 < c ∧ V (t, q) = c • V (0, q))) :
    ∃ V' : I × M → E, ContinuousOn V' (univ ×ˢ U) ∧ (∀ t, ∀ q ∈ U, ‖V' (t, q)‖ = 1) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ q ∈ U, V' (t, q) = ‖V (t, q)‖⁻¹ • V (t, q)) ∧
      (∀ t, ∀ p ∈ S \ P, Tendsto V' (𝓝[univ ×ˢ U] (t, p)) (𝓝 (N (t, p)))) ∧
      (∀ t j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
        Tendsto V' (𝓝[{q | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2}] (t, e j (z, 0))) (𝓝 v) ∧
          0 < ε * ξ j (e j (z, 0)) v) ∧
      (∀ j, ∀ c > 0, ∀ᶠ q in 𝓝 (e j (u j, 0)), q ∈ U → ∀ t,
        -c * |((e j).symm q).2| ≤ ((e j).symm q).2 * ξ j q (V' (t, q))) ∧
      ∀ p ∈ P, (∀ j, p ≠ e j (u j, 0)) → ∀ᶠ q in 𝓝 p, q ∈ U → ∀ t,
        ∃ c : ℝ, 0 < c ∧ V' (t, q) = c • V (0, q) := by
  have hn {t : I} {q : M} (hq : q ∈ U) : 0 < ‖V (t, q)‖ := norm_pos_iff.2 (hV0 t q hq)
  have hle {φ : E →L[ℝ] ℝ} {c r : ℝ} {t : I} {q : M} (hq : q ∈ U)
      (h : c * ‖V (t, q)‖ ≤ r * φ (V (t, q))) : c ≤ r * φ (‖V (t, q)‖⁻¹ • V (t, q)) := by
    rwa [map_smul, smul_eq_mul, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ (hn hq)]
  obtain ⟨V', h1, h2, h3, h4, h5, h6, h7⟩ := exists_bent_unit_fields he hd hS hUS hUs hrim hu hP hPS
    hη hξ hξ0 (W := fun q => ‖V q‖⁻¹ • V q)
    ((hV.norm.inv₀ fun q hq => (hn hq.2).ne').smul hV)
    (fun t q hq => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn hq).ne'])
    (fun p hp => by
      obtain ⟨c, hc, h⟩ := hVS p hp
      filter_upwards [h] with q h hq t
      rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.2 (hn hq)) ((mul_pos hc (hn hq)).trans_le (h hq t)))
    (fun j z hz => by
      obtain ⟨c, hc, h⟩ := hVD j z hz
      exact ⟨c, hc, h.mono fun q h hq t => hle hq (h hq t)⟩)
    (fun j c hc => (hVP j c hc).mono fun q h hq t => hle hq (h hq t)) hN hNS hND h01S h01D
    (fun p hp hpb => (hP0 p hp hpb).mono fun q h t => ⟨(h t).1, fun hq => by
      obtain ⟨c, hc, h⟩ := (h t).2 hq
      simp only [h, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
      rw [mul_inv_rev, inv_mul_cancel_right₀ hc.ne']⟩)
  exact ⟨V', h1, h2, h3, h4, h5, h6, fun p hp hpb => (h7 p hp hpb).mono fun q h hq t =>
    ⟨_, inv_pos.2 (hn hq), h hq t⟩⟩

end FurtherProofs.KuperbergFramed
