/-
The Killing product of two translates of a solution with a cyclic group of poles.
-/
import Canon.Lemmas.Lie.SpectralYangBaxter.Degenerate
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Killing product of two translates

Let the poles of `G` be the zeros of a degenerate sine `h`.  The invariant
`τ x = κ (G x η, G (x + y) ζ)` depends algebraically on `h x` and `h (x + y)` through an equation
with constant leading coefficient, so it is bounded near infinity, and Liouville's theorem shows
that `τ x - c (h'/h x - h'/h (x + y)) κ (η, G y ζ)` does not depend on `x`.

## Main results

* `exists_differentiable_extension`: removing removable singularities.
* `LieAlgebra.IsSolutionOn.exists_killingForm_translate_eq`: the Killing product of translates.
-/

noncomputable section

open Module Filter Topology Set

/-- A map with only removable singularities has an entire extension. -/
theorem exists_differentiable_extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} (hf : ∀ p, ∃ H : ℂ → E, AnalyticAt ℂ H p ∧ f =ᶠ[𝓝[≠] p] H) :
    ∃ e : ℂ → E, Differentiable ℂ e ∧ (∀ p, e =ᶠ[𝓝[≠] p] f) ∧
      ∀ p, ContinuousAt f p → e p = f p := by
  refine ⟨fun p => limUnder (𝓝[≠] p) f, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
  all_goals obtain ⟨H, hH, he⟩ := hf p
  · refine (hH.congr ?_).differentiableAt
    filter_upwards [hH.eventually_analyticAt, eventually_nhdsWithin_iff.1
      (eventually_eventually_nhdsWithin.2 he)] with q hq hq'
    refine (Tendsto.limUnder_eq ?_).symm
    by_cases hqp : q = p
    · subst hqp
      exact (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he.symm
    · have hqq : f =ᶠ[𝓝 q] H := by
        have := hq' hqp
        rwa [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hqp)] at this
      exact (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (hqq.filter_mono nhdsWithin_le_nhds).symm
  · filter_upwards [eventually_eventually_nhdsWithin.2 he,
      eventually_nhdsWithin_of_eventually_nhds hH.eventually_analyticAt, self_mem_nhdsWithin]
      with q hq hqa hqp
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hqp)] at hq
    have hqq : f =ᶠ[𝓝 q] H := hq
    exact (Tendsto.limUnder_eq ((hqa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hqq.filter_mono nhdsWithin_le_nhds).symm)).trans hqq.eq_of_nhds.symm
  · exact Tendsto.limUnder_eq (hp.tendsto.mono_left nhdsWithin_le_nhds)

/-- The principal factor of the degenerate sine. -/
theorem exists_degenerateSine_eq_mul (k : ℂ) :
    ∃ ρ : ℂ → ℂ, AnalyticAt ℂ ρ 0 ∧ ρ 0 = 1 ∧ ∀ t, degenerateSine k t = t * ρ t := by
  obtain ⟨p, hp⟩ := (differentiable_degenerateSine k).analyticAt 0
  refine ⟨dslope (degenerateSine k) 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, ?_, fun t => ?_⟩
  · rw [dslope_same, (hasDerivAt_degenerateSine k 0).deriv]
    simp [degenerateCosine]
  · have := sub_smul_dslope (degenerateSine k) 0 t
    simpa [eq_comm] using this

/-- `h'^(n mod 2) / h ^ n`: the functions with a pole of order exactly `n` at the origin. -/
def degeneratePower (k : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  degenerateCosine k z ^ (n % 2) / degenerateSine k z ^ n

theorem analyticAt_degeneratePower {k z : ℂ} (n : ℕ) (hz : degenerateSine k z ≠ 0) :
    AnalyticAt ℂ (degeneratePower k n) z :=
  (((differentiable_degenerateCosine k).analyticAt z).pow _).div
    (((differentiable_degenerateSine k).analyticAt z).pow _) (pow_ne_zero _ hz)

/-- Near the origin the functions `degeneratePower` have poles of distinct orders. -/
theorem exists_degeneratePower_eq (k : ℂ) (n : ℕ) : ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = 1 ∧
    ∀ t, degeneratePower k n t = (t ^ n)⁻¹ * F t := by
  obtain ⟨ρ, hρ, hρ0, hsρ⟩ := exists_degenerateSine_eq_mul k
  refine ⟨fun t => degenerateCosine k t ^ (n % 2) / ρ t ^ n,
    (((differentiable_degenerateCosine k).analyticAt 0).pow _).div (hρ.pow n) (by simp [hρ0]),
    by simp [hρ0, degenerateCosine], fun t => ?_⟩
  rw [degeneratePower, hsρ, mul_pow, div_mul_eq_div_div_swap, div_eq_mul_inv, mul_comm]

/-- A combination of these functions without a pole at the origin is a constant. -/
theorem eq_zero_of_sum_degeneratePower {k : ℂ} {I : Finset ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0)
    (h : (fun t => ∑ n ∈ I, a n * degeneratePower k n t) =ᶠ[𝓝[≠] (0 : ℂ)] f) :
    ∀ n ∈ I, n ≠ 0 → a n = 0 := by
  by_contra! hne
  obtain ⟨n, hn, hn0, han⟩ := hne
  classical
  set J := I.filter fun j => a j ≠ 0
  obtain ⟨m, hm, hmax⟩ := J.exists_maximal (⟨n, Finset.mem_filter.2 ⟨hn, han⟩⟩ : J.Nonempty)
  have hle : ∀ j ∈ J, j ≤ m := fun j hj => (le_total j m).elim id fun hmj => hmax hj hmj
  choose F hF hF0 hFe using exists_degeneratePower_eq k
  set Z : ℂ → ℂ := fun t => (∑ j ∈ J, a j * (t ^ (m - j) * F j t)) - t ^ m * f t with hZ
  have hZan : AnalyticAt ℂ Z 0 :=
    (Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul ((analyticAt_id.pow _).mul (hF j))).sub ((analyticAt_id.pow _).mul hf)
  have hZ0 : Z 0 = 0 := by
    refine tendsto_nhds_unique (l := 𝓝[≠] (0 : ℂ))
      (hZan.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    have hsub : ∑ j ∈ J, a j * degeneratePower k j t = ∑ j ∈ I, a j * degeneratePower k j t :=
      Finset.sum_filter_of_ne fun j _ hj haj => hj (by simp [haj])
    simp only [hZ]
    rw [← ht, ← hsub, Finset.mul_sum, ← Finset.sum_sub_distrib, eq_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hFe, pow_sub₀ _ (show t ≠ 0 from ht0) (hle j hj)]
    ring
  have hm0 : m ≠ 0 := fun h0 =>
    hn0 (by have := hle n (Finset.mem_filter.2 ⟨hn, han⟩); omega)
  simp only [hZ, zero_pow hm0, zero_mul, sub_zero] at hZ0
  rw [Finset.sum_eq_single m (fun j hj hjm => by
    have := hle j hj
    rw [zero_pow (by omega), zero_mul, mul_zero]) (fun h' => absurd hm h'), Nat.sub_self, pow_zero,
    one_mul, hF0, mul_one] at hZ0
  exact (Finset.mem_filter.1 hm).2 hZ0

/-- These functions are bounded near infinity. -/
theorem exists_eventually_norm_degeneratePower_le (k : ℂ) (n : ℕ) :
    ∃ C, ∀ᶠ z in degenerateAtInfinity k, ‖degeneratePower k n z‖ ≤ C := by
  refine ⟨(1 + ‖k‖) ^ (n % 2), ?_⟩
  filter_upwards [eventually_norm_degenerateCosine_le k,
    (tendsto_norm_degenerateSine k).eventually_ge_atTop 1] with z hz hz1
  rw [degeneratePower, norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
  calc ‖degenerateCosine k z‖ ^ (n % 2) ≤ ((1 + ‖k‖) * ‖degenerateSine k z‖) ^ (n % 2) :=
        pow_le_pow_left₀ (norm_nonneg _) hz _
    _ ≤ (1 + ‖k‖) ^ (n % 2) * ‖degenerateSine k z‖ ^ n := by
        rw [mul_pow]
        gcongr
        exact Nat.mod_le n 2

/-- A quantity with a bounded nonconstant polynomial value is bounded. -/
theorem exists_eventually_norm_le_of_eval {α : Type*} {l : Filter α} {u : α → ℂ}
    {P : Polynomial ℂ} (hP : 0 < P.degree) {C : ℝ} (h : ∀ᶠ z in l, ‖P.eval (u z)‖ ≤ C) :
    ∃ T, ∀ᶠ z in l, ‖u z‖ ≤ T := by
  have ht := P.tendsto_norm_atTop hP (tendsto_norm_cocompact_atTop (E := ℂ))
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 (ht.eventually_gt_atTop C)
  obtain ⟨T, hT⟩ := hK.isBounded.exists_norm_le
  exact ⟨T, h.mono fun z hz => hT _ (by_contra fun hzK => (hKsub hzK).not_ge hz)⟩

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The Killing form as a continuous bilinear map. -/
def killingCLM : g →L[ℂ] g →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (g →L[ℂ] ℂ)).toLinearMap ∘ₗ
      killingForm ℂ g)

omit [IsSimple ℂ g] in
@[simp]
theorem killingCLM_apply (x y : g) : killingCLM x y = killingForm ℂ g x y := rfl

variable {G : ℂ → g →L[ℂ] g}

/-- The poles of `G` are the zeros of the degenerate sine `h`, and the shifts of `h⁻²` and
`h' h⁻³` agree with invariants. -/
structure HasDegenerateSine (G : ℂ → g →L[ℂ] g) (k : ℂ) : Prop where
  analyticAt_iff : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0
  invariant : ∀ (S : Finset ℂ), ∀ s ∈ S,
    (∃ τ ∈ invariants G S,
      EqOn τ (fun z => (degenerateSine k (z + s) ^ 2)⁻¹) (regularSet G S)) ∧
    ∃ τ ∈ invariants G S,
      EqOn τ (fun z => degenerateCosine k (z + s) / degenerateSine k (z + s) ^ 3) (regularSet G S)

namespace IsSolutionOn

variable {k : ℂ}

omit [IsSimple ℂ g] in
theorem exists_mem_invariants_degeneratePower (hk : HasDegenerateSine G k) {S : Finset ℂ} {s : ℂ}
    (hs : s ∈ S) {n : ℕ} (hn : n ≠ 1) :
    ∃ τ ∈ invariants G S, EqOn τ (fun z => degeneratePower k n (z + s)) (regularSet G S) := by
  obtain ⟨⟨u, hu, hue⟩, v, hv, hve⟩ := hk.invariant S s hs
  rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
  · refine ⟨u ^ j, pow_mem hu j, fun z hz => ?_⟩
    simp [hue hz, degeneratePower, pow_mul]
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    refine ⟨v * u ^ i, mul_mem hv (pow_mem hu i), fun z hz => ?_⟩
    simp [hue hz, hve hz, degeneratePower, ← pow_mul, div_eq_mul_inv, mul_assoc, ← mul_inv,
      ← pow_add]
    left
    ring_nf

/-- A value of a shifted solution has a simple pole at the negated shift. -/
theorem hasPoleAtMost_apply_add (h : IsSolutionOn G univ) (s : ℂ) (v : g) :
    HasPoleAtMost 1 (fun z => G (z + s) v) (-s) := by
  obtain ⟨c, F, -, hF, -, hR⟩ := h.exists_residue
  refine ⟨fun z => F (z + s) v, analyticAt_apply
    (hF.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)) analyticAt_const, ?_⟩
  have ht : Tendsto (fun z => z + s) (𝓝[≠] (-s)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_add_const s).tendsto' (-s) 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [eq_neg_iff_add_eq_zero] using hz
  filter_upwards [ht.eventually hR] with z hz
  simp [hz]

/-- **The mixed invariant is bounded near infinity.** -/
theorem exists_eventually_norm_killingForm_le (h : IsSolutionOn G univ) (hk : HasDegenerateSine G k)
    {y : ℂ} (hy : AnalyticAt ℂ G y) (η ζ : g) :
    ∃ C, ∀ᶠ x in degenerateAtInfinity k, ‖killingForm ℂ g (G x η) (G (x + y) ζ)‖ ≤ C := by
  classical
  set S : Finset ℂ := {0, y} with hSdef
  have hsy : degenerateSine k y ≠ 0 := (hk.analyticAt_iff y).1 hy
  have hy0 : y ≠ 0 := fun e => hsy (by simp [e])
  have hny : AnalyticAt ℂ G (-y) := (hk.analyticAt_iff _).2 (by simpa [degenerateSine_neg])
  have hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → AnalyticAt ℂ G (t - s) := by simp [hSdef, hy, hny]
  obtain ⟨c₀, hc₀⟩ := h.exists_dependence (by simp [hSdef]) hS
  set K := 2 * c₀ + 2 with hK
  set I₀ : Finset ℕ := (Finset.range (2 * K + 1)).erase 1 with hI₀
  set I₁ : Finset ℕ := Finset.Icc 2 (2 * K) with hI₁
  have hS0 : (0 : ℂ) ∈ S := by simp [hSdef]
  have hSy : y ∈ S := by simp [hSdef]
  choose p₀ hp₀ hp₀e using fun n : I₀ =>
    exists_mem_invariants_degeneratePower hk hS0 (Finset.ne_of_mem_erase n.2)
  choose p₁ hp₁ hp₁e using fun n : I₁ =>
    exists_mem_invariants_degeneratePower hk hSy
      (show (n : ℕ) ≠ 1 by have := (Finset.mem_Icc.1 n.2).1; omega)
  set τ : ℂ → ℂ := fun x => killingForm ℂ g (G (x + 0) η) (G (x + y) ζ) with hτ
  have hτmem : τ ∈ invariants G S :=
    killingForm_mem_invariants (derivApply_mem (i := 0) η hS0) (derivApply_mem (i := 0) ζ hSy)
  let T : Fin K ⊕ (I₀ ⊕ I₁) → ℂ → ℂ :=
    Sum.elim (fun b => τ ^ ((b : ℕ) + 1)) (Sum.elim p₀ p₁)
  have hTmem : ∀ j, T j ∈ invariants G S := by
    rintro (b | n | n)
    exacts [pow_mem hτmem _, hp₀ n, hp₁ n]
  have hτpole : ∀ s ∈ S, HasPoleAtMost 1 τ (-s) := by
    intro s hs
    obtain ⟨s', hs', hother, hsw⟩ :
        ∃ s', s' ∈ S ∧ (s' ≠ s) ∧ (s = 0 ∧ s' = y ∨ s = y ∧ s' = 0) := by
      simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact ⟨y, hSy, hy0, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨0, hS0, hy0.symm, Or.inr ⟨rfl, rfl⟩⟩
    have han : AnalyticAt ℂ G (-s + s') := by
      simpa [sub_eq_neg_add] using hS s hs s' hs' hother.symm
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨H, hH, he⟩ := h.hasPoleAtMost_apply_add 0 η
      refine ⟨fun x => killingCLM (H x) (G (x + s') ζ),
        (killingCLM.analyticAt_bilinear (H (-0), G (-0 + s') ζ)).comp₂ hH
          (analyticAt_apply (han.comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
            analyticAt_const), ?_⟩
      filter_upwards [he] with x hx
      simp only [hτ, hx, map_smul, LinearMap.smul_apply, killingCLM_apply]
    · obtain ⟨H, hH, he⟩ := h.hasPoleAtMost_apply_add s ζ
      refine ⟨fun x => killingCLM (G (x + 0) η) (H x),
        (killingCLM.analyticAt_bilinear (G (-s + 0) η, H (-s))).comp₂
          (analyticAt_apply (han.comp_of_eq (analyticAt_id.add analyticAt_const) rfl)
            analyticAt_const) hH, ?_⟩
      filter_upwards [he] with x hx
      simp only [hτ, hx, map_smul, killingCLM_apply]
  have hppole : ∀ (n : ℕ) (r : ℂ), r ∈ S → ∀ s ∈ S, n ≤ 2 * K →
      HasPoleAtMost (2 * K) (fun z => degeneratePower k n (z + r)) (-s) := by
    intro n r hr s hs hn
    rcases eq_or_ne r s with rfl | hne
    · obtain ⟨F, hF, -, hFe⟩ := exists_degeneratePower_eq k n
      refine HasPoleAtMost.mono ⟨fun z => F (z + r),
        hF.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp),
        Eventually.of_forall fun z => ?_⟩ hn
      simp [hFe]
    · refine (HasPoleAtMost.of_analyticAt ?_).mono (Nat.zero_le _)
      exact (analyticAt_degeneratePower n ((hk.analyticAt_iff _).1
        (by simpa [sub_eq_neg_add] using hS s hs r hr hne.symm))).comp_of_eq
          (analyticAt_id.add analyticAt_const) rfl
  have hTpole : ∀ j, ∀ s ∈ S, HasPoleAtMost (2 * K) (T j) (-s) := by
    rintro (b | n | n) s hs
    · have : ∀ j : ℕ, HasPoleAtMost j (τ ^ j) (-s) := fun j => by
        induction j with
        | zero => simpa [Pi.one_def] using HasPoleAtMost.of_analyticAt analyticAt_const
        | succ j ih => rw [pow_succ]; exact ih.smul (hτpole s hs)
      exact (this _).mono (by omega)
    · exact (hppole n 0 hS0 s hs (by
        have := Finset.mem_range.1 (Finset.mem_of_mem_erase n.2); omega)).congr
          ((h.eventually_mem_regularSet (-s)).mono fun z hz => (hp₀e n hz).symm)
    · exact (hppole n y hSy s hs (Finset.mem_Icc.1 n.2).2).congr
          ((h.eventually_mem_regularSet (-s)).mono fun z hz => (hp₁e n hz).symm)
  have hcard : S.card * (2 * K + c₀) < Fintype.card (Fin K ⊕ (I₀ ⊕ I₁)) := by
    have h2 : S.card ≤ 2 := Finset.card_le_two
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hI₀, hI₁,
      Finset.card_erase_of_mem (Finset.mem_range.2 (by omega : 1 < 2 * K + 1)), Finset.card_range,
      Nat.card_Icc]
    calc S.card * (2 * K + c₀) ≤ 2 * (2 * K + c₀) := Nat.mul_le_mul_right _ h2
      _ < _ := by omega
  obtain ⟨a, ha, hrel⟩ := hc₀ (2 * K) T hTmem hTpole hcard
  set a₀ : ℕ → ℂ := fun n => if hn : n ∈ I₀ then a (Sum.inr (Sum.inl ⟨n, hn⟩)) else 0 with ha₀
  set a₁ : ℕ → ℂ := fun n => if hn : n ∈ I₁ then a (Sum.inr (Sum.inr ⟨n, hn⟩)) else 0 with ha₁
  have hrel' : ∀ z ∈ regularSet G S, (∑ b : Fin K, a (Sum.inl b) * τ z ^ ((b : ℕ) + 1)) +
      ((∑ n ∈ I₀, a₀ n * degeneratePower k n z) +
        ∑ n ∈ I₁, a₁ n * degeneratePower k n (z + y)) = 0 := fun z hz => by
    rw [← hrel z hz, Fintype.sum_sum_type, Fintype.sum_sum_type, ← Finset.sum_coe_sort I₀,
      ← Finset.sum_coe_sort I₁]
    simp [T, ha₀, ha₁, hp₀e _ hz, hp₁e _ hz]
  have hlead : ∃ b : Fin K, a (Sum.inl b) ≠ 0 := by
    by_contra! hb
    have han₁ : AnalyticAt ℂ (fun z => -∑ n ∈ I₁, a₁ n * degeneratePower k n (z + y)) 0 :=
      (Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul
        ((analyticAt_degeneratePower n hsy).comp_of_eq (analyticAt_id.add analyticAt_const)
          (by simp))).neg
    have h0 := eq_zero_of_sum_degeneratePower (k := k) (I := I₀) (a := a₀) han₁ (by
      filter_upwards [h.eventually_mem_regularSet (S := S) 0] with z hz
      have := hrel' z hz
      simp only [hb, zero_mul, Finset.sum_const_zero, zero_add] at this
      exact eq_neg_of_add_eq_zero_left this)
    have han₀ : AnalyticAt ℂ (fun z => -∑ n ∈ I₀, a₀ n * degeneratePower k n (z - y)) 0 :=
      (Finset.analyticAt_fun_sum _ fun n _ => analyticAt_const.mul
        ((analyticAt_degeneratePower n ((hk.analyticAt_iff _).1 hny)).comp_of_eq
          (analyticAt_id.sub analyticAt_const) (by simp))).neg
    have ht : Tendsto (fun z => z - y) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (-y)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_sub_right y).tendsto' 0 (-y) (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa [sub_eq_iff_eq_add] using hz
    have h1 := eq_zero_of_sum_degeneratePower (k := k) (I := I₁) (a := a₁) han₀ (by
      filter_upwards [ht.eventually (h.eventually_mem_regularSet (S := S) (-y))] with z hz
      have := hrel' _ hz
      simp only [hb, zero_mul, Finset.sum_const_zero, zero_add, sub_add_cancel] at this
      exact eq_neg_of_add_eq_zero_right this)
    refine ha (funext ?_)
    rintro (b | ⟨n, hn⟩ | ⟨n, hn⟩)
    · exact hb b
    · by_cases hn0 : n = 0
      · subst hn0
        obtain ⟨z, hz⟩ := (h.eventually_mem_regularSet (S := S) 0).exists
        have := hrel' z hz
        rw [Finset.sum_eq_single 0 (fun j hj hj0 => by rw [h0 j hj hj0, zero_mul])
          (fun h' => absurd hn h'), Finset.sum_eq_zero (s := I₁) (fun j hj => by
            rw [h1 j hj (by have := (Finset.mem_Icc.1 hj).1; omega), zero_mul])] at this
        simpa [hb, degeneratePower, ha₀, hn] using this
      · simpa [ha₀, hn] using h0 n hn hn0
    · simpa [ha₁, hn] using h1 n hn (by have := (Finset.mem_Icc.1 hn).1; omega)
  -- the polynomial satisfied by the invariant
  choose B₀ hB₀ using exists_eventually_norm_degeneratePower_le k
  set P : Polynomial ℂ := ∑ b : Fin K, Polynomial.monomial ((b : ℕ) + 1) (a (Sum.inl b)) with hP
  have hdeg : 0 < P.degree := by
    obtain ⟨b, hb⟩ := hlead
    have hcoef : P.coeff ((b : ℕ) + 1) = a (Sum.inl b) := by
      simp [hP, Polynomial.coeff_monomial, Fin.val_inj]
    exact (WithBot.coe_lt_coe.2 (Nat.succ_pos _)).trans_le
      (Polynomial.le_degree_of_ne_zero (hcoef ▸ hb))
  have hreg : ∀ᶠ x in degenerateAtInfinity k, x ∈ regularSet G S := by
    filter_upwards [eventually_degenerateSine_ne_zero k,
      (tendsto_add_degenerateAtInfinity k y).eventually (eventually_degenerateSine_ne_zero k)]
      with x hx hxy
    simp [regularSet, hSdef, hk.analyticAt_iff, hx, hxy]
  obtain ⟨C, hC⟩ := exists_eventually_norm_le_of_eval (u := τ) hdeg
    (C := (∑ n ∈ I₀, ‖a₀ n‖ * B₀ n) + ∑ n ∈ I₁, ‖a₁ n‖ * B₀ n) (by
    filter_upwards [hreg, (eventually_all_finset I₀).2 fun n _ => hB₀ n,
      (tendsto_add_degenerateAtInfinity k y).eventually
        ((eventually_all_finset I₁).2 fun n _ => hB₀ n)] with x hx h0 h1
    have := eq_neg_of_add_eq_zero_left (hrel' x hx)
    rw [show P.eval (τ x) = ∑ b : Fin K, a (Sum.inl b) * τ x ^ ((b : ℕ) + 1) by
      simp [hP, Polynomial.eval_finsetSum], this, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_) <;> rw [norm_mul]
    · exact mul_le_mul_of_nonneg_left (h0 n hn) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (h1 n hn) (norm_nonneg _))
  exact ⟨C, hC.mono fun x hx => by simpa [hτ] using hx⟩

/-- Zeros of the degenerate sine are quasi-periods under which the product of translates and
the logarithmic derivative of the sine are invariant. -/
theorem killingForm_add_zero_degenerateSine (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ)
    (hk : HasDegenerateSine G k) {p : ℂ} (hp : degenerateSine k p = 0) (x y : ℂ) (η ζ : g) :
    killingForm ℂ g (G (x + p) η) (G (x + p + y) ζ) = killingForm ℂ g (G x η) (G (x + y) ζ) ∧
      degenerateCosine k (x + p) / degenerateSine k (x + p) =
        degenerateCosine k x / degenerateSine k x := by
  have hp' : p ∈ quasiPeriods G :=
    (h.mem_quasiPeriods_iff hN).2 fun hA => (hk.analyticAt_iff p).1 hA hp
  obtain ⟨A, hA⟩ := mem_quasiPeriods.1 hp'
  refine ⟨by rw [hA, add_right_comm x p y, hA, killingForm_of_equiv_apply], ?_⟩
  have hcp : degenerateCosine k p ≠ 0 := fun e => by
    simpa [e, hp] using degenerateCosine_sq k p
  have hcos : degenerateCosine k (x + p) = degenerateCosine k x * degenerateCosine k p := by
    have hd := ((hasDerivAt_degenerateSine k (x + p)).comp_add_const x p).unique
      ((((hasDerivAt_degenerateSine k x).mul_const (degenerateCosine k p)).add
        ((hasDerivAt_degenerateCosine k x).mul_const (degenerateSine k p))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => degenerateSine_add k z p))
    simpa [hp] using hd
  rw [hcos, degenerateSine_add, hp, mul_zero, add_zero, mul_div_mul_right _ _ hcp]

/-- **The Killing product of translates** is a constant plus a multiple of the difference of the
logarithmic derivatives of the degenerate sine. -/
theorem exists_killingForm_translate_eq (h : IsSolutionOn G univ) (hN : MeromorphicNFOn G univ)
    (hk : HasDegenerateSine G k) {c : ℂ} {F : ℂ → g →L[ℂ] g} (hF : AnalyticAt ℂ F 0)
    (hF0 : F 0 = c • ContinuousLinearMap.id ℂ g)
    (hR : ∀ᶠ t in 𝓝[≠] (0 : ℂ), G t = t⁻¹ • F t) {y : ℂ} (hy : AnalyticAt ℂ G y) (η ζ : g) :
    ∃ C : ℂ, ∀ x, AnalyticAt ℂ G x → AnalyticAt ℂ G (x + y) →
      killingForm ℂ g (G x η) (G (x + y) ζ) = C + c *
        (degenerateCosine k x / degenerateSine k x -
          degenerateCosine k (x + y) / degenerateSine k (x + y)) *
        killingForm ℂ g η (G y ζ) := by
  set L : ℂ → ℂ := fun x => degenerateCosine k x / degenerateSine k x with hL
  set q : ℂ := c * killingForm ℂ g η (G y ζ) with hq
  set f : ℂ → ℂ := fun x => killingForm ℂ g (G x η) (G (x + y) ζ) - q * (L x - L (x + y))
    with hf
  have hsy : degenerateSine k y ≠ 0 := (hk.analyticAt_iff y).1 hy
  have hny : AnalyticAt ℂ G (-y) := (hk.analyticAt_iff _).2 (by simpa [degenerateSine_neg])
  have hLan : ∀ {x : ℂ}, degenerateSine k x ≠ 0 → AnalyticAt ℂ L x := fun hx =>
    ((differentiable_degenerateCosine k).analyticAt _).div
      ((differentiable_degenerateSine k).analyticAt _) hx
  have hfan : ∀ x, AnalyticAt ℂ G x → AnalyticAt ℂ G (x + y) → AnalyticAt ℂ f x := by
    intro x hx hxy
    exact ((killingCLM.analyticAt_bilinear (G x η, G (x + y) ζ)).comp₂
      (analyticAt_apply hx analyticAt_const) (analyticAt_apply
        (hxy.comp_of_eq (analyticAt_id.add analyticAt_const) rfl) analyticAt_const)).sub
      (analyticAt_const.mul ((hLan ((hk.analyticAt_iff x).1 hx)).sub
        ((hLan ((hk.analyticAt_iff _).1 hxy)).comp_of_eq
          (analyticAt_id.add analyticAt_const) rfl)))
  have hperf : ∀ p, degenerateSine k p = 0 → ∀ x, f (x + p) = f x := fun p hp x => by
    obtain ⟨h1, h2⟩ := h.killingForm_add_zero_degenerateSine hN hk hp x y η ζ
    obtain ⟨-, h3⟩ := h.killingForm_add_zero_degenerateSine hN hk hp (x + y) y η ζ
    simp only [hf, hL]
    rw [h1, h2, add_right_comm x p y, h3]
  obtain ⟨ρ, hρ, hρ0, hsρ⟩ := exists_degenerateSine_eq_mul k
  have hcut : ∀ {Z : ℂ → ℂ}, AnalyticAt ℂ Z 0 → Z 0 = 0 →
      ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ t, t * H t = Z t := fun {Z} hZ hZ0 => by
    obtain ⟨p, hp⟩ := hZ
    exact ⟨dslope Z 0, ⟨_, hp.has_fpower_series_dslope_fslope⟩, fun t => by
      simpa [hZ0] using sub_smul_dslope Z 0 t⟩
  -- the singularities at the origin and at `-y`
  have hat0 : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ f =ᶠ[𝓝[≠] (0 : ℂ)] H := by
    obtain ⟨H, hH, hHe⟩ := hcut (Z := fun t => killingCLM (F t η) (G (t + y) ζ) -
      q * (degenerateCosine k t / ρ t - t * L (t + y)))
      (((killingCLM.analyticAt_bilinear (F 0 η, G (0 + y) ζ)).comp₂
        (analyticAt_apply hF analyticAt_const) (analyticAt_apply
          (hy.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp)) analyticAt_const)).sub
        (analyticAt_const.mul ((((differentiable_degenerateCosine k).analyticAt 0).div hρ
          (by simp [hρ0])).sub (analyticAt_id.mul ((hLan hsy).comp_of_eq
            (analyticAt_id.add analyticAt_const) (by simp))))))
      (by simp [hF0, hρ0, hq, degenerateCosine, mul_comm])
    refine ⟨H, hH, ?_⟩
    filter_upwards [hR, self_mem_nhdsWithin] with t ht ht0
    have ht0' : t ≠ 0 := ht0
    rw [eq_comm, ← mul_right_inj' ht0', hHe]
    simp only [hf, hL, hsρ t, killingCLM_apply, ht, _root_.smul_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    field_simp
  have haty : ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-y) ∧ f =ᶠ[𝓝[≠] (-y)] H := by
    have hadj : killingAdjoint (G (-y)) = -G y := h.killingAdjoint_neg (mem_univ _) (mem_univ _)
      hy hny
    obtain ⟨H, hH, hHe⟩ := hcut (Z := fun t => killingCLM (G (t - y) η) (F t ζ) -
      q * (t * L (t - y) - degenerateCosine k t / ρ t))
      (((killingCLM.analyticAt_bilinear (G (0 - y) η, F 0 ζ)).comp₂
        (analyticAt_apply (hny.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp))
          analyticAt_const) (analyticAt_apply hF analyticAt_const)).sub
        (analyticAt_const.mul ((analyticAt_id.mul ((hLan ((hk.analyticAt_iff _).1 hny)).comp_of_eq
          (analyticAt_id.sub analyticAt_const) (by simp))).sub
          (((differentiable_degenerateCosine k).analyticAt 0).div hρ (by simp [hρ0])))))
      (by
        simp only [hF0, killingCLM_apply, zero_sub, zero_mul, degenerateCosine, mul_zero,
          Complex.cosh_zero, hρ0, _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
          smul_eq_mul, hq]
        rw [← killingForm_killingAdjoint_right, hadj]
        simp)
    refine ⟨fun x => H (x + y), hH.comp_of_eq (analyticAt_id.add analyticAt_const) (by simp), ?_⟩
    have ht : Tendsto (fun z => z + y) (𝓝[≠] (-y)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_add_const y).tendsto' (-y) 0 (by simp)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simpa [eq_neg_iff_add_eq_zero] using hz
    filter_upwards [ht.eventually hR, self_mem_nhdsWithin] with x hx hxy
    have hx0 : x + y ≠ 0 := fun e => hxy (by simp [eq_neg_iff_add_eq_zero, e])
    rw [eq_comm, ← mul_right_inj' hx0, hHe]
    simp only [hf, hL, hsρ (x + y), killingCLM_apply, hx, _root_.smul_apply, map_smul,
      add_sub_cancel_right, smul_eq_mul]
    field_simp
  have hremov : ∀ p, ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ f =ᶠ[𝓝[≠] p] H := by
    have hmove : ∀ {p w : ℂ}, degenerateSine k (p - w) = 0 →
        (∃ H : ℂ → ℂ, AnalyticAt ℂ H w ∧ f =ᶠ[𝓝[≠] w] H) →
        ∃ H : ℂ → ℂ, AnalyticAt ℂ H p ∧ f =ᶠ[𝓝[≠] p] H := by
      rintro p w hpw ⟨H, hH, he⟩
      refine ⟨fun x => H (x - (p - w)),
        hH.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp), ?_⟩
      have ht : Tendsto (fun x => x - (p - w)) (𝓝[≠] p) (𝓝[≠] w) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_sub_right (p - w)).tendsto' p w (sub_sub_cancel p w)).mono_left
            nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simpa [sub_eq_iff_eq_add] using hx
      filter_upwards [ht.eventually he] with x hx
      rw [← hx, ← hperf _ hpw (x - (p - w)), sub_add_cancel]
    intro p
    by_cases hp : degenerateSine k p = 0
    · exact hmove (by simpa using hp) hat0
    by_cases hpy : degenerateSine k (p + y) = 0
    · exact hmove (by simpa using hpy) haty
    exact ⟨f, hfan p ((hk.analyticAt_iff p).2 hp) ((hk.analyticAt_iff _).2 hpy), EventuallyEq.rfl⟩
  obtain ⟨e, he, hef, heq⟩ := exists_differentiable_extension hremov
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, e x = C := by
    obtain ⟨B, hB⟩ := h.exists_eventually_norm_killingForm_le hk hy η ζ
    have hLb : ∀ᶠ x in degenerateAtInfinity k, ‖L x‖ ≤ 1 + ‖k‖ := by
      filter_upwards [eventually_norm_degenerateCosine_le k,
        eventually_degenerateSine_ne_zero k] with x hx hx0
      rw [hL, norm_div, div_le_iff₀ (norm_pos_iff.2 hx0)]
      exact hx
    refine exists_eq_const_of_bounded_degenerateAtInfinity k he (fun hk0 x => ?_)
      (C := B + ‖q‖ * ((1 + ‖k‖) + (1 + ‖k‖))) ?_
    · set P : ℂ := Real.pi * Complex.I / k with hP
      have hP0 : degenerateSine k P = 0 := by
        rw [degenerateSine, if_neg hk0, hP, mul_div_cancel₀ _ hk0, Complex.sinh_mul_I]
        simp
      have ht : Tendsto (fun z => z + P) (𝓝[≠] x) (𝓝[≠] (x + P)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_add_const P).tendsto x).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
      refine tendsto_nhds_unique (l := 𝓝[≠] x)
        ((he (x + P)).continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds))
        ((he x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr' ?_)
      filter_upwards [hef x, ht.eventually (hef (x + P))] with z hz hzP
      rw [hz, Function.comp_apply, hzP, hperf P hP0]
    · filter_upwards [hB, hLb, (tendsto_add_degenerateAtInfinity k y).eventually hLb,
        eventually_degenerateSine_ne_zero k,
        (tendsto_add_degenerateAtInfinity k y).eventually (eventually_degenerateSine_ne_zero k)]
        with x h1 h2 h3 h4 h5
      rw [heq x (hfan x ((hk.analyticAt_iff x).2 h4) ((hk.analyticAt_iff _).2 h5)).continuousAt, hf]
      refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h2 h3)) (norm_nonneg _)
  refine ⟨C, fun x hx hxy => ?_⟩
  have := (heq x (hfan x hx hxy).continuousAt).symm.trans (hC x)
  simp only [hf, hL, hq] at this
  linear_combination this

end IsSolutionOn

end LieAlgebra
