/-
Lemmas only: a flow along a field that raises a function at unit speed in a collar.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Collar flows

Let a field `W` raise a function `f` at the points of a compact set `K` where `f` is at most `c`,
and let the curves that follow `W` from an open set `O` stay in `K`.  The rescaled and cut off field
has a global flow that raises `f` by at most unit speed, by exactly unit speed from `O` as long as
`f` stays at most `c₀ < c`, and fixes the points with `f` at least `c`.

## Main results

* `FloerLinks.Detection.exists_isCollarFlow`: the flow.
* `FloerLinks.Detection.exists_collarProfile`: a profile that is constant below `b` and the
  identity from `c`.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff Manifold

namespace FloerLinks.Detection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A flow along `W` that raises `f` at unit speed from `O` up to the level `c₀`, staying in
`K`, and fixes the points from the level `c` on. -/
structure IsCollarFlow (f : E → ℝ) (W : E → E) (O K : Set E) (c₀ c : ℝ) (Θ : ℝ → E → E) :
    Prop where
  /-- The flow is smooth. -/
  contDiff : ContDiff ℝ ∞ fun p : ℝ × E => Θ p.1 p.2
  /-- It starts at the identity. -/
  zero : ∀ x, Θ 0 x = x
  /-- It is a flow. -/
  add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  /-- The points from the level `c` on are fixed. -/
  fixed : ∀ x, c ≤ f x → ∀ t, Θ t x = x
  /-- The velocity is a multiple of the field that is not negative, and `f` rises by at most unit
  speed. -/
  velocity : ∀ x, ∃ k : ℝ, 0 ≤ k ∧ k * fderiv ℝ f x (W x) ∈ Icc (0 : ℝ) 1 ∧
    ∀ t y, Θ t y = x → HasDerivAt (fun s => Θ s y) (k • W x) t
  /-- Forwards the flow stays in `K`. -/
  mem : ∀ x ∈ O, ∀ t, 0 ≤ t → Θ t x ∈ K
  /-- The speed is one. -/
  level : ∀ x ∈ O, ∀ t, 0 ≤ t → f x + t ≤ c₀ → f (Θ t x) = f x + t
  /-- In the collar the velocity is the field divided by its slope. -/
  velocity_eq : ∀ x ∈ O, f x ≤ c₀ →
    HasDerivAt (fun s => Θ s x) ((fderiv ℝ f x (W x))⁻¹ • W x) 0

variable [FiniteDimensional ℝ E]

/-- **The collar flow.** -/
theorem exists_isCollarFlow {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {W : E → E} (hW : ContDiff ℝ ∞ W)
    {O K : Set E} (hK : IsCompact K) {c₀ c : ℝ} (hc : c₀ < c)
    (hpos : ∀ x ∈ K, f x ≤ c → 0 < fderiv ℝ f x (W x))
    (hstay : ∀ (γ : ℝ → E) (k : ℝ → ℝ), Continuous k → (∀ t, 0 ≤ k t) →
      (∀ t, HasDerivAt γ (k t • W (γ t)) t) → γ 0 ∈ O → ∀ t, 0 ≤ t → γ t ∈ K) :
    ∃ Θ, IsCollarFlow f W O K c₀ c Θ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  set g : E → ℝ := fun x => fderiv ℝ f x (W x) with hgdef
  have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_apply hW
  set U : Set E := {x | 0 < g x} ∪ {x | c < f x}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const hg.continuous).union (isOpen_lt continuous_const hf.continuous)
  have hKU : K ⊆ U := fun x hx => (le_or_gt (f x) c).elim (fun h => .inl (hpos x hx h)) .inr
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hUo hKU
  obtain ⟨σ, hσ1, hσ0, hσI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hK.isClosed hKT
  set ρ : ℝ → ℝ := fun y => 1 - Real.smoothTransition ((y - c₀) / (c - c₀))
  have hρ : ContDiff ℝ ∞ ρ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hρ0 : ∀ y, c ≤ y → ρ y = 0 := fun y hy => sub_eq_zero.2
    (Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hc)).2 (by linarith))).symm
  have hρ1 : ∀ y, y ≤ c₀ → ρ y = 1 := fun y hy => by
    simp [ρ, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (sub_pos.2 hc).le)]
  have hρI : ∀ y, ρ y ∈ Icc (0 : ℝ) 1 := fun y =>
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  set k : E → ℝ := fun x => ρ (f x) * σ x / g x with hkdef
  have hk : ContDiff ℝ ∞ k := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hxT : x ∈ T
    · rcases hTU hxT with h | h
      · exact ((hρ.comp hf).contDiffAt.mul σ.contMDiff.contDiff.contDiffAt).div hg.contDiffAt h.ne'
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const hf.continuous).mem_nhds h] with y hy
        simp [k, hρ0 _ hy.le]
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hT.isClosed.isOpen_compl.mem_nhds hxT) fun y hy => by
          simp [k, hσ0 y hy])
  have hzero : ∀ x, g x ≤ 0 → ρ (f x) * σ x = 0 := fun x hx => by
    by_cases hxT : x ∈ T
    · rw [hρ0 _ (((hTU hxT).resolve_left hx.not_gt).le), zero_mul]
    · rw [hσ0 x hxT, mul_zero]
  have hk0 : ∀ x, 0 ≤ k x := fun x => by
    rcases le_or_gt (g x) 0 with h | h
    · simp [k, hzero x h]
    · exact div_nonneg (mul_nonneg (hρI _).1 (hσI x).1) h.le
  have hkg : ∀ x, k x * g x = ρ (f x) * σ x := fun x => by
    rcases le_or_gt (g x) 0 with h | h
    · simp [k, hzero x h]
    · exact div_mul_cancel₀ _ h.ne'
  have hkI : ∀ x, k x * g x ∈ Icc (0 : ℝ) 1 := fun x => by
    rw [hkg]
    exact ⟨mul_nonneg (hρI _).1 (hσI x).1, mul_le_one₀ (hρI _).2 (hσI x).1 (hσI x).2⟩
  set v : E → E := fun x => k x • W x
  have hsupp : HasCompactSupport v :=
    HasCompactSupport.intro hT fun x hx => by simp [v, k, hσ0 x hx]
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow (hk.smul hW) hsupp
  have hmem : ∀ x ∈ O, ∀ t, 0 ≤ t → Θ t x ∈ K := fun x hx =>
    hstay _ (fun t => k (Θ t x))
      (hk.continuous.comp (hΘ.continuous.comp (continuous_id.prodMk continuous_const)))
      (fun t => hk0 _) (fun t => hd t x) (by rwa [h0])
  have hσK : ∀ y ∈ K, σ y = 1 := fun y hy => hσ1.self_of_nhdsSet y hy
  have hu : ∀ x t, HasDerivAt (fun s => f (Θ s x)) (k (Θ t x) * g (Θ t x)) t := fun x t => by
    have h := ((hf.differentiable (by simp)) (Θ t x)).hasFDerivAt.comp_hasDerivAt t (hd t x)
    exact h.congr_deriv (by simp [g])
  refine ⟨Θ, hΘ, h0, hadd, fun x hx t => hfix t x (by simp [k, hρ0 _ hx]),
    fun x => ⟨k x, hk0 x, hkI x, fun t y e => e ▸ hd t y⟩, hmem, fun x hx t ht hle => ?_,
    fun x hx hle => ?_⟩
  · have hup : ∀ s, 0 ≤ s → f (Θ s x) ≤ f x + s := fun s hs => by
      have := antitone_of_hasDerivAt_nonpos (f := fun s => f (Θ s x) - s)
        (fun r => (hu x r).sub (hasDerivAt_id r)) (fun r => sub_nonpos.2 (hkI _).2) hs
      simp [h0] at this
      linarith
    have hone : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => f (Θ s x) - s) 0 s := fun s hs => by
      have h := (hu x s).sub (hasDerivAt_id s)
      rw [hkg, hσK _ (hmem x hx s hs.1), hρ1 _ ((hup s hs.1).trans (by linarith [hs.2]))] at h
      exact h.congr_deriv (by simp)
    have := constant_of_has_deriv_right_zero
        (fun s hs => (hone s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hone s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.2 ht)
    simp only [h0] at this
    linarith
  · have h := hd 0 x
    rw [h0] at h
    convert h using 1
    simp only [Pi.smul_apply', hkdef, hρ1 _ hle, hσK _ (h0 x ▸ hmem x hx 0 le_rfl), one_mul,
        one_div, hgdef]

/-- **The collar profile.**  It is constant up to `b`, the identity from `c`, above the identity
and increasing in between. -/
theorem exists_collarProfile {b c : ℝ} (hbc : b < c) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Monotone ψ ∧ (∀ y, y ≤ ψ y) ∧ (∀ y, c ≤ y → ψ y = y) ∧
      (∀ y, y ≤ b → deriv ψ y = 0 ∧ ψ y = ψ b) ∧ (∀ y, b < y → 0 < deriv ψ y) ∧
      b < ψ b ∧ ψ b < c := by
  set s : ℝ → ℝ := fun u => Real.smoothTransition ((u - b) / (c - b)) with hs_def
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hint : ∀ x y, IntervalIntegrable s volume x y := fun x y =>
    hs.continuous.intervalIntegrable x y
  set ψ : ℝ → ℝ := fun y => c + ∫ u in c..y, s u with hψ_def
  have hd : ∀ y, HasDerivAt ψ (s y) y := fun y =>
    (integral_hasDerivAt_right (hint c y) (hs.continuous.stronglyMeasurableAtFilter _ _)
      hs.continuous.continuousAt).const_add c
  have hderiv : deriv ψ = s := funext fun y => (hd y).deriv
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.2 ⟨fun y => (hd y).differentiableAt, hderiv.symm ▸ hs⟩
  have hmono : Monotone ψ :=
    monotone_of_hasDerivAt_nonneg hd fun y => Real.smoothTransition.nonneg _
  have hanti : Antitone fun y => ψ y - y :=
    antitone_of_hasDerivAt_nonpos (fun y => (hd y).sub (hasDerivAt_id y))
      fun y => sub_nonpos.2 (Real.smoothTransition.le_one _)
  have hid : ∀ y, c ≤ y → ψ y = y := fun y hy => by
    simp only [hψ_def]
    rw [integral_congr (g := fun _ => 1) fun u hu => ?_]
    · simp
    · rw [uIcc_of_le hy] at hu
      exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hbc)).2
          (by linarith [hu.1]))
  have hzero : ∀ y, y ≤ b → s y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hy) (sub_pos.2 hbc).le)
  have hle : ∀ y, y ≤ ψ y := fun y => (le_total y c).elim
    (fun h => by linarith [hanti h, hid c le_rfl]) fun h => (hid y h).ge
  have hpos : ∀ y, b < y → 0 < s y := fun y hy =>
    Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hy) (sub_pos.2 hbc))
  have hsmono : StrictMonoOn ψ (Icc b c) := strictMonoOn_of_deriv_pos (convex_Icc b c)
    hψ.continuous.continuousOn fun y hy => by
      rw [interior_Icc] at hy
      rw [hderiv]; exact hpos y hy.1
  refine ⟨ψ, hψ, hmono, hle, hid, fun y hy => ⟨hderiv ▸ hzero y hy, ?_⟩,
    fun y hy => hderiv ▸ hpos y hy, ?_,
    (hsmono (left_mem_Icc.2 hbc.le) (right_mem_Icc.2 hbc.le) hbc).trans_eq (hid c le_rfl)⟩
  · have h := integral_congr (μ := volume) (a := b) (b := y) (f := s) (g := fun _ => 0)
      fun u hu => hzero u
      (by rw [uIcc_of_ge hy] at hu; exact hu.2)
    simp only [hψ_def, ← integral_add_adjacent_intervals (hint c b) (hint b y), h]
    simp
  · refine (hle b).lt_of_ne fun e => ?_
    -- otherwise the antitone difference is zero on `[b, c]`, so the slope is one at `b`
    have hconst : ∀ y ∈ Icc b c, ψ y - y = 0 := fun y hy => le_antisymm
      ((hanti hy.1).trans_eq (sub_eq_zero.2 e.symm)) (sub_nonneg.2 (hle y))
    have h₁ : HasDerivWithinAt (fun y => ψ y - y) 0 (Icc b c) b :=
      (hasDerivWithinAt_const b (Icc b c) (0 : ℝ)).congr hconst (hconst b (left_mem_Icc.2 hbc.le))
    have h₂ := (uniqueDiffOn_Icc hbc b (left_mem_Icc.2 hbc.le)).eq_deriv _ h₁
      ((hd b).sub (hasDerivAt_id b)).hasDerivWithinAt
    simp [hzero b le_rfl] at h₂

end FloerLinks.Detection
