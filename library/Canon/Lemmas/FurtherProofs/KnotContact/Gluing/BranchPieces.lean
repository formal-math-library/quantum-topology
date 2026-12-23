/-
Maps near buildings in which a disc hangs at the last puncture of a disc that hangs itself.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChainMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChainPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscNests
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.JoinedBranch

/-!
# Maps near branches exist

All necks of a branch have one length.  So the scales of its discs are powers of one number, and for
small exponents of the weights the error that the discs far down make at the first disc tends to
zero.

## Main results

* `KnotContact.Gluing.IsBranch.eventually_agreeAlong`: up to the necks the target is that of the
  middle disc.
* `KnotContact.Gluing.IsBranch.exists_branchMap`: maps near a branch exist.
-/

open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders HasCylinderEnds IsEndDisc)
open ScaledHalfPlane (area)

section Lengths

variable {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {T : Target} {Z : Finset ℝ} {c : ν}
  {e : ℝ → ν} {w : ℂ → Phase} {κ : ν → ℝ}

/-- **The covectors of a disc** are long near infinity and near those punctures only where they tend
to infinity. -/
theorem _root_.KnotContact.Compactness.HasCylinderEnds.exists_norm_le_or
    (hw : HasCylinderEnds T L R V Z c e w) (hκ : ∀ i, IsConicMap L (V.map i) (κ i)) :
    ∃ m > 0, ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) → m * ‖(w z).2‖ ≤ 1 ∨
      m * ‖(w z).2‖ ≤ ‖z‖ ^ κ c ∨ ∃ a ∈ Z, κ (e a) ≤ 0 ∧ m * ‖(w z).2‖ ≤ ‖z - a‖ ^ κ (e a) := by
  refine exists_forall_of_ends (fun m m' z hm h => ?_) (fun a ha haZ => ?_) (fun a ha => ?_) ?_
  · have h1 : m' * ‖(w z).2‖ ≤ m * ‖(w z).2‖ := by gcongr
    exact h.imp h1.trans (Or.imp h1.trans fun ⟨a, ha, ha', h⟩ => ⟨a, ha, ha', h1.trans h⟩)
  · obtain ⟨_, _, M, hM, h⟩ := eventually_norm_snd hw ha haZ
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inl ((inv_mul_le_one₀ hM).2 hz.2)⟩
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_end ha (hκ _)
    refine ⟨M⁻¹, inv_pos.2 hM, ?_⟩
    obtain h0 | h0 := le_or_gt (κ (e a)) 0
    · exact h.mono fun z hz => .inr (.inr ⟨a, ha, h0, (inv_mul_le_iff₀ hM).2 hz.2⟩)
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) one_pos)] with z hz hz1
    refine .inl ((inv_mul_le_one₀ hM).2 (hz.2.trans ?_))
    exact mul_le_of_le_one_right hM.le (Real.rpow_le_one (norm_nonneg _)
      (mem_ball_iff_norm.1 hz1).le h0.le)
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_top (hκ _)
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inr (.inl ((inv_mul_le_iff₀ hM).2 hz.2))⟩

end Lengths

/-- Powers of the scales of a building. -/
theorem mul_exp_rpow {K : ℝ} (hK : 0 < K) (θ a s : ℝ) :
    (K * Real.exp (-(θ * s))) ^ a = K ^ a * Real.exp (-(θ * a * s)) := by
  rw [Real.mul_rpow hK.le (Real.exp_pos _).le, ← Real.exp_mul]
  ring_nf

theorem tendsto_exp_neg_mul {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun s : ℝ => Real.exp (-(θ * s))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hθ))

/-- The error of the maps near a branch tends to zero. -/
theorem tendsto_error {ι : Type*} [Fintype ι] {K₀ θ₀ δ b : ℝ} {K θ : ι → ℝ} (hK₀ : 0 < K₀)
    (hK : ∀ i, 0 < K i) (hθ₀ : 0 < θ₀) (hb : 0 < b) (h : ∀ i, δ * θ₀ < θ i * (b / 2)) :
    Tendsto (fun s => √(K₀ * Real.exp (-(θ₀ * s))) ^ b + (K₀ * Real.exp (-(θ₀ * s))) ^ (-δ) *
      ∑ i, √(K i * Real.exp (-(θ i * s))) ^ b) atTop (𝓝 0) := by
  have hsq {K : ℝ} (hK : 0 < K) (θ s : ℝ) : √(K * Real.exp (-(θ * s))) ^ b =
      K ^ (b / 2) * Real.exp (-(θ * (b / 2) * s)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div, mul_exp_rpow hK]
  have h1 : Tendsto (fun s => K₀ ^ (b / 2) * Real.exp (-(θ₀ * (b / 2) * s)) + ∑ i,
      K₀ ^ (-δ) * K i ^ (b / 2) * Real.exp (-((θ i * (b / 2) - δ * θ₀) * s))) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_exp_neg_mul (sub_pos.2 (h i))).const_mul (K₀ ^ (-δ) * K i ^ (b / 2))
    simpa using ((tendsto_exp_neg_mul (mul_pos hθ₀ (half_pos hb))).const_mul _).add h2
  refine h1.congr fun s => ?_
  rw [hsq hK₀, mul_exp_rpow hK₀, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsq (hK i), mul_mul_mul_comm, ← Real.exp_add]
  ring_nf

/-- The scale of a disc that hangs at a puncture, for given factors of its covectors. -/
theorem exists_scale {a a' κ τ : ℝ} (ha : 0 < a) (ha' : 0 < a') (h : τ * κ < 0) :
    ∃ K > 0, ∃ θ > 0, ∀ s, Real.exp (τ * s) = a / a' * (K * Real.exp (-(θ * s))) ^ κ := by
  have hκ : κ ≠ 0 := right_ne_zero_of_mul h.ne
  refine ⟨(a' / a) ^ κ⁻¹, by positivity, -(τ / κ), neg_pos.2 (div_neg_iff.2 (mul_neg_iff.1 h)),
    fun s => ?_⟩
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.rpow_inv_rpow (by positivity) hκ,
    ← Real.exp_mul]
  have h1 : -(-(τ / κ) * s) * κ = τ * s := by field_simp
  rw [h1]
  field_simp

/-- Half of a neck. -/
theorem sqrt_rpow_eq {x κ t A : ℝ} (hx : 0 < x) (hA : 0 < A) (h : Real.exp t = A * x ^ κ) :
    √x ^ κ = Real.exp (t / 2) / √A := by
  have h1 : (√x ^ κ) ^ 2 = (Real.exp (t / 2) / √A) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg x), mul_comm κ, Real.rpow_mul
      (Real.sqrt_nonneg x), Real.rpow_natCast, Real.sq_sqrt hx.le, div_pow, Real.sq_sqrt hA.le,
      ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring, h]
    field_simp
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h1

section

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} [Finite ι] {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- Targets that agree do so along each map. -/
theorem _root_.KnotContact.Compactness.Target.IsSame.agreeAlong {T T' : Target} (h : T.IsSame T')
    {u : ℂ → Phase} {O : Set ℂ} (hu : ∀ z ∈ O, (u z).2 ≠ 0) : AgreeAlong T T' u O :=
  fun z hz _ hy => h.1 (norm_pos_iff.1 ((half_norm_le (hu z hz) hy).1.trans_lt'
    (mul_pos one_half_pos (norm_pos_iff.2 (hu z hz)))))

/-- The target agrees with that of the middle disc up to the necks. -/
theorem IsBranch.eventually_agreeAlong (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    {κ : ν → ℝ} (hκ : ∀ i, 0 < κ i * V.action i) (hκ' : ∀ i, IsConicMap L (V.map i) (κ i))
    {l : ℝ → ℝ} {lam : ℝ → ι → ℝ} {A : ℝ} {A' : ι → ℝ} (hA : 0 < A) (hA' : ∀ i, 0 < A' i)
    (hl : ∀ s, 0 < l s ∧ Real.exp (-(σ * s)) = A * l s ^ κ (e₀ p₀))
    (hlam : ∀ s i, 0 < lam s i ∧ Real.exp (σ * s) = A' i * lam s i ^ κ (e₁ (p i))) (Λ : ℝ) :
    ∀ᶠ s in atTop, AgreeAlong D₁.target (T.scale (Real.exp (-(σ * s)))) D₁.map
      {z ∈ upperHalf \ D₁.marks | √(l s) * ‖z‖ < Real.exp Λ ∧
        ∀ i, Real.exp (-Λ) * √(lam s i) < ‖z - D₁.point (p i)‖} := by
  obtain ⟨b, hb0, hb, hT⟩ := h.isBelow
  obtain ⟨-, Z, f, hZ, hf, hw⟩ := h.isEndDisc_middle
  obtain ⟨m, hm, hlen⟩ := hw.exists_norm_le_or hκ'
  have hexp (K : ℝ) : ∀ᶠ s in atTop, 2 * b / m * (K * Real.exp (s / 2)) ≤ Real.exp s := by
    have h1 : Tendsto (fun s => Real.exp (s / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
    filter_upwards [h1.eventually_ge_atTop (2 * b / m * K)] with s hs
    rw [← add_halves s, Real.exp_add, add_halves, ← mul_assoc]
    gcongr
  filter_upwards [eventually_all.2 fun i => hexp (Real.exp (-(Λ * κ (e₁ (p i)))) / √(A' i)),
    hexp (Real.exp (Λ * κ (e₀ p₀)) * √A), hexp 1, eventually_ge_atTop 0] with s h1 h2 h3 hs z
    ⟨hz, hz0, hzi⟩ y hy
  have hout := MarkedDisc.ne_of_notMem hZ hz.2
  have hw0 : (D₁.map z).2 ≠ 0 := hw.mapsTo ⟨hout, hz.1⟩
  obtain ⟨h4, h5⟩ := half_norm_le hw0 hy
  refine (hT (σ * s) y (norm_pos_iff.1 (h4.trans_lt' (by positivity))) ?_).1.symm
  obtain rfl | ⟨hσ, hfree⟩ := hb
  · rw [zero_mul]
    positivity
  subst hσ
  have h6 : b * ‖y.2‖ ≤ 2 * b / m * (m * ‖(D₁.map z).2‖) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hm.ne', mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h5.trans (by gcongr; norm_num)) hb0
  have hbm : 0 ≤ 2 * b / m := by positivity
  rw [one_mul]
  refine h6.trans ?_
  simp only [one_mul] at hl hlam
  obtain h7 | h7 | ⟨a, ha, ha0, h7⟩ := hlen z hz.1 hout
  · refine (mul_le_mul_of_nonneg_left (h7.trans ?_) hbm).trans h3
    rw [one_mul]
    exact Real.one_le_exp (by positivity)
  · refine (mul_le_mul_of_nonneg_left (h7.trans ?_) hbm).trans h2
    have h8 : 0 < κ (e₀ p₀) := pos_of_mul_pos_left (hκ _) (by simpa using h.action_pos.2.1.le)
    have h9 := Real.rpow_le_rpow (by positivity) hz0.le h8.le
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg z), sqrt_rpow_eq (hl s).1 hA (hl s).2,
      ← Real.exp_mul, neg_div, Real.exp_neg] at h9
    rw [mul_assoc, mul_comm (√A)]
    refine le_of_mul_le_mul_left (h9.trans_eq ?_) (a := (Real.exp (s / 2))⁻¹ / √A) (by positivity)
    field_simp
  · obtain ⟨j, rfl⟩ := hZ.ge (Finset.mem_coe.2 ha)
    rw [hf] at ha0 h7
    obtain ⟨i, rfl⟩ := not_not.1 fun hj => (hκ (e₁ j)).not_ge
      (mul_nonpos_of_nonpos_of_nonneg ha0 (hfree j hj).le)
    refine (mul_le_mul_of_nonneg_left (h7.trans ?_) hbm).trans (h1 i)
    have h8 := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (hlam s i).1))
      (hzi i).le ha0
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _),
      sqrt_rpow_eq (hlam s i).1 (hA' i) (hlam s i).2, ← Real.exp_mul] at h8
    refine h8.trans_eq ?_
    rw [neg_mul]
    ring

end

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {ι : Type} {ν : Type*} [Fintype ι]
  [DecidableEq ι] {V : Cylinders ν}
  {N : Phase → Phase} {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- **Maps near a branch** exist. -/
theorem IsBranch.exists_branchMap (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hG : IsGluingSetting 𝒯 L R V N δ) :
    ∃ δ' ∈ Ioo 0 δ, Nonempty (BranchMap 𝒯 L N V δ' δ D₀ D₁ E p₀ p e₀ e₁ σ T) := by
  obtain ⟨hT, hT₀, hT₁, hT'⟩ := h.mem
  obtain ⟨κ, hκ⟩ := hG.exists_isConicMap hG.exists_exponent
  -- the necks
  obtain ⟨a, a', ha⟩ := hG.hasRate.exists_hasNecks (E := fun _ : Unit => D₁) (p := fun _ => p₀)
    (e' := fun _ => e₁) hT₀ h.isEndDisc (fun _ => hT₁) fun _ => h.isEndDisc_middle
  obtain ⟨b, b', hb⟩ := hG.hasRate.exists_hasNecks hT₁ h.isEndDisc_middle hT' h.isEndDisc_last
  obtain ⟨hs₀, hs₁, hs'⟩ := h.isRegular
  obtain ⟨r, ⟨⟨har, hbr⟩, hr⟩, hr0⟩ := (((ha.and hb).and ((eventually_lt_nhds
    (show 0 < min D₀.radius D₁.radius / 4 by
      have := hs₀.1.radius_pos
      have := hs₁.1.radius_pos
      positivity)).filter_mono nhdsWithin_le_nhds)).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hr0 : 0 < r := hr0
  have hr₀ : 4 * r ≤ D₀.radius := by linarith [min_le_left D₀.radius D₁.radius]
  have hr₁ : 4 * r ≤ D₁.radius := by linarith [min_le_right D₀.radius D₁.radius]
  have ha0 := har.exists.choose_spec.pos ()
  have hb0 (i : ι) := hbr.exists.choose_spec.pos i
  -- the scales
  have hsq (i : ν) : 0 < V.action i * V.action i :=
    mul_self_pos.2 (right_ne_zero_of_mul (hκ i).1.ne')
  have hκ₀ : 0 < σ * κ (e₀ p₀) := pos_of_mul_pos_left
    ((mul_pos (hκ (e₀ p₀)).1 h.action_pos.2.1).trans_eq (by ring)) (hsq (e₀ p₀)).le
  have hκ' (i : ι) : σ * κ (e₁ (p i)) < 0 := neg_of_mul_neg_left
    ((mul_neg_of_pos_of_neg (hκ (e₁ (p i))).1 (h.action_pos.2.2 i)).trans_eq' (by ring))
      (hsq (e₁ (p i))).le
  obtain ⟨K, hK, θ, hθ, hl⟩ := exists_scale ha0.1 ha0.2 (κ := κ (e₀ p₀)) (τ := -σ) (by linarith)
  choose K' hK' θ' hθ' hl' using fun i => exists_scale (hb0 i).1 (hb0 i).2 (hκ' i)
  -- the exponent
  obtain ⟨d₀, hd₀, hf₀⟩ := hs₀.2
  obtain ⟨d₁, hd₁, hf₁⟩ := hs₁.2
  choose hsp d' hd' hf' using hs'
  obtain ⟨δ', ⟨⟨⟨⟨hδi, hδθ⟩, hδδ'⟩, hδ₀⟩, hδ₁⟩, hδ'⟩ := ((((((eventually_all.2 fun i =>
    (eventually_lt_nhds (hd' i)).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun i =>
      (show ∀ᶠ x in 𝓝[>] (0 : ℝ), x * θ < θ' i * ((δ - x) / 2) by
        have h1 : ContinuousAt (fun x : ℝ => x * θ - θ' i * ((δ - x) / 2)) 0 := by fun_prop
        have h2 := hθ' i
        have h3 := hG.pos
        refine ((h1.eventually_lt_const (u := 0) ?_).mono fun x hx => by linarith).filter_mono
          nhdsWithin_le_nhds
        beta_reduce
        rw [zero_mul, sub_zero, zero_sub, neg_neg_iff_pos]
        positivity))).and ((eventually_lt_nhds hG.pos).filter_mono nhdsWithin_le_nhds)).and
          ((eventually_lt_nhds hd₀).filter_mono nhdsWithin_le_nhds)).and
            ((eventually_lt_nhds hd₁).filter_mono nhdsWithin_le_nhds)).and
              (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hδ' : 0 < δ' := hδ'
  -- the bounds
  obtain ⟨m₀, C₀, M₀, hF₀⟩ := (hf₀ δ' ⟨hδ', hδ₀⟩).1
  obtain ⟨m₁, C₁, M₁, hF₁⟩ := (hf₁ δ' ⟨hδ', hδ₁⟩).2
  choose mi Ci Mi hFi using fun i => (hf' i δ' ⟨hδ', hδi i⟩).2
  obtain ⟨m, hm₀, hm₁, hmi⟩ := ((eventually_ge_atTop m₀).and ((eventually_ge_atTop m₁).and
    (eventually_all.2 fun i => eventually_ge_atTop (mi i)))).exists
  obtain ⟨M, hM₀, hM₁, hMi⟩ := ((eventually_ge_atTop M₀).and ((eventually_ge_atTop M₁).and
    (eventually_all.2 fun i => eventually_ge_atTop (Mi i)))).exists
  obtain ⟨C, hC₀, hC₁, hCi, hC, hneck, hneck', hnest, hnest'⟩ := ((eventually_ge_atTop C₀).and
    ((eventually_ge_atTop C₁).and ((eventually_all.2 fun i => eventually_ge_atTop (Ci i)).and
      ((eventually_ge_atTop 1).and (har.and (hbr.and
        ((eventually_isNest hs₀.1 (E := fun _ : Unit => D₁) (p := fun _ => p₀)
          (fun _ _ _ => rfl) (fun _ => hs₁.1) hr0 hr₀).and
            (eventually_isNest hs₁.1 h.injective hsp hr0 hr₁)))))))).exists
  replace hF₀ := hF₀.mono hm₀ hC₀ hM₀
  replace hF₁ := hF₁.mono hm₁ hC₁ hM₁
  replace hFi := fun i => (hFi i).mono (hmi i) (hCi i) (hMi i)
  obtain ⟨Λ, η, lam₀, hΛ, hη, hlam₀, nf, Cf, Mf, hframe⟩ := exists_isFramed_chain (ι := ι)
    (U₀ := Fin k₀ × Fin 2 ⊕ Unit) (Q₀ := Fin n₀) (U₁ := Fin k₁ × Fin 2) (Q₁ := Fin n₁)
    (U' := fun i => Fin (k' i) × Fin 2) (Q' := fun i => Fin (n' i)) hG.isFamily
    hG.isLagrangianCone hG.isRetraction m C M hr0 hδ' δ'
  -- the targets
  set l : ℝ → ℝ := fun s => K * Real.exp (-(θ * s)) with hl_def
  set lam : ℝ → ι → ℝ := fun s i => K' i * Real.exp (-(θ' i * s)) with hlam_def
  have hl0 (s : ℝ) : 0 < l s := mul_pos hK (Real.exp_pos _)
  have hlam0 (s : ℝ) (i : ι) : 0 < lam s i := mul_pos (hK' i) (Real.exp_pos _)
  have hlt : Tendsto l atTop (𝓝 0) := by simpa using (tendsto_exp_neg_mul hθ).const_mul K
  have hlamt (i : ι) : Tendsto (fun s => lam s i) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul (hθ' i)).const_mul (K' i)
  have hag := h.eventually_agreeAlong (fun i => (hκ i).1) (fun i => (hκ i).2) (l := l) (lam := lam)
    (div_pos ha0.1 ha0.2) (fun i => div_pos (hb0 i).1 (hb0 i).2)
    (fun s => ⟨hl0 s, by rw [← neg_mul]; exact hl s⟩) (fun s i => ⟨hlam0 s i, hl' i s⟩) Λ
  have hag₀ (O : Set ℂ) (hO : O ⊆ upperHalf \ D₀.marks) : AgreeAlong D₀.target T D₀.map O :=
    h.isSame.1.symm.agreeAlong fun z hz => hF₀.isBoundedMap.fibre_ne_zero z (hO hz)
  have hag' (s : ℝ) (i : ι) (O : Set ℂ) (hO : O ⊆ upperHalf \ (E i).marks) :
      AgreeAlong (E i).target (T.scale (Real.exp (-(σ * s)) * Real.exp (σ * s))) (E i).map O := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, Target.scale_one]
    exact (h.isSame.2 i).symm.agreeAlong fun z hz => (hFi i).isBoundedMap.fibre_ne_zero z (hO hz)
  have hdef {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν}
      (hD : IsEndDisc D.target L R V D.point c e D.map) (z : ℂ) (hz : z ∈ upperHalf \ D.marks) :
      defect N D.target.acs D.marks D.map z = 0 :=
    defect_eq_zero hG.isRetraction hD.isBoundedCurve.toIsCurve
      ⟨fun i hi => hz.2 (hi ▸ D.point_mem_marks i), hz.1⟩
  -- the maps
  let P (s : ℝ) (x : (ℂ → Phase) × (ℂ → Phase)) :=
    branchPiece D₀ D₁ E p₀ p δ' (l s) (lam s) T x.1 x.2
  let Q (ε s : ℝ) (x : (ℂ → Phase) × (ℂ → Phase)) : Prop :=
    IsJoined L D₁.map (fun i => (E i).map) (fun i => D₁.point (p i)) (lam s)
      (fun _ => Real.exp (σ * s)) (fun _ => ε) C r Λ x.1 ∧
    IsJoined L D₀.map (fun _ : Unit => x.1) (fun _ => D₀.point p₀) (fun _ => l s)
      (fun _ => Real.exp (-(σ * s))) (fun _ => ε) (2 * C) r Λ x.2 ∧
    eLpNorm (defect N T.acs (P s x).marks (P s x).map) 4
      (area (P s x).marks (endWeight (P s x).marks δ' δ')) ≤ ENNReal.ofReal ε
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in atTop, ∃ x, Q ε s x := by
    obtain ⟨lam₁, hlam₁, C'', hjoin⟩ := exists_isJoined_chain (N := N) (ι := ι)
      (U₀ := Fin k₀ × Fin 2 ⊕ Unit) (Q₀ := Fin n₀) (U₁ := Fin k₁ × Fin 2) (Q₁ := Fin n₁)
      (U' := fun i => Fin (k' i) × Fin 2) (Q' := fun i => Fin (n' i)) hG.isFamily
      hG.isLagrangianCone hG.isRetraction (hκ (e₀ p₀)).2 (fun i => (hκ (e₁ (p i))).2) m hC hr0 hδ'
      hδδ' hΛ hε
    have herr := (tendsto_error hK hK' hθ (sub_pos.2 hδδ') hδθ).const_mul C''
    rw [mul_zero] at herr
    filter_upwards [hag, hlt.eventually_lt_const hlam₁,
      eventually_all.2 fun i => (hlamt i).eventually_lt_const hlam₁,
      herr.eventually_le_const hε] with s h1 h2 h3 h4
    obtain ⟨v, u, h5, h6, h7⟩ := hjoin D₀.closedPiece D₁.openPiece (fun i => (E i).openPiece)
      (D₀.point p₀) (a ()) (a' ()) (l s) (Real.exp (-(σ * s))) (fun i => D₁.point (p i)) b b'
      (lam s) (fun _ => Real.exp (σ * s)) T ⟨hT₀, hT₁, hT', hT⟩
      ⟨hF₀.isAdmissible.isMarking, hF₁.isAdmissible.isMarking, fun i =>
        (hFi i).isAdmissible.isMarking⟩
      ⟨hF₀.isAdmissible.card_le, hF₁.isAdmissible.card_le, fun i => (hFi i).isAdmissible.card_le⟩
      hF₀.isBoundedMap hF₁.isBoundedMap (fun i => (hFi i).isBoundedMap) hnest.1 hnest'.2 hneck
      ⟨hneck'.pos, hneck'.outer, hneck'.inner⟩ ⟨hl0 s, h2, by rw [← neg_mul]; exact hl s⟩
      (fun i => ⟨hlam0 s i, h3 i, hl' i s⟩) (hag₀ _ (sep_subset _ _)) h1
      (fun i => hag' s i _ (sep_subset _ _)) (hdef h.isEndDisc) (hdef h.isEndDisc_middle)
      fun i => hdef (h.isEndDisc_last i)
    exact ⟨(v, u), h5, h6, h7.trans (ENNReal.ofReal_le_ofReal h4)⟩
  obtain ⟨x, hx⟩ := exists_forall_eventually (fun ε ε' s x hε h => ⟨h.1.mono fun _ => hε,
    h.2.1.mono fun _ => hε, h.2.2.trans (ENNReal.ofReal_le_ofReal hε)⟩) key
  refine ⟨δ', ⟨hδ', hδδ'⟩, ⟨{
    radius := r
    size := C
    margin := Λ
    exponent := κ (e₀ p₀)
    exponent' i := κ (e₁ (p i))
    shift := (a (), a' ())
    shift' i := (b i, b' i)
    scale := l
    scale' := lam
    middle s := (x s).1
    map s := (x s).2
    radius_pos := ⟨hr0, hr₀, hr₁⟩
    one_lt_margin := hΛ
    isNest := hnest.1
    isNest_middle := hnest'.2
    isConicMap := ⟨hκ₀, (hκ _).2⟩
    isConicMap_middle i := ⟨hκ' i, (hκ _).2⟩
    hasNecks := hneck
    hasNecks_middle := ⟨hneck'.pos, hneck'.outer, hneck'.inner⟩
    scale_pos s := ⟨hl0 s, hlam0 s⟩
    tendsto_scale := ⟨hlt, hlamt⟩
    exp_eq s := by rw [← neg_mul]; exact hl s
    exp_eq_middle s i := hl' i s
    isJoined ε hε := (hx ε hε).mono fun s hs => hs.2.1
    isJoined_middle ε hε := (hx ε hε).mono fun s hs => hs.1
    defect_le ε hε := (hx ε hε).mono fun s hs => hs.2.2
    exists_isFramed := ⟨nf, Cf, Mf, ?_⟩ }⟩⟩
  filter_upwards [hag, hlt.eventually_lt_const hlam₀,
    eventually_all.2 fun i => (hlamt i).eventually_lt_const hlam₀, hx η hη] with s h1 h2 h3 h4
  exact hframe D₀.closedPiece D₁.openPiece (fun i => (E i).openPiece) (D₀.point p₀) (l s)
    (Real.exp (-(σ * s))) (fun i => D₁.point (p i)) (lam s) (fun _ => Real.exp (σ * s)) T (x s).1
    (x s).2 hF₀ hF₁ hFi hnest.1 hnest'.2 ⟨hl0 s, h2, Real.exp_pos _⟩
    (fun i => ⟨hlam0 s i, h3 i, Real.exp_pos _⟩) hT h4.1 h4.2.1 (hag₀ _ (sep_subset _ _)) h1
    fun i => hag' s i _ (sep_subset _ _)

end KnotContact.Gluing

end
