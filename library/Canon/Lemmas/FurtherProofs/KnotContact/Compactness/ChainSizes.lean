/-
Short covectors at the lower discs of a chain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainConvergence
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.GrowingCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LevelSizes
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscNests

/-!
# Covectors at a lower disc of a chain

When discs converge to a chain, half circles separate the discs of the chain.  At a disc that is far
below its neighbours, and at whose free punctures the covectors tend to zero, all covectors are
short.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.exists_norm_le_of_ends`: the covectors of a disc are long
  only near the ends where they tend to infinity.
* `KnotContact.Compactness.IsDiscChain.exists_norm_bounds_castSucc`,
  `KnotContact.Compactness.IsDiscChain.exists_norm_bounds_succ`: the covectors at the half circles.
* `KnotContact.Compactness.IsDiscChain.eventually_norm_lt`: the covectors at a lower disc.
-/

open Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact.Compactness

open Gluing (IsConicMap exists_forall_of_ends eventually_norm_snd eventually_end_mem)

variable {ν κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {α : ν → ℝ}

/-- **The covectors of a disc** are long only near the ends where they tend to infinity. -/
theorem HasCylinderEnds.exists_norm_le_of_ends {T : Target} {Z : Finset ℝ} {c : ν} {e : ℝ → ν}
    {w : ℂ → Phase} (hw : HasCylinderEnds T L R V Z c e w)
    (hα : ∀ i, IsConicMap L (V.map i) (α i)) :
    ∃ m > 0, ∀ z ∈ upperHalf, (∀ a ∈ Z, z ≠ (a : ℂ)) → m * ‖(w z).2‖ ≤ 1 ∨
      m * ‖(w z).2‖ ≤ ‖z‖ ^ α c ∨ ∃ a ∈ Z, α (e a) < 0 ∧ m * ‖(w z).2‖ ≤ ‖z - a‖ ^ α (e a) := by
  refine exists_forall_of_ends (fun m m' z hm h => ?_) (fun a ha haZ => ?_) (fun a ha => ?_) ?_
  · exact h.imp (le_trans (by gcongr)) (.imp (le_trans (by gcongr))
      fun ⟨a, ha, ha', h⟩ => ⟨a, ha, ha', h.trans' (by gcongr)⟩)
  · obtain ⟨_, _, M, hM, h⟩ := eventually_norm_snd hw ha haZ
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inl ((inv_mul_le_one₀ hM).2 hz.2)⟩
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_end ha (hα _)
    refine ⟨M⁻¹, inv_pos.2 hM, ?_⟩
    obtain h0 | h0 := lt_or_ge (α (e a)) 0
    · exact h.mono fun z hz => .inr (.inr ⟨a, ha, h0, (inv_mul_le_iff₀ hM).2 hz.2⟩)
    · filter_upwards [h, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (a : ℂ) one_pos)] with z hz hz1
      refine .inl ((inv_mul_le_one₀ hM).2 (hz.2.trans ?_))
      exact mul_le_of_le_one_right hM.le (Real.rpow_le_one (norm_nonneg _)
        (mem_ball_iff_norm.1 hz1).le h0)
  · obtain ⟨_, _, M, hM, h⟩ := hw.norm_bounds_top (hα _)
    exact ⟨M⁻¹, inv_pos.2 hM, h.mono fun z hz => .inr (.inl ((inv_mul_le_iff₀ hM).2 hz.2))⟩

/-- Covectors of near points have nearly the same length. -/
theorem norm_bounds_of_relDist {x y : Phase} (hy : y.2 ≠ 0) (h : relDist x y ≤ 1 / 2) :
    1 / 2 * ‖y.2‖ ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ 2 * ‖y.2‖ := by
  have h1 := (norm_snd_sub_le hy x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h2 := norm_sub_norm_le x.2 y.2
  have h3 := norm_sub_norm_le y.2 x.2
  rw [norm_sub_rev] at h3
  constructor <;> linarith [norm_nonneg y.2]

private theorem le_max_mul {k K x y z : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (h : k * x ≤ y ∧ y ≤ K * x)
    (h' : 1 / 2 * y ≤ z ∧ z ≤ 2 * y) :
    z ≤ max (2 * K) (2 * k⁻¹) * x ∧ x ≤ max (2 * K) (2 * k⁻¹) * z := by
  have hz : 0 ≤ z := (mul_nonneg one_half_pos.le ((mul_nonneg hk.le hx).trans h.1)).trans h'.1
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hk]
    linarith

namespace IsDiscChain

variable [Finite κ] {m : ℕ} {lev : κ → Fin (m + 1)} {T : ℕ → Target} {a : ℕ → κ → ℝ}
  {u : ℕ → ℂ → Phase} {c : ν} {e : κ → ν} {T' : Fin (m + 1) → Target} {b : κ → ℝ} {x : Fin m → ℝ}
  {g : Fin m → ν} {w : Fin (m + 1) → ℂ → Phase} {q t s : ℕ → Fin (m + 1) → ℝ}
  (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (hS : IsSetting 𝒯 L R V)
  (hα : ∀ i, IsConicMap L (V.map i) (α i)) (i : Fin m)

include h hS hα

/-- **The covectors at a half circle** between two discs of a chain, seen from the disc outside. -/
theorem exists_norm_bounds_castSucc : ∃ M > 0, ∀ᶠ n in atTop,
    s n i.castSucc * ‖(u n (q n i.succ + chainRadius t n i * Complex.I)).2‖ ≤
      M * (chainRadius t n i / t n i.castSucc) ^ α (g i) ∧
    (chainRadius t n i / t n i.castSucc) ^ α (g i) ≤
      M * (s n i.castSucc * ‖(u n (q n i.succ + chainRadius t n i * Complex.I)).2‖) := by
  obtain ⟨t₀, ht₀, h1⟩ := (h.tendstoDisc hS i.castSucc le_rfl).near_point
  obtain ⟨-, Z, e', hZ, he', hc⟩ := h.isEndDisc_part i.castSucc
  have hx : x i ∈ Z := hZ.le ⟨.inr ⟨i, rfl⟩, rfl⟩
  have hg : e' (x i) = g i := he' (.inr ⟨i, rfl⟩)
  obtain ⟨k, hk, K, hK, h2⟩ := hc.norm_bounds_end hx (hα _)
  rw [hg] at h2
  have h3 : Tendsto (fun n => (x i + (chainRadius t n i / t n i.castSucc : ℝ) * Complex.I : ℂ))
      atTop (𝓝[upperHalf \ {(x i : ℂ)}] (x i : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => ?_⟩
    · simpa using (((Complex.continuous_ofReal.tendsto 0).comp (h.tendsto_radius i).1).mul_const
        Complex.I).const_add (x i : ℂ)
    · have := div_pos (h.radius_pos n i) (h.unit_pos n i.castSucc)
      exact ⟨by simpa [upperHalf] using this.le, fun h0 => this.ne' (by
        simpa using congrArg Complex.im h0)⟩
  have h4 : ∀ᶠ n in atTop, ∀ j : Fin m, j.succ = i.castSucc →
      (|x i| + 2) * t n i.castSucc < chainRadius t n j := eventually_all.2 fun j =>
    eventually_all.2 fun hj => (h.eventually_radius j (|x i| + 2)).mono fun n hn => hj ▸ hn.1
  refine ⟨max (2 * K) (2 * k⁻¹), by positivity, ?_⟩
  filter_upwards [h1 (1 / 2) one_half_pos, h3.eventually h2, h4,
    (h.tendsto_radius i).1.eventually_le_const ht₀,
    (h.tendsto_radius i).1.eventually_le_const one_pos,
    (h.tendsto_centre i).abs.eventually_lt_const (lt_add_one |x i|)] with n h1 h2 h4 h5 h6 h7
  have ht := h.unit_pos n i.castSucc
  have hr := h.radius_pos n i
  set y : ℂ := ((q n i.succ - q n i.castSucc) / t n i.castSucc : ℝ) +
    (chainRadius t n i / t n i.castSucc : ℝ) * Complex.I with hy
  have h8 : (q n i.castSucc + t n i.castSucc * y : ℂ) =
      q n i.succ + chainRadius t n i * Complex.I := by
    have := Complex.ofReal_ne_zero.2 ht.ne'
    rw [hy]
    push_cast
    field_simp
    ring
  have h9 : y - ((q n i.succ - q n i.castSucc) / t n i.castSucc : ℝ) + x i =
      x i + (chainRadius t n i / t n i.castSucc : ℝ) * Complex.I := by
    rw [hy]
    ring
  have h10 : ‖(chainRadius t n i / t n i.castSucc : ℝ) * Complex.I‖ =
      chainRadius t n i / t n i.castSucc := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (div_pos hr ht).le]
  have h11 := h1 (.inr ⟨i, rfl⟩) y ⟨?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ ?_
  · rw [h8] at h11
    change relDist _ (w i.castSucc
      (y - ((q n i.succ - q n i.castSucc) / t n i.castSucc : ℝ) + x i)) ≤ 1 / 2 at h11
    rw [h9] at h11
    rw [add_sub_cancel_left, h10] at h2
    have h12 := norm_bounds_of_relDist (norm_pos_iff.1 ((h2.1.trans_lt' (by positivity)))) h11
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (h.factor_pos n _).le] at h12
    exact le_max_mul hk (Real.rpow_nonneg (div_pos hr ht).le _) h2 h12
  · simpa [hy, upperHalf] using (div_pos hr ht).le
  · rw [h8] at hj
    simpa [hr.ne'] using congrArg Complex.im hj
  · have h11 := norm_add_le (((q n i.succ - q n i.castSucc) / t n i.castSucc : ℝ) : ℂ)
      ((chainRadius t n i / t n i.castSucc : ℝ) * Complex.I)
    rw [Complex.norm_real, Real.norm_eq_abs, h10] at h11
    rw [one_mul, mul_comm]
    refine le_trans ?_ (h4 j hj).le
    gcongr
    linarith
  · obtain rfl := Fin.castSucc_injective _ hj
    rw [h8, add_sub_cancel_left, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg hr.le]
  · refine (congrArg norm ?_).trans_le (h10.trans_le h5)
    exact add_sub_cancel_left _ _

/-- **The covectors at a half circle** between two discs of a chain, seen from the disc inside. -/
theorem exists_norm_bounds_succ : ∃ M > 0, ∀ᶠ n in atTop,
    s n i.succ * ‖(u n (q n i.succ + chainRadius t n i * Complex.I)).2‖ ≤
      M * (chainRadius t n i / t n i.succ) ^ α (g i) ∧
    (chainRadius t n i / t n i.succ) ^ α (g i) ≤
      M * (s n i.succ * ‖(u n (q n i.succ + chainRadius t n i * Complex.I)).2‖) := by
  obtain ⟨-, Z, e', hZ, he', hc⟩ := h.isEndDisc_part i.succ
  rw [Fin.cons_succ] at hc
  obtain ⟨k, hk, K, hK, h2⟩ := hc.norm_bounds_top (hα (g i))
  have h1 (n : ℕ) : 0 < chainRadius t n i / t n i.succ :=
    div_pos (h.radius_pos n i) (h.unit_pos n _)
  have h3 (n : ℕ) : ‖(chainRadius t n i / t n i.succ : ℝ) * Complex.I‖ =
      chainRadius t n i / t n i.succ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (h1 n).le]
  have h4 : Tendsto (fun n => ((chainRadius t n i / t n i.succ : ℝ) * Complex.I : ℂ)) atTop
      (cobounded ℂ ⊓ 𝓟 upperHalf) := tendsto_inf.2
    ⟨tendsto_norm_atTop_iff_cobounded.1 ((h.tendsto_radius i).2.congr fun n => (h3 n).symm),
      tendsto_principal.2 (.of_forall fun n => by simpa [upperHalf] using (h1 n).le)⟩
  have h5 : ∀ᶠ n in atTop, ∀ j : Fin m, j.castSucc = i.succ →
      chainRadius t n j ≤ chainRadius t n i :=
    eventually_all.2 fun j => eventually_all.2 fun hj => by
      filter_upwards [h.eventually_radius i 1, h.eventually_radius j 1] with n h6 h7
      rw [hj] at h7
      linarith [h6.1, h7.2]
  refine ⟨max (2 * K) (2 * k⁻¹), by positivity, ?_⟩
  filter_upwards [(h.tendstoDisc hS i.succ le_rfl).near 1 one_pos (1 / 2) one_half_pos,
    h4.eventually h2, h5, (h.tendsto_radius i).2.eventually_ge_atTop 1] with n h6 h2 h5 h7
  have ht := h.unit_pos n i.succ
  have hr := h.radius_pos n i
  have h8 : (q n i.succ + t n i.succ * ((chainRadius t n i / t n i.succ : ℝ) * Complex.I) : ℂ) =
      q n i.succ + chainRadius t n i * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ ht.ne']
  have h11 := h6 ((chainRadius t n i / t n i.succ : ℝ) * Complex.I)
    ⟨?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ fun j => ?_
  · rw [h8] at h11
    rw [h3] at h2
    have h12 := norm_bounds_of_relDist (norm_pos_iff.1 (h2.1.trans_lt'
      (mul_pos hk (Real.rpow_pos_of_pos (h1 n) _)))) h11
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (h.factor_pos n _).le] at h12
    exact le_max_mul hk (Real.rpow_nonneg (h1 n).le _) h2 h12
  · simpa [upperHalf] using (h1 n).le
  · rw [h8] at hj
    simpa [hr.ne'] using congrArg Complex.im hj
  · obtain rfl := Fin.succ_injective _ hj
    rw [h3, one_mul, mul_div_cancel₀ _ ht.ne']
  · rw [h8, one_mul]
    refine (h5 j hj).trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq' ?_))
    simp
  · refine (h7.trans (le_abs_self _)).trans ((Complex.abs_im_le_norm _).trans_eq' ?_)
    simp

/-- **The covectors of the disc inside** are small at the half circle, if those of the disc outside
tend to zero at the puncture. -/
theorem tendsto_outer_div (hg : 0 < α (g i)) {δ : ℝ} (hδ : 0 < δ) (hs : ∀ n, δ ≤ s n i.castSucc) :
    Tendsto (fun n => (chainRadius t n i / t n i.succ) ^ α (g i) / s n i.succ) atTop (𝓝 0) := by
  obtain ⟨M, hM, h1⟩ := h.exists_norm_bounds_castSucc hS hα i
  obtain ⟨M', hM', h2⟩ := h.exists_norm_bounds_succ hS hα i
  have h3 := ((h.tendsto_radius i).1.rpow_const (.inr hg.le)).const_mul (M' * (M / δ))
  rw [Real.zero_rpow hg.ne', mul_zero] at h3
  refine squeeze_zero' (.of_forall fun n => div_nonneg (Real.rpow_nonneg (div_pos (h.radius_pos n i)
    (h.unit_pos n _)).le _) (h.factor_pos n _).le) ?_ h3
  filter_upwards [h1, h2] with n h1 h2
  have h4 := h.factor_pos n i.succ
  rw [div_le_iff₀ h4]
  refine h2.2.trans ?_
  rw [mul_assoc M', mul_assoc M', mul_comm _ (s n i.succ)]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
  exact (mul_le_mul_of_nonneg_right (hs n) (norm_nonneg _)).trans h1.1

/-- **The covectors of the disc outside** are small at the half circle, if those of the disc inside
tend to zero at infinity. -/
theorem tendsto_inner_div (hg : α (g i) < 0) {δ : ℝ} (hδ : 0 < δ) (hs : ∀ n, δ ≤ s n i.succ) :
    Tendsto (fun n => (chainRadius t n i / t n i.castSucc) ^ α (g i) / s n i.castSucc) atTop
      (𝓝 0) := by
  obtain ⟨M, hM, h1⟩ := h.exists_norm_bounds_castSucc hS hα i
  obtain ⟨M', hM', h2⟩ := h.exists_norm_bounds_succ hS hα i
  have h3 := ((tendsto_rpow_neg_atTop (neg_pos.2 hg)).comp (h.tendsto_radius i).2).const_mul
    (M * (M' / δ))
  rw [mul_zero] at h3
  refine squeeze_zero' (.of_forall fun n => div_nonneg (Real.rpow_nonneg (div_pos (h.radius_pos n i)
    (h.unit_pos n _)).le _) (h.factor_pos n _).le) ?_ h3
  filter_upwards [h1, h2] with n h1 h2
  have h4 := h.factor_pos n i.castSucc
  rw [div_le_iff₀ h4]
  refine h1.2.trans ?_
  rw [mul_assoc M, mul_assoc M, mul_comm _ (s n i.castSucc)]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ, Function.comp_apply, neg_neg]
  exact (mul_le_mul_of_nonneg_right (hs n) (norm_nonneg _)).trans h2.1

omit hα in
/-- **Short covectors.**  At a disc of a chain far below its neighbours, at whose free punctures the
covectors tend to zero, all covectors are short. -/
theorem eventually_norm_lt (hs : Tendsto (fun n => s n i.succ) atTop atTop) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : ∀ n, ∀ l ≠ i.succ, δ ≤ s n l) (hg : 0 < V.action (g i))
    (he : ∀ j, lev j = i.succ → 0 < V.action (e j))
    (hg' : ∀ l : Fin m, l.castSucc = i.succ → V.action (g l) < 0) {Λ ε : ℝ} (hΛ : 1 ≤ Λ)
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, (∀ j, z ≠ a n j) →
      ‖z - q n i.succ‖ ≤ Λ * chainRadius t n i → (∀ l : Fin m, l.castSucc = i.succ →
        chainRadius t n l ≤ Λ * ‖z - q n l.succ‖) → ‖(u n z).2‖ < ε := by
  obtain ⟨α, hα⟩ := hS.exists_isConicMap hS.exists_exponent_pos
  have hα₀ {i} (hi : 0 < V.action i) : 0 < α i := pos_of_mul_pos_left (hα i).1 hi.le
  have hα₁ {i} (hi : V.action i < 0) : α i < 0 := neg_of_mul_pos_left (hα i).1 hi.le
  have hd := h.tendstoDisc hS i.succ hΛ
  have hend := h.isEndDisc_part i.succ
  have := hend.finite
  obtain ⟨d, hd₀, h1⟩ := hd.exists_near hend.1
  obtain ⟨-, Z, e', hZ, he', hc⟩ := hend
  rw [Fin.cons_succ] at hc
  obtain ⟨k, hk, h2⟩ := hc.exists_norm_le_of_ends fun i => (hα i).2
  have h3 := h.tendsto_outer_div hS (fun i => (hα i).2) i (hα₀ hg) hδ fun n =>
    hδ' n _ i.castSucc_lt_succ.ne
  have h4 : ∀ᶠ n in atTop, ∀ l : Fin m, l.castSucc = i.succ → 2 / k * (Λ⁻¹ ^ α (g l) *
      ((chainRadius t n l / t n i.succ) ^ α (g l) / s n i.succ)) < ε ∧
        chainRadius t n l / t n i.succ ≤ d :=
    eventually_all.2 fun l => eventually_all.2 fun hl => by
      have h5 := ((h.tendsto_inner_div hS (fun i => (hα i).2) l (hα₁ (hg' l hl)) hδ fun n =>
        hδ' n _ (hl ▸ l.castSucc_lt_succ.ne')).const_mul (Λ⁻¹ ^ α (g l))).const_mul (2 / k)
      rw [mul_zero, mul_zero, hl] at h5
      have h6 := (h.tendsto_radius l).1
      rw [hl] at h6
      exact (h5.eventually_lt_const hε).and (h6.eventually_le_const hd₀)
  have h5 := (h3.const_mul ((2 * Λ) ^ α (g i))).const_mul (2 / k)
  rw [mul_zero, mul_zero] at h5
  have h6 := (tendsto_const_nhds (x := 2 / k)).div_atTop hs
  filter_upwards [h1 (1 / 2) one_half_pos, h4, h5.eventually_lt_const hε, h6.eventually_lt_const hε,
    (h.tendsto_radius i).2.eventually_ge_atTop 1] with n h1 h4 h5 h6 h7 z hz hza hzi hzl
  have ht := h.unit_pos n i.succ
  have hs := h.factor_pos n i.succ
  have hr := h.radius_pos n i
  set y : ℂ := (z - q n i.succ) / t n i.succ with hy
  have h8 : (q n i.succ + t n i.succ * y : ℂ) = z := by
    rw [hy, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]
  have h9 : ‖y‖ = ‖z - q n i.succ‖ / t n i.succ := by
    rw [hy, norm_div, Complex.norm_of_nonneg ht.le]
  have h10 := h1 y ⟨?_, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨x', hx', hyd, hyw⟩ := h10
    rw [h8] at hyw
    have h10 : y + x' ∈ upperHalf := by
      simpa [upperHalf, hy, Complex.div_ofReal_im] using div_nonneg hz ht.le
    have h11 (p : ℝ) : ‖y - ((p - q n i.succ) / t n i.succ : ℝ)‖ = ‖z - p‖ / t n i.succ := by
      rw [hy, Complex.ofReal_div, Complex.ofReal_sub, ← sub_div, sub_sub_sub_cancel_right, norm_div,
        Complex.norm_of_nonneg ht.le]
    have h12 : ∀ b ∈ Z, y + x' ≠ (b : ℂ) := fun b' hb' h0 => by
      obtain ⟨j, rfl⟩ := hZ.ge hb'
      have h12 := hyd j
      rw [h0, sub_self, norm_zero] at h12
      have h13 {p : ℝ} (hp : ‖y - ((p - q n i.succ) / t n i.succ : ℝ)‖ ≤ 0) : ‖z - p‖ = 0 := by
        rw [h11, div_le_iff₀ ht, zero_mul] at hp
        exact hp.antisymm (norm_nonneg _)
      have h14 := (min_le_iff.1 h12).resolve_left hd₀.not_ge
      rcases j with j | ⟨l, hl⟩
      · exact hza j (sub_eq_zero.1 (norm_eq_zero.1 (h13 h14)))
      · exact (h.radius_pos n l).not_ge ((hzl l hl).trans_eq (by rw [h13 h14, mul_zero]))
    have h13 := (norm_bounds_of_relDist (hc.mapsTo ⟨h12, h10⟩) hyw).2
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le] at h13
    have h14 {C C' : ℝ} (hC : 2 / k * (C * (C' / s n i.succ)) < ε)
        (hkC : k * ‖(w i.succ (y + x')).2‖ ≤ C * C') : ‖(u n z).2‖ < ε := by
      refine lt_of_le_of_lt ?_ hC
      rw [← mul_div_assoc, div_mul_div_comm, le_div_iff₀' (by positivity)]
      nlinarith
    obtain h15 | h15 | ⟨b', hb', h15, h16⟩ := h2 _ h10 h12
    · exact h14 (C := 1) (C' := 1) (by rwa [one_mul, ← mul_div_assoc, mul_one]) (by rwa [mul_one])
    · refine h14 h5 (h15.trans ?_)
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (hα₀ hg).le
      have h16 := norm_add_le y (x' : ℂ)
      rw [h9, Complex.norm_real, Real.norm_eq_abs] at h16
      have h17 := div_le_div_of_nonneg_right hzi ht.le
      rw [mul_div_assoc] at h17
      nlinarith
    · obtain ⟨j, rfl⟩ := hZ.ge hb'
      rw [he'] at h15 h16
      rcases j with j | ⟨l, hl⟩
      · exact (h15.not_gt (hα₀ (he j j.2))).elim
      · refine h14 (h4 l hl).1 (h16.trans ?_)
        have hl' := h.radius_pos n l
        have hΛ₀ := inv_pos.2 (one_pos.trans_le hΛ)
        rw [← Real.mul_rpow hΛ₀.le (by positivity)]
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ h15.le
        refine le_trans (le_min ?_ ((h11 _).ge.trans' ?_)) (hyd (.inr ⟨l, hl⟩))
        · exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hΛ)).trans (h4 l hl).2
        · rw [← mul_div_assoc]
          gcongr
          exact (inv_mul_le_iff₀ (one_pos.trans_le hΛ)).2 (hzl l hl)
  · change 0 ≤ ((z - q n i.succ) / t n i.succ : ℂ).im
    rw [Complex.div_ofReal_im]
    exact div_nonneg (by simpa [upperHalf] using hz) ht.le
  · rw [h8]
    exact hza j
  · obtain rfl := Fin.succ_injective _ hj
    rwa [h9, mul_div_cancel₀ _ ht.ne']
  · rw [h8]
    exact hzl j hj

end IsDiscChain

end KnotContact.Compactness

end
