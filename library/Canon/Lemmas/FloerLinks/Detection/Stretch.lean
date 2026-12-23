/-
Lemmas only: a flow along a band of a level surface away from the zeros of a function.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Stretching along a band

On a compact level surface let a second function rise, along directions in which a third does not
fall, wherever the third is small, and let it have the sign of the third elsewhere.  A flow of
space then keeps the level sets of the first function and the zeros of the second, keeps each
coordinate outside the set in which the directions may move it, and in the end takes every compact
part of the surface free of these zeros to where the third function is large.

## Main results

* `FloerLinks.Detection.exists_stretchFlow`
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold NNReal

namespace FloerLinks.Detection

variable {n : ℕ} {H S β : EuclideanSpace ℝ (Fin n) → ℝ} {O : Set (EuclideanSpace ℝ (Fin n))}
  {c b : ℝ} {J : Fin n → Set ℝ}

/-- Near a point with a direction along the surface there is a field of such directions. -/
theorem exists_local_direction (hH : ContDiff ℝ ∞ H) (hS : ContDiff ℝ ∞ S) (hO : IsOpen O)
    (hβ : ContDiffOn ℝ ∞ β O) (hJ : ∀ i, IsOpen (J i)) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ O)
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ∀ i, z i ∉ J i → u i = 0) (hu' : fderiv ℝ H z u ≠ 0)
    (hw : ∀ i, z i ∉ J i → w i = 0) (hHw : fderiv ℝ H z w = 0) (hSw : 0 < fderiv ℝ S z w)
    (hβw : 0 ≤ fderiv ℝ β z w) {η : ℝ} (hη : 0 < η) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ O ∧ ∃ v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ ∞ v U ∧ ∀ y ∈ U, (∀ i, y i ∉ J i → v y i = 0) ∧ fderiv ℝ H y (v y) = 0 ∧
        1 / 2 < fderiv ℝ S y (v y) ∧ -η < fderiv ℝ β y (v y) := by
  set a := (fderiv ℝ S z w)⁻¹ • w with ha
  let v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
    a - (fderiv ℝ H y a / fderiv ℝ H y u) • u
  have hd : ∀ x, ContDiff ℝ ∞ fun y => fderiv ℝ H y x := fun x =>
    (hH.fderiv_right le_rfl).clm_apply contDiff_const
  have hv : ∀ y, fderiv ℝ H y u ≠ 0 → ContDiffAt ℝ ∞ v y := fun y hy =>
    contDiffAt_const.sub (((hd a).contDiffAt.div (hd u).contDiffAt hy).smul contDiffAt_const)
  have hva : v z = a := by simp [v, a, hHw]
  have hnear : ∀ i, ∀ᶠ y in 𝓝 z, y i ∉ J i → z i ∉ J i := fun i => by
    by_cases hi : z i ∈ J i
    · have hev : ∀ᶠ y in 𝓝 z, y i ∈ J i :=
        ((hJ i).preimage (EuclideanSpace.proj i (𝕜 := ℝ)).continuous).mem_nhds hi
      exact hev.mono fun y hy h => absurd hy h
    · exact Eventually.of_forall fun _ _ => hi
  have hS' : ∀ᶠ y in 𝓝 z, 1 / 2 < fderiv ℝ S y (v y) :=
    continuousAt_const.eventually_lt
      (((hS.fderiv_right le_rfl).contDiffAt.clm_apply (hv z hu')).continuousAt
        (n := (∞ : WithTop ℕ∞)))
      (by rw [hva, ha, map_smul, smul_eq_mul, inv_mul_cancel₀ hSw.ne']; norm_num)
  have hβ' : ∀ᶠ y in 𝓝 z, -η < fderiv ℝ β y (v y) :=
    continuousAt_const.eventually_lt
      ((((hβ.fderiv_of_isOpen hO le_rfl).contDiffAt (hO.mem_nhds hz)).clm_apply
        (hv z hu')).continuousAt)
      (by
        rw [hva, ha, map_smul, smul_eq_mul]
        exact (neg_lt_zero.2 hη).trans_le (mul_nonneg (inv_nonneg.2 hSw.le) hβw))
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1
    (((eventually_all.2 hnear).and (hS'.and hβ')).and
      (((hd u).continuous.continuousAt.eventually_ne hu').and (hO.mem_nhds hz)))
  refine ⟨U, hUo, hzU, fun y hy => (hU y hy).2.2, v,
    fun y hy => (hv y (hU y hy).2.1).contDiffWithinAt, fun y hy => ?_⟩
  obtain ⟨⟨hsupp, hSv, hβv⟩, hne, -⟩ := hU y hy
  refine ⟨fun i hi => ?_, ?_, hSv, hβv⟩
  · simp [v, a, hw i (hsupp i hi), hu i (hsupp i hi)]
  · simp [v, hne]

/-- **Stretching along a band.**  The band is where the third function is at most `b` in absolute
value on the level surface; each axis may be moved only where the coordinate is in its set. -/
theorem exists_stretchFlow (hH : ContDiff ℝ ∞ H) (hS : ContDiff ℝ ∞ S)
    (hsurf : IsCompact {y | H y = 0}) (hO : IsOpen O) (hβ : ContDiffOn ℝ ∞ β O) (hcb : c < b)
    (hJ : ∀ i, IsOpen (J i)) (hband : IsCompact {y | H y = 0 ∧ |β y| ≤ b})
    (hbandO : {y | H y = 0 ∧ |β y| ≤ b} ⊆ O)
    (hside : ∀ y, H y = 0 → b < |β y| → 0 < S y * β y)
    (hdir : ∀ y, H y = 0 → |β y| ≤ b → ∃ u w : EuclideanSpace ℝ (Fin n),
      (∀ i, y i ∉ J i → u i = 0) ∧ fderiv ℝ H y u ≠ 0 ∧ (∀ i, y i ∉ J i → w i = 0) ∧
        fderiv ℝ H y w = 0 ∧ 0 < fderiv ℝ S y w ∧ 0 ≤ fderiv ℝ β y w) :
    ∃ D : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => D p.1 p.2) ∧ (∀ y, D 0 y = y) ∧
      (∀ s t y, D (s + t) y = D s (D t y)) ∧
      (∃ C, IsCompact C ∧ ∀ t, ∀ y ∉ C, D t y = y) ∧
      (∀ t y, H (D t y) = H y) ∧ (∀ t y, S y = 0 → D t y = y) ∧
      (∀ t y, (0 < S (D t y) ↔ 0 < S y) ∧ (S (D t y) = 0 ↔ S y = 0)) ∧
      (∀ t y i, y i ∉ J i → D t y i = y i) ∧
      ∀ R, IsCompact R → R ⊆ {y | H y = 0 ∧ S y ≠ 0} →
        ∃ T₀, ∀ T ≥ T₀, ∀ y ∈ R, c < |β (D T y)| := by
  classical
  -- a bound for the second function on the surface and the allowed fall of the third
  obtain ⟨B, hB⟩ := hsurf.exists_bound_of_continuousOn hS.continuous.continuousOn
  simp only [Real.norm_eq_abs] at hB
  set M := |B| + 1
  have hM : 0 < M := by positivity
  have hSM : ∀ y, H y = 0 → |S y| ≤ M := fun y hy => (hB y hy).trans (by
    linarith [le_abs_self B])
  set η := (b - c) / (4 * M) with hη_def
  have hη : 0 < η := div_pos (sub_pos.2 hcb) (by positivity)
  -- the field
  choose! u w hu hu' hw hHw hSw hβw using hdir
  choose! U hUo hzU hUO v hv hvU using fun y (hy : y ∈ {y | H y = 0 ∧ |β y| ≤ b}) =>
    exists_local_direction hH hS hO hβ hJ (hbandO hy) (hu y hy.1 hy.2) (hu' y hy.1 hy.2)
      (hw y hy.1 hy.2) (hHw y hy.1 hy.2) (hSw y hy.1 hy.2) (hβw y hy.1 hy.2) hη
  obtain ⟨L, hL, hbandL, hLU⟩ := exists_compact_between hband
    (isOpen_biUnion hUo : IsOpen (⋃ y ∈ {y | H y = 0 ∧ |β y| ≤ b}, U y))
    fun y hy => mem_biUnion hy (hzU y hy)
  set Q : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) := fun y => {x | y ∈ L →
    (∀ i, y i ∉ J i → x i = 0) ∧ fderiv ℝ H y x = 0 ∧
      1 / 2 < fderiv ℝ S y x ∧ -η < fderiv ℝ β y x}
  have hQ : ∀ y, Convex ℝ (Q y) := fun y x hx x' hx' s t hs ht hst hy => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hx hy
    obtain ⟨h₁', h₂', h₃', h₄'⟩ := hx' hy
    refine ⟨fun i hi => by simp [h₁ i hi, h₁' i hi], by simp [h₂, h₂'], ?_, ?_⟩ <;>
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    · rcases hs.eq_or_lt with rfl | hs'
      · simp only [zero_add] at hst
        rw [hst]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h₃ hs', mul_le_mul_of_nonneg_left h₃'.le ht]
    · rcases hs.eq_or_lt with rfl | hs'
      · simp only [zero_add] at hst
        rw [hst]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h₄ hs', mul_le_mul_of_nonneg_left h₄'.le ht]
  obtain ⟨W, hW⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) hQ fun x₀ => by
    by_cases hx₀ : x₀ ∈ L
    · obtain ⟨y, hy, hxU⟩ := mem_iUnion₂.1 (hLU hx₀)
      exact ⟨U y, (hUo y hy).mem_nhds hxU, v y, (hv y hy).contMDiffOn,
        fun z hz _ => hvU y hy z hz⟩
    · exact ⟨Lᶜ, hL.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0, contMDiffOn_const,
        fun z hz h => absurd h hz⟩
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (n := (⊤ : ℕ∞)) hband.isClosed hbandL
  set X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => (χ y * S y) • W y
  have hX : ContDiff ℝ ∞ X := (χ.contMDiff.contDiff.mul hS).smul W.contMDiff.contDiff
  have hXL : ∀ y ∉ L, X y = 0 := fun y hy => by simp [X, hχ0 y hy]
  have hXsupp : HasCompactSupport X := HasCompactSupport.intro hL hXL
  obtain ⟨D, hD, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hX hXsupp
  -- along the field
  have hHX : ∀ y, fderiv ℝ H y (X y) = 0 := fun y => by
    by_cases hy : y ∈ L
    · simp [X, (hW y hy).2.1]
    · simp [hXL y hy]
  have hHd : ∀ t y, HasDerivAt (fun s => H (D s y)) 0 t := fun t y => by
    have h := (hH.differentiable (by simp) (D t y)).hasFDerivAt.comp_hasDerivAt t (hd t y)
    rwa [hHX] at h
  have hHconst : ∀ t y, H (D t y) = H y := fun t y => by
    have h := is_const_of_deriv_eq_zero (fun s => (hHd s y).differentiableAt)
      (fun s => (hHd s y).deriv) t 0
    rwa [h0] at h
  have hS0 : ∀ t y, S y = 0 → D t y = y := fun t y hy => hfix t y (by simp [X, hy])
  have hinv : ∀ t y, D (-t) (D t y) = y := fun t y => by rw [← hadd, neg_add_cancel, h0]
  have hne : ∀ t y, S y ≠ 0 → S (D t y) ≠ 0 := fun t y hy h => by
    have h1 := hS0 (-t) _ h
    rw [hinv] at h1
    exact hy (h1 ▸ h)
  have hSc : ∀ y, Continuous fun s => S (D s y) := fun y =>
    hS.continuous.comp (hD.continuous.comp (continuous_id.prodMk continuous_const))
  have hsgn : ∀ t y, (0 < S (D t y) ↔ 0 < S y) ∧ (S (D t y) = 0 ↔ S y = 0) := fun t y => by
    refine ⟨?_, not_iff_not.1 ⟨fun h hy => h (by rw [hS0 t y hy]; exact hy), fun h => hne t y h⟩⟩
    constructor <;> intro hpos <;> by_contra hle <;> rw [not_lt] at hle
    · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hSc y).continuousOn
        (show (0 : ℝ) ∈ uIcc (S (D 0 y)) (S (D t y)) from by
          rw [h0]; exact Icc_subset_uIcc ⟨hle, hpos.le⟩)
      have := hS0 t y (by by_contra hy; exact hne s y hy hs)
      rw [this] at hpos
      exact hle.not_gt hpos
    · obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (hSc y).continuousOn
        (show (0 : ℝ) ∈ uIcc (S (D 0 y)) (S (D t y)) from by
          rw [h0]; exact Icc_subset_uIcc' ⟨hle, hpos.le⟩)
      exact hne s y hpos.ne' hs
  refine ⟨D, hD, h0, hadd, ⟨L, hL, fun t y hy => hfix t y (hXL y hy)⟩, hHconst, hS0, hsgn,
    fun t y i hi => ?_, fun R hR hRsub => ?_⟩
  · -- the field with that component removed has the same orbit
    let l : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ _ -
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i (1 : ℝ))
    have hl : ∀ x, l x i = 0 := fun x => by simp [l]
    have hlsupp : HasCompactSupport fun x => l (X x) := hXsupp.comp_left (map_zero l)
    obtain ⟨D', -, h0', hd', -, -⟩ := SmoothFlow.exists_contDiff_flow
      (l.contDiff.comp hX) hlsupp
    have hcoord : ∀ s, HasDerivAt (fun r => D' r y i) 0 s := fun s => by
      have h := (EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt s (hd' s y)
      exact h.congr_deriv (hl _)
    have hstay : ∀ s, D' s y i = y i := fun s => by
      rw [is_const_of_deriv_eq_zero (fun r => (hcoord r).differentiableAt)
        (fun r => (hcoord r).deriv) s 0, h0']
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hXsupp hX (by simp)
    have hsol : LipschitzFlow.IsSol (fun _ => X) fun s => D' s y := fun s => by
      refine (hd' s y).congr_deriv ?_
      have hzero : X (D' s y) i = 0 := by
        by_cases hy : D' s y ∈ L
        · simp [X, (hW _ hy).1 i (by rw [hstay]; exact hi)]
        · simp [hXL _ hy]
      simp [l, hzero]
    rw [show D t y = D' t y from congrFun (LipschitzFlow.IsSol.eq_of_eq (fun _ => hK)
      (fun s => hd s y) hsol (s := 0) (by simp [h0, h0'])) t, hstay]
  -- the stretch
  obtain ⟨δ, hδ, hδR⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ R, δ ≤ |S y| := by
    obtain rfl | hne' := R.eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨z, hz, hmin⟩ := hR.exists_isMinOn hne' hS.continuous.abs.continuousOn
      exact ⟨|S z|, abs_pos.2 (hRsub hz).2, fun y hy => hmin hy⟩
  refine ⟨2 * (M + 1) / δ, fun T hT y hy => ?_⟩
  obtain ⟨hyH, hyS⟩ := hRsub hy
  set σ : ℝ := if 0 < S y then 1 else -1
  have hσ : σ ^ 2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσS : ∀ t, 0 < σ * S (D t y) := fun t => by
    simp only [σ]
    split_ifs with h
    · simpa using (hsgn t y).1.2 h
    · have h' := hne t y hyS
      have : ¬0 < S (D t y) := fun hp => h ((hsgn t y).1.1 hp)
      nlinarith [lt_of_le_of_ne (not_lt.1 this) h']
  have habs : ∀ t, |S (D t y)| = σ * S (D t y) := fun t => by
    rw [← abs_of_pos (hσS t), abs_mul, show |σ| = 1 by simp only [σ]; split_ifs <;> norm_num,
      one_mul]
  have hstep : ∀ t, (D t y ∈ O ∨ X (D t y) = 0) ∧
      0 ≤ σ * fderiv ℝ S (D t y) (X (D t y)) ∧
      0 ≤ σ * (fderiv ℝ β (D t y) (X (D t y)) + 2 * η * fderiv ℝ S (D t y) (X (D t y))) ∧
      (|β (D t y)| ≤ b → σ * S (D t y) / 2 ≤ σ * fderiv ℝ S (D t y) (X (D t y))) := fun t => by
    set z := D t y with hz
    have hk : 0 ≤ χ z * (σ * S z) := mul_nonneg (hχI z).1 (hσS t).le
    by_cases hzL : z ∈ L
    · obtain ⟨-, -, h₃, h₄⟩ := hW z hzL
      obtain ⟨z₀, hz₀, hzU'⟩ := mem_iUnion₂.1 (hLU hzL)
      refine ⟨.inl (hUO z₀ hz₀ hzU'), ?_, ?_, fun hb => ?_⟩
      all_goals simp only [X, map_smul, smul_eq_mul]
      · rw [show σ * (χ z * S z * fderiv ℝ S z (W z)) = χ z * (σ * S z) * fderiv ℝ S z (W z) by
          ring]
        exact mul_nonneg hk (by linarith)
      · rw [show σ * (χ z * S z * fderiv ℝ β z (W z) + 2 * η * (χ z * S z * fderiv ℝ S z (W z))) =
          χ z * (σ * S z) * (fderiv ℝ β z (W z) + 2 * η * fderiv ℝ S z (W z)) by ring]
        exact mul_nonneg hk (by nlinarith [mul_lt_mul_of_pos_left h₃ hη])
      · have : χ z = 1 := hχ1.self_of_nhdsSet z ⟨(hHconst t y).trans hyH, hb⟩
        rw [this, show σ * (1 * S z * fderiv ℝ S z (W z)) = σ * S z * fderiv ℝ S z (W z) by ring]
        nlinarith [mul_lt_mul_of_pos_left h₃ (hσS t)]
    · refine ⟨.inr (hXL z hzL), ?_, ?_, fun hb => absurd
        (interior_subset (hbandL ⟨(hHconst t y).trans hyH, hb⟩)) hzL⟩
      all_goals simp [hXL z hzL]
  have hSd : ∀ t, HasDerivAt (fun s => σ * S (D s y))
      (σ * fderiv ℝ S (D t y) (X (D t y))) t := fun t =>
    ((hS.differentiable (by simp) (D t y)).hasFDerivAt.comp_hasDerivAt t (hd t y)).const_mul σ
  have hψd : ∀ t, HasDerivAt (fun s => σ * (β (D s y) + 2 * η * S (D s y)))
      (σ * (fderiv ℝ β (D t y) (X (D t y)) + 2 * η * fderiv ℝ S (D t y) (X (D t y)))) t := by
    intro t
    refine (HasDerivAt.add ?_ (((hS.differentiable (by simp) (D t y)).hasFDerivAt.comp_hasDerivAt t
      (hd t y)).const_mul (2 * η))).const_mul σ
    rcases (hstep t).1 with hzO | hz0
    · exact ((hβ.contDiffAt (hO.mem_nhds hzO)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t y)
    · -- a point at rest does not move
      have hrest : ∀ s, D s y = D t y := fun s => by
        have := hfix (s - t) (D t y) hz0
        rwa [← hadd, sub_add_cancel] at this
      rw [hz0, map_zero, show (fun s => β (D s y)) = fun _ => β (D t y) from
        funext fun s => by rw [hrest]]
      exact hasDerivAt_const t _
  have hψ : Monotone fun s => σ * (β (D s y) + 2 * η * S (D s y)) :=
    monotone_of_hasDerivAt_nonneg hψd fun t => (hstep t).2.2.1
  have hSmono : Monotone fun s => σ * S (D s y) :=
    monotone_of_hasDerivAt_nonneg hSd fun t => (hstep t).2.1
  -- the band is left before the time
  obtain ⟨t₁, ht₁, hout⟩ : ∃ t₁ ∈ Icc 0 T, b < |β (D t₁ y)| := by
    by_contra! hin
    have hTpos : 0 ≤ T := le_trans (by positivity) hT
    have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (f := fun s => σ * S (D s y) - δ / 2 * s)
      (f' := fun s => σ * fderiv ℝ S (D s y) (X (D s y)) - δ / 2)
      (fun s _ => ((hSd s).sub (by
        simpa using (hasDerivAt_id s).const_mul (δ / 2))).continuousAt.continuousWithinAt)
      (fun s _ => ((hSd s).sub (by
        simpa using (hasDerivAt_id s).const_mul (δ / 2))).hasDerivWithinAt) fun s hs => by
        have hs' := interior_subset hs
        have h1 := (hstep s).2.2.2 (hin s hs')
        have h2 : δ ≤ σ * S (D s y) := by
          refine le_trans ?_ (hSmono hs'.1)
          show δ ≤ σ * S (D 0 y)
          rw [← habs, h0]
          exact hδR y hy
        linarith
    have h3 := h (left_mem_Icc.2 hTpos) (right_mem_Icc.2 hTpos) hTpos
    simp only [h0, mul_zero, sub_zero] at h3
    have h4 : σ * S (D T y) ≤ M := (habs T).symm.trans_le (hSM _ ((hHconst T y).trans hyH))
    have h5 : 2 * (M + 1) ≤ δ * T := by
      rw [ge_iff_le, div_le_iff₀ hδ] at hT
      linarith
    have h6 := hσS 0
    rw [h0] at h6
    linarith
  have hsame := hside _ ((hHconst t₁ y).trans hyH) hout
  have hσβ : b < σ * β (D t₁ y) := by
    have h1 : 0 < σ * β (D t₁ y) := by
      have e : S (D t₁ y) * β (D t₁ y) = σ * S (D t₁ y) * (σ * β (D t₁ y)) := by
        linear_combination (-(S (D t₁ y) * β (D t₁ y))) * hσ
      rw [e] at hsame
      exact pos_of_mul_pos_right hsame (hσS t₁).le
    rw [← abs_of_pos h1, abs_mul, show |σ| = 1 by simp only [σ]; split_ifs <;> norm_num, one_mul]
    exact hout
  have hle : σ * (β (D t₁ y) + 2 * η * S (D t₁ y)) ≤ σ * (β (D T y) + 2 * η * S (D T y)) :=
    hψ ht₁.2
  have hpos := mul_pos (mul_pos two_pos hη) (hσS t₁)
  have hSb : σ * S (D T y) ≤ M := (habs T).symm.trans_le (hSM _ ((hHconst T y).trans hyH))
  have hηM : 4 * (η * M) = b - c := by rw [hη_def]; field_simp
  have : c < σ * β (D T y) := by nlinarith [mul_le_mul_of_nonneg_left hSb hη.le]
  calc c < σ * β (D T y) := this
    _ ≤ |σ * β (D T y)| := le_abs_self _
    _ = |β (D T y)| := by
      rw [abs_mul, show |σ| = 1 by simp only [σ]; split_ifs <;> norm_num, one_mul]

end FloerLinks.Detection

end
