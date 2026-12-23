/-
Nests and necks of buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarMotion
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Necks of buildings

The lower discs of a building fit into small half discs about the punctures of the upper one.  For
long necks the targets are those of the discs of the building, up to beyond the middle of the necks.

## Main results

* `KnotContact.Gluing.exists_forall_eventually`: choices with an accuracy that tends to zero.
* `KnotContact.Gluing.isNest_star`: the lower discs fit into the upper one.
* `KnotContact.Gluing.IsStar.eventually_agreeAlong`,
  `KnotContact.Gluing.IsStar.eventually_agreeAlong_lower`: the targets above and below the necks.
-/

open MeasureTheory Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact

theorem IsBoundedMap.mono {L : Set Phase} {X : Finset ℂ} {C C' : ℝ} {u : ℂ → Phase}
    (h : IsBoundedMap L X C u) (hC : C ≤ C') : IsBoundedMap L X C' u :=
  ⟨h.contDiffOn, h.fibre_ne_zero, fun z hz => (h.norm_le z hz).trans hC,
    fun z hz => (h.gradient_le z hz).trans hC, h.boundary⟩

namespace Gluing

open Compactness (Target Cylinders IsSetting HasCylinderEnds IsEndDisc relDist norm_snd_sub_le)
open ScaledHalfPlane (area)

section Mono

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

theorem Piece.IsFramed.mono {U Q : Type*} [DecidableEq U] [Fintype U] [Fintype Q] {P : Piece U Q}
    {w : ℂ → ℝ} {n n' : ℕ} {C C' M M' : ℝ} (h : P.IsFramed 𝒯 L N n C M w) (hn : n ≤ n')
    (hC : C ≤ C') (hM : M ≤ M') : P.IsFramed 𝒯 L N n' C' M' w where
  mem := h.mem
  isAdmissible := h.isAdmissible.mono hn hC
  isInvertible := h.isInvertible.mono hM
  isBoundedMap := h.isBoundedMap.mono hC
  isMotion := h.isMotion
  norm_part_le z := (h.norm_part_le z).trans hC
  eLpNorm_part_le j := (h.eLpNorm_part_le j).trans (ENNReal.ofReal_le_ofReal hC)

theorem IsGluedMap.mono {ι U Q : Type*} [Fintype ι] [DecidableEq U] {U' Q' : ι → Type*}
    [∀ i, DecidableEq (U' i)] {P₀ : Piece U Q} {P : ∀ i, Piece (U' i) (Q' i)} {x lam c : ι → ℝ}
    {r C Λ Λ' η η' δ : ℝ} {T : Target} {u : ℂ → Phase}
    (h : IsGluedMap L P₀ P x lam c r C Λ η δ T u) (hΛ : Λ' ≤ Λ) (hη : η ≤ η') :
    IsGluedMap L P₀ P x lam c r C Λ' η' δ T u where
  contDiffOn := h.contDiffOn
  boundary := h.boundary
  eq_outer := h.eq_outer
  eq_inner := h.eq_inner
  outer z hz hz' := (h.outer z hz fun i => (hz' i).trans_le' (by gcongr)).trans hη
  agree_outer z hz := h.agree_outer z ⟨hz.1, fun i => (hz.2 i).trans_le' (by gcongr)⟩
  inner i z hz hz' := (h.inner i z hz (hz'.trans_le (by gcongr))).trans hη
  agree_inner i z hz := h.agree_inner i z ⟨hz.1, hz.2.trans_le (by gcongr)⟩

end Mono

/-- Choices that exist for every accuracy from some time on can be made so that the accuracy tends
to zero. -/
theorem exists_forall_eventually {β : Type*} [Nonempty β] {P : ℝ → ℝ → β → Prop}
    (hmono : ∀ η η' s u, η ≤ η' → P η s u → P η' s u)
    (h : ∀ η > 0, ∀ᶠ s in atTop, ∃ u, P η s u) :
    ∃ u : ℝ → β, ∀ η > 0, ∀ᶠ s in atTop, P η s (u s) := by
  classical
  let Q : ℝ → ℕ → Prop := fun s n => ∃ u, P (1 / (n + 1)) s u
  have key : ∀ s, ∃ u, (∃ n, Q s n ∧ n ≤ ⌊s⌋₊) → P (1 / (Nat.findGreatest (Q s) ⌊s⌋₊ + 1)) s u :=
    fun s => by
    by_cases hs : ∃ n, Q s n ∧ n ≤ ⌊s⌋₊
    · obtain ⟨n, hn, hn'⟩ := hs
      obtain ⟨u, hu⟩ := Nat.findGreatest_spec hn' hn
      exact ⟨u, fun _ => hu⟩
    · exact ⟨Classical.arbitrary β, fun h => (hs h).elim⟩
  choose u hu using key
  refine ⟨u, fun η hη => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  filter_upwards [h (1 / (n + 1)) (by positivity), eventually_ge_atTop (n : ℝ)] with s hs hns
  have hn' : n ≤ ⌊s⌋₊ := Nat.le_floor hns
  refine hmono _ _ s _ ?_ (hu s ⟨n, hs, hn'⟩)
  refine le_trans ?_ hn.le
  have h1 : (n : ℝ) ≤ Nat.findGreatest (Q s) ⌊s⌋₊ := by exact_mod_cast Nat.le_findGreatest hn' hs
  gcongr

section Nest

variable {k n : ℕ}

/-- The lower discs fit into small half discs about the punctures of the upper one. -/
theorem isNest_star {ι : Type*} [Fintype ι] {k' n' : ι → ℕ} {D : MarkedDisc k n}
    {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} (hp : Function.Injective p)
    (hD : D.IsSpread) (hpoint : Function.Injective D.point) (hE : ∀ i, (E i).IsSpread) :
    ∀ᶠ r in 𝓝[>] 0, ∀ᶠ C in atTop,
      IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C := by
  obtain ⟨δ, hδ, K, hK, hK0, hδK⟩ := hD.isMotion_closedPiece.exists_scale
  have hρ := hD.radius_pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (lt_min (half_pos hρ) (by norm_num : (0 : ℝ) < 1 / 3)))]
    with r ⟨hr, hr'⟩
  obtain ⟨h1, h2, h3⟩ := by simpa only [lt_min_iff] using hr'
  have hmem (i : ι) : D.point (p i) ∈ Finset.univ.image D.point :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  choose K' hK' hKX hK0' using fun i => (hE i).isMotion_openPiece.support
  have hc1 : ∀ᶠ C in atTop, ∀ i, |D.point (p i)| ≤ C := eventually_all.2 fun i =>
    eventually_ge_atTop _
  have hc2 : ∀ᶠ C : ℝ in atTop, ∀ i, ∀ a ∈ (E i).marks, ‖a‖ ≤ C := eventually_all.2 fun i =>
    (eventually_all_finset _).2 fun a _ => eventually_ge_atTop _
  have hc3 : ∀ᶠ C : ℝ in atTop, ∀ i, ∀ z, C ≤ ‖z‖ →
      (endMotion (E i).point (E i).radius).part z = 0 :=
    eventually_all.2 fun i => by
      obtain ⟨B, hB⟩ := (hK' i).isBounded.exists_norm_le
      filter_upwards [eventually_gt_atTop B] with C hC z hz
      exact hK0' i z fun h => (hB z h).not_gt (hC.trans_le hz)
  have hc4 : ∀ᶠ C : ℝ in atTop, ∀ i, ∀ j, ∀ z ∈ ((E i).form j).support, ‖z‖ ≤ C :=
    eventually_all.2 fun i => eventually_all.2 fun j =>
      (eventually_all_finset _).2 fun a _ => eventually_ge_atTop _
  have hc5 : ∀ᶠ C in atTop, ∀ i j, |(E i).point j| + 2 * (E i).radius ≤ C := eventually_all.2
    fun i => eventually_all.2 fun j => eventually_ge_atTop _
  filter_upwards [hc1, hc2, hc3, hc4, hc5] with C h1C h2C h3C h4C h5C
  exact {
    mem := fun i => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    injective := hpoint.comp hp
    abs_le := h1C
    apart := fun i a ha hai => by
      obtain rfl | ha := Finset.mem_insert.1 ha
      · have h6 := Complex.abs_im_le_norm (-Complex.I - D.point (p i))
        simp at h6
        linarith
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        have h6 := hD.apart j (p i) fun h => hai (by rw [h])
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        linarith
    part_eq_zero := fun i z hz => hK0 z fun h => ((hδK _ (hmem i)).1 z h).not_gt (hz.trans_lt h1)
    affine := fun i q hq => by
      obtain ⟨b, c, hc, h⟩ := (hδK _ (hmem i)).2.2 q hq
      exact ⟨b, c, hc, fun z hz hz' => h z hz (hz'.trans h1.le)⟩
    le_form := fun i j z hz => by linarith [(hD.form_mem j z hz).2.2 (p i)]
    norm_le_marks := h2C
    part_eq_zero_top := h3C
    map_eq := fun i q _ z hz => MarkedDisc.openPiece_map_of_le (hE i) q fun j => by
      have h6 := norm_sub_norm_le z ((E i).point j)
      rw [Complex.norm_real, Real.norm_eq_abs] at h6
      linarith [h5C i j]
    form_le := h4C }

end Nest

section Star

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type*} {V : Cylinders ν}
  {N : Phase → Phase} {δ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {κ : ν → ℝ}

theorem half_norm_le {x y : Phase} (hx : x.2 ≠ 0) (h : relDist y x ≤ 1 / 2) :
    1 / 2 * ‖x.2‖ ≤ ‖y.2‖ ∧ ‖y.2‖ ≤ 3 / 2 * ‖x.2‖ := by
  have h1 := (norm_snd_sub_le hx y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h2 := norm_sub_norm_le x.2 y.2
  rw [norm_sub_rev] at h2
  constructor <;> linarith [norm_sub_norm_le y.2 x.2]

theorem MarkedDisc.ne_of_notMem {D : MarkedDisc k n} {Z : Finset ℝ} (hZ : range D.point = Z) {z : ℂ}
    (hz : z ∉ D.marks) : ∀ a ∈ Z, z ≠ (a : ℂ) := fun a ha h => by
  obtain ⟨j, rfl⟩ := hZ.ge ha
  exact hz (Finset.mem_insert_of_mem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- Half of a neck, in the length of its covectors. -/
theorem tendsto_sqrt_rpow {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun s => √(f s) ^ κ) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp hf
  rw [Real.sqrt_zero] at h
  simpa [Real.zero_rpow hκ.ne'] using h.rpow_const (p := κ) (.inr hκ.le)

theorem sqrt_rpow_mul_self {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) : √t ^ κ * √t ^ κ = t ^ κ := by
  rw [← Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.mul_self_sqrt ht]

/-- **The targets above the necks.** -/
theorem IsStar.eventually_agreeAlong [Finite ι] (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hκ : ∀ i, IsConicMap L (V.map i) (κ i)) (hκ' : ∀ i, 0 < κ i * V.action i) {a : ι → ℝ}
    {lam : ℝ → ι → ℝ} (hlam : ∀ s i, 0 < lam s i)
    (hlim : ∀ i, Tendsto (fun s => lam s i) atTop (𝓝 0))
    (hexp : ∀ s i, Real.exp (-s) = a i * lam s i ^ κ (e (p i))) (Λ : ℝ) :
    ∀ᶠ s in atTop, AgreeAlong D.target (T s) D.map {z ∈ upperHalf \ D.marks |
      ∀ i, Real.exp (-Λ) * √(lam s i) < ‖z - D.point (p i)‖} := by
  obtain ⟨b, hb, hb0, hT⟩ := h.isAbove
  obtain ⟨-, -, Z, e₁, hZ, he₁, hw⟩ := h.isEndDisc
  have hκp (i : ν) (hi : 0 < V.action i) : 0 < κ i := pos_of_mul_pos_left (hκ' i) hi.le
  have hzZ {z : ℂ} (hz : z ∉ D.marks) := MarkedDisc.ne_of_notMem hZ hz
  obtain ⟨m, hm, hmw⟩ := hw.exists_le_norm hκ (hκp _ h.action_pos.1)
  have h1 : ∀ᶠ s in atTop, b * Real.exp (-s) ≤ 1 / 2 * m := by
    refine (((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul b).eventually_le_const ?_)
    rw [mul_zero]
    positivity
  have h2 : ∀ᶠ s in atTop, ∀ i, b * (a i * √(lam s i) ^ κ (e (p i))) ≤
      1 / 2 * (m * Real.exp (-Λ) ^ κ (e (p i))) := eventually_all.2 fun i => by
    refine (((tendsto_sqrt_rpow (hκp _ (h.action_pos.2 i)) (hlim i)).const_mul (a i)).const_mul
      b).eventually_le_const ?_
    rw [mul_zero, mul_zero]
    positivity
  filter_upwards [h1, h2] with s h1 h2 z hz y hy
  have hz0 : (D.map z).2 ≠ 0 := hw.mapsTo ⟨hzZ hz.1.2, hz.1.1⟩
  obtain ⟨h3, h4⟩ := half_norm_le hz0 hy
  refine ((hT s y (norm_pos_iff.1 (h3.trans_lt' (by positivity))) ?_).1).symm
  refine h3.trans' ?_
  obtain h5 | ⟨a₀, ha, h6, h5⟩ := hmw z hz.1.1 (hzZ hz.1.2)
  · exact h1.trans (by gcongr)
  obtain rfl | hb0 := hb0
  · rw [zero_mul]
    positivity
  obtain ⟨j, rfl⟩ := hZ.ge ha
  rw [he₁] at h5 h6
  obtain ⟨i, rfl⟩ : j ∈ range p := by
    by_contra hj
    exact (mul_neg_of_pos_of_neg h6 (hb0 j hj)).not_gt (hκ' (e j))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have h7 : (Real.exp (-Λ) * √(lam s i)) ^ κ (e (p i)) ≤ ‖z - D.point (p i)‖ ^ κ (e (p i)) :=
    Real.rpow_le_rpow (by positivity) (hz.2 i).le h6.le
  rw [Real.mul_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _)] at h7
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hm.le) (by norm_num))
  have h8 := mul_le_mul_of_nonneg_right (h2 i) (Real.rpow_nonneg (Real.sqrt_nonneg (lam s i))
    (κ (e (p i))))
  rw [hexp s i, ← sqrt_rpow_mul_self (hlam s i).le]
  linarith

/-- **The targets below the necks.** -/
theorem IsStar.eventually_agreeAlong_lower (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hκ : ∀ i, IsConicMap L (V.map i) (κ i)) (hκ' : ∀ i, 0 < κ i * V.action i) {a : ι → ℝ}
    {lam : ℝ → ι → ℝ} (hlam : ∀ s i, 0 < lam s i)
    (hlim : ∀ i, Tendsto (fun s => lam s i) atTop (𝓝 0))
    (hexp : ∀ s i, Real.exp (-s) = a i * lam s i ^ κ (e (p i))) (Λ : ℝ) (i : ι) :
    ∀ᶠ s in atTop, AgreeAlong (E i).target ((T s).scale (Real.exp (-s))) (E i).map
      {z ∈ upperHalf \ (E i).marks | √(lam s i) * ‖z‖ < Real.exp Λ} := by
  obtain ⟨b, hb, hb0, hT⟩ := h.isBelow i
  obtain ⟨-, -, Z, e₁, hZ, he₁, hw⟩ := h.isEndDisc_lower i
  have hκp (i : ν) (hi : 0 < V.action i) : 0 < κ i := pos_of_mul_pos_left (hκ' i) hi.le
  have hκi := hκp _ (h.action_pos.2 i)
  have hzZ {z : ℂ} (hz : z ∉ (E i).marks) := MarkedDisc.ne_of_notMem hZ hz
  obtain rfl | hb0 := hb0
  · refine .of_forall fun s z hz y hy => ((hT s y ?_ (by rw [zero_mul]; positivity)).1).symm
    have hz0 : ((E i).map z).2 ≠ 0 := hw.mapsTo ⟨hzZ hz.1.2, hz.1.1⟩
    exact norm_pos_iff.1 ((half_norm_le hz0 hy).1.trans_lt' (by positivity))
  obtain ⟨m, hm, hmw⟩ := hw.exists_norm_le hκ fun a ha => by
    obtain ⟨j, rfl⟩ := hZ.ge ha
    rw [he₁]
    exact hκp _ (hb0 j)
  have h1 : ∀ᶠ s in atTop, b * (3 / 2 * m⁻¹) ≤ Real.exp s :=
    Real.tendsto_exp_atTop.eventually_ge_atTop _
  have h2 : ∀ᶠ s in atTop, b * (3 / 2 * m⁻¹ * Real.exp Λ ^ κ (e (p i))) *
      (a i * √(lam s i) ^ κ (e (p i))) ≤ 1 := by
    refine (((tendsto_sqrt_rpow hκi (hlim i)).const_mul (a i)).const_mul _).eventually_le_const ?_
    rw [mul_zero, mul_zero]
    exact one_pos
  filter_upwards [h1, h2] with s h1 h2 z hz y hy
  have hz0 : ((E i).map z).2 ≠ 0 := hw.mapsTo ⟨hzZ hz.1.2, hz.1.1⟩
  obtain ⟨h3, h4⟩ := half_norm_le hz0 hy
  refine ((hT s y (norm_pos_iff.1 (h3.trans_lt' (by positivity))) ?_).1).symm
  refine (mul_le_mul_of_nonneg_left h4 hb).trans ?_
  have hl : 0 < √(lam s i) ^ κ (e (p i)) := Real.rpow_pos_of_pos (Real.sqrt_pos.2 (hlam s i)) _
  obtain h5 | h5 := hmw z hz.1.1 (hzZ hz.1.2)
  · rw [← le_div_iff₀' hm, one_div] at h5
    refine h1.trans' ?_
    gcongr
  · rw [← le_div_iff₀' hm] at h5
    have h6 : ‖z‖ ^ κ (e (p i)) ≤ Real.exp Λ ^ κ (e (p i)) / √(lam s i) ^ κ (e (p i)) := by
      rw [← Real.div_rpow (Real.exp_pos _).le (Real.sqrt_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hκi.le
      rw [le_div_iff₀' (Real.sqrt_pos.2 (hlam s i))]
      exact hz.2.le
    have h7 : b * (3 / 2 * ‖((E i).map z).2‖) ≤
        b * (3 / 2 * (Real.exp Λ ^ κ (e (p i)) / √(lam s i) ^ κ (e (p i)) / m)) := by
      gcongr
      exact h5.trans (by gcongr)
    refine h7.trans ?_
    have h8 : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp s i, ← sqrt_rpow_mul_self (hlam s i).le] at h8
    have h9 : (√(lam s i) ^ κ (e (p i)))⁻¹ = Real.exp s * (a i * √(lam s i) ^ κ (e (p i))) :=
      inv_eq_of_mul_eq_one_left (by rw [← h8]; ring)
    calc _ = b * (3 / 2 * m⁻¹ * Real.exp Λ ^ κ (e (p i))) * (√(lam s i) ^ κ (e (p i)))⁻¹ := by ring
      _ = Real.exp s * (b * (3 / 2 * m⁻¹ * Real.exp Λ ^ κ (e (p i))) *
          (a i * √(lam s i) ^ κ (e (p i)))) := by rw [h9]; ring
      _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos s).le h2

end Star

end Gluing

end KnotContact

end
