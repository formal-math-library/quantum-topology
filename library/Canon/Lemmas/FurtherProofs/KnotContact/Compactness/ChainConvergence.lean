/-
Discs that converge to the discs of a chain on compact sets converge to it at all points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains

/-!
# Convergence to a chain at all points

Discs that converge on compact parts of the open half plane to the discs of a chain, and have the
ends of the chain, lose no energy.  So their punctures converge to those of the chain, and the discs
converge at all points.

## Main definitions

* `KnotContact.Compactness.IsDiscChain`: discs that converge to a chain on compact sets.

## Main results

* `KnotContact.Compactness.IsDiscChain.exists_energy_le`: no energy is lost.
* `KnotContact.Compactness.IsDiscChain.tendstoDisc`: convergence at all points, with overlaps
  between the discs of the chain.
* `KnotContact.Compactness.IsSetting.exists_tendstoChain`: convergence to the chain.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι κ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {u : ℕ → ℂ → Phase} {c : ι}

private theorem levelDomain_div (q r : ℕ → κ → ℝ) (δ : ℕ → ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (M : ℝ) (n : ℕ) :
    levelDomain q (fun n i => r n i / Λ) (fun n => δ n / Λ) M n = levelDomain q r δ (M * Λ) n := by
  ext z
  simp only [levelDomain, mem_ofPred_eq, div_mul_eq_mul_div, div_lt_iff₀ hΛ, mul_right_comm M Λ]

/-- The half circles of a level may be changed by a factor. -/
theorem IsLevel.div [Finite κ] {q r : ℕ → κ → ℝ} {δ : ℕ → ℝ} {T' : Target} {b : κ → ℝ} {e : κ → ι}
    {w : ℂ → Phase} (h : IsLevel 𝒯 L R V T u q r δ T' b c e w) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    IsLevel 𝒯 L R V T u q (fun n i => r n i / Λ) (fun n => δ n / Λ) T' b c e w where
  __ := h
  tendsto_size i := by simpa using (h.tendsto_size i).div_const Λ
  tendsto_outer := by simpa using h.tendsto_outer.div_const Λ
  outer_nonneg n := div_nonneg (h.outer_nonneg n) (zero_le_one.trans hΛ)
  isBoundedCurve M hM := by
    simpa only [levelDomain_div q r δ (one_pos.trans_le hΛ)] using
      h.isBoundedCurve _ (one_le_mul_of_one_le_of_one_le hM hΛ)
  energy_le := by
    simp only [levelDomain_div q r δ (one_pos.trans_le hΛ), one_mul]
    obtain ⟨E, hE⟩ := h.energy_le
    obtain ⟨K, hK, hK', hE'⟩ := h.energy_small 1 one_pos
    obtain ⟨M, hM⟩ := hK'.isBounded.exists_norm_le
    obtain ⟨d, hd, hdK⟩ := hK'.exists_forall_le' Complex.continuous_im.continuousOn hK
    have h1 : Tendsto (fun n => δ n * M) atTop (𝓝 0) := by simpa using h.tendsto_outer.mul_const M
    refine ⟨|E| + 1, ?_⟩
    filter_upwards [hE, hE' Λ hΛ, h1.eventually_lt_const one_pos, eventually_all.2 fun i =>
      (h.tendsto_size i).eventually_lt_const hd] with n h2 h3 h4 h5
    have h6 : K ⊆ levelDomain q r δ 1 n := fun z hz => by
      have h7 (i : κ) : d ≤ ‖z - q n i‖ := by
        have h8 := (le_abs_self _).trans (Complex.abs_im_le_norm (z - q n i))
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h8
        exact (hdK z hz).trans h8
      refine ⟨(mul_le_mul_of_nonneg_left (hM z hz) (h.outer_nonneg n)).trans_lt h4, fun i =>
        ⟨fun h8 => ?_, by rw [one_mul]; exact (h5 i).trans_le (h7 i)⟩⟩
      have h9 := h7 i
      rw [h8, sub_self, norm_zero] at h9
      exact h9.not_gt hd
    have ho := IsTwoLevel.isOpen_levelDomain q r δ
    rw [← Target.energyMeasure_apply _ _ (ho 1 n).measurableSet] at h2
    rw [← Target.energyMeasure_apply _ _ ((ho Λ n).sdiff hK'.isClosed).measurableSet] at h3
    rw [← Target.energyMeasure_apply _ _ (ho Λ n).measurableSet,
      ENNReal.ofReal_add (abs_nonneg E) zero_le_one]
    refine (measure_mono (t := levelDomain q r δ 1 n ∪ levelDomain q r δ Λ n \ K)
      fun z hz => ?_).trans ((measure_union_le _ _).trans (add_le_add
        (h2.trans (ENNReal.ofReal_le_ofReal (le_abs_self E))) h3))
    by_cases hzK : z ∈ K
    exacts [.inl (h6 hzK), .inr ⟨hz, hzK⟩]
  energy_small ε hε := by
    obtain ⟨K, hK, hK', hE⟩ := h.energy_small ε hε
    refine ⟨K, hK, hK', fun M hM => ?_⟩
    simpa only [levelDomain_div q r δ (one_pos.trans_le hΛ)] using
      hE _ (one_le_mul_of_one_le_of_one_le hM hΛ)

/-- The discs `u n` converge, on compact parts of the open half plane and each seen in its own
coordinate, to the discs `w l` of a chain, and they have the ends of this chain. -/
structure IsDiscChain (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {m : ℕ}
    (lev : κ → Fin (m + 1)) (T : ℕ → Target) (a : ℕ → κ → ℝ) (u : ℕ → ℂ → Phase) (c : ι) (e : κ → ι)
    (T' : Fin (m + 1) → Target) (b : κ → ℝ) (x : Fin m → ℝ) (g : Fin m → ι)
    (w : Fin (m + 1) → ℂ → Phase) (q t s : ℕ → Fin (m + 1) → ℝ) : Prop where
  mem : ∀ n, T n ∈ 𝒯
  isEndDisc : ∀ n, IsEndDisc (T n) L R V (a n) c e (u n)
  mem_part : ∀ l, T' l ∈ 𝒯
  isEndDisc_part : ∀ l, IsEndDisc (T' l) L R V
    (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin m // i.castSucc = l} => x i)
    ((Fin.cons c g : Fin (m + 1) → ι) l)
    (Sum.elim (fun j : {j // lev j = l} => e j) fun i : {i : Fin m // i.castSucc = l} => g i) (w l)
  tendsto_part : ∀ l, TendstoTarget (fun n => (T n).scale (s n l)⁻¹) (T' l)
  lt_joint : ∀ i j, lev j = i.castSucc → b j < x i
  lt : ∀ n i j, (lev i < lev j ∨ lev i = lev j ∧ b i < b j) → a n i < a n j
  unit_pos : ∀ n l, 0 < t n l
  factor_pos : ∀ n l, 0 < s n l
  tendsto_centre : ∀ l : Fin m,
    Tendsto (fun n => (q n l.succ - q n l.castSucc) / t n l.castSucc) atTop (𝓝 (x l))
  tendsto_unit : ∀ l : Fin m, Tendsto (fun n => t n l.succ / t n l.castSucc) atTop (𝓝 0)
  conv : ∀ l, TendstoLocallyUniformlyOn
    (fun n z => scaleFibre (s n l) (u n (q n l + t n l * z))) (w l) atTop {z | 0 < z.im}

/-- The radii of the half circles that separate the discs of a chain. -/
def chainRadius {m : ℕ} (t : ℕ → Fin (m + 1) → ℝ) (n : ℕ) (i : Fin m) : ℝ :=
  √(t n i.castSucc * t n i.succ)

/-- The inverse radii of the half discs that contain the discs of a chain, in their coordinates. -/
def chainOuter {m : ℕ} (t : ℕ → Fin (m + 1) → ℝ) (n : ℕ) : Fin (m + 1) → ℝ :=
  Fin.cons 0 fun i => t n i.succ / chainRadius t n i

namespace IsDiscChain

variable {m : ℕ} {lev : κ → Fin (m + 1)} {a : ℕ → κ → ℝ} {e : κ → ι} {T' : Fin (m + 1) → Target}
  {b : κ → ℝ} {x : Fin m → ℝ} {g : Fin m → ι} {w : Fin (m + 1) → ℂ → Phase}
  {q t s : ℕ → Fin (m + 1) → ℝ}

/-- Later discs are small and near the puncture, in the coordinate of a disc of the chain. -/
theorem tendsto_later (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (i : Fin m)
    {l : Fin (m + 1)} (hl : i.castSucc < l) :
    Tendsto (fun n => t n l / t n i.castSucc) atTop (𝓝 0) ∧
      Tendsto (fun n => (q n l - q n i.castSucc) / t n i.castSucc) atTop (𝓝 (x i)) := by
  induction l using Fin.induction with
  | zero => exact absurd hl (Fin.not_lt_zero _)
  | succ j ih =>
    obtain rfl | hij := (Fin.castSucc_lt_succ_iff.1 hl).eq_or_lt
    · exact ⟨h.tendsto_unit i, h.tendsto_centre i⟩
    obtain ⟨h1, h2⟩ := ih (Fin.castSucc_lt_castSucc_iff.2 hij)
    have h3 : ∀ n, t n j.castSucc ≠ 0 := fun n => (h.unit_pos n _).ne'
    constructor
    · have h4 := (h.tendsto_unit j).mul h1
      rw [mul_zero] at h4
      exact h4.congr fun n => div_mul_div_cancel₀ (h3 n)
    · have h4 := ((h.tendsto_centre j).mul h1).add h2
      rw [mul_zero, zero_add] at h4
      refine h4.congr fun n => ?_
      rw [div_mul_div_cancel₀ (h3 n), ← add_div, sub_add_sub_cancel]

/-- The energies of the discs of a chain add up to that of the discs. -/
theorem action_sub_eq [Fintype κ] [∀ l, Fintype {j // lev j = l}]
    [∀ l, Fintype {i : Fin m // i.castSucc = l}] :
    V.action c - ∑ j, V.action (e j) = ∑ l, (V.action ((Fin.cons c g : Fin (m + 1) → ι) l) -
      ∑ p, V.action (Sum.elim (fun j : {j // lev j = l} => e j)
        (fun i : {i : Fin m // i.castSucc = l} => g i) p)) := by
  have h1 : ∑ l, ∑ j : {j // lev j = l}, V.action (e j) = ∑ j, V.action (e j) := by
    rw [← Fintype.sum_sigma' fun l (j : {j // lev j = l}) => V.action (e j)]
    exact (Equiv.sigmaFiberEquiv lev).sum_comp fun j => V.action (e j)
  have h2 : ∑ l, ∑ i : {i : Fin m // i.castSucc = l}, V.action (g i) = ∑ i, V.action (g i) := by
    rw [← Fintype.sum_sigma' fun l (i : {i : Fin m // i.castSucc = l}) => V.action (g i)]
    exact (Equiv.sigmaFiberEquiv Fin.castSucc).sum_comp fun i => V.action (g i)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, h1, h2, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- The discs in the coordinate of a disc of the chain. -/
theorem isBoundedCurve (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) (l : Fin (m + 1)) (n : ℕ) :
    IsBoundedCurve ((T n).scale (s n l)⁻¹) L R upperHalf {z | ∀ j, q n l + t n l * z ≠ a n j}
      fun z => scaleFibre (s n l) (u n (q n l + t n l * z)) :=
  (h.isEndDisc n).isBoundedCurve.comp_affine hS.isFamily hS.isLagrangianCone (h.mem n)
    (h.unit_pos n l) (q n l) (h.factor_pos n l)

/-- Compact parts of the open half plane carry the energies of the discs of the chain. -/
theorem exists_carrier {l : Fin (m + 1)} [Fintype {j // lev j = l}]
    (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (hS : IsSetting 𝒯 L R V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ O K : Set ℂ, IsOpen O ∧ IsCompact K ∧ O ⊆ K ∧ K ⊆ {z | 0 < z.im} ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (V.action ((Fin.cons c g : Fin (m + 1) → ι) l) -
        ∑ p, V.action (Sum.elim (fun j : {j // lev j = l} => e j)
          (fun i : {i : Fin m // i.castSucc = l} => g i) p)) ≤
        (T n).energyMeasure upperHalf (u n) {z | (z - q n l) / t n l ∈ O} + ENNReal.ofReal ε := by
  have hne : ∀ n, ∀ z : ℂ, 0 < z.im → ∀ j, q n l + t n l * z ≠ a n j := fun n z hz j hj => by
    have h1 := congrArg Complex.im hj
    rw [im_affine, Complex.ofReal_im] at h1
    exact (mul_pos (h.unit_pos n l) hz).ne' h1
  obtain ⟨O, K, hO, hK, hOK, hK0, h1⟩ := hS.exists_carrier
    (fun n => hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n l)))
    (h.mem_part l) (h.tendsto_part l) (h.isEndDisc_part l) (fun z hz => ⟨z.im, hz,
      Eventually.of_forall fun n => (h.isBoundedCurve hS l n).toIsCurve.mono isOpen_ball
        fun y hy => hne n y (IsTwoLevel.ball_im_subset hy)⟩) (h.conv l) hε
  refine ⟨O, K, hO, hK, hOK, hK0, h1.mono fun n hn => ?_⟩
  rwa [← (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
    (h.unit_pos n l) (h.factor_pos n l) hO]

/-- Later units are small. -/
theorem eventually_unit_lt (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    {l l' : Fin (m + 1)} (hl : l < l') (M : ℝ) : ∀ᶠ n in atTop, M * t n l' < t n l := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hl.trans_le (Fin.le_last l')).ne
  have h1 := (h.tendsto_later i hl).1.const_mul M
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const one_pos] with n hn
  rwa [← mul_div_assoc, div_lt_one (h.unit_pos n _)] at hn

/-- Later discs are in a bounded part, in the coordinate of a disc of the chain. -/
theorem exists_later_le (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    {l l' : Fin (m + 1)} (hl : l ≤ l') (M : ℝ) :
    ∃ C, ∀ᶠ n in atTop, |q n l' - q n l| + M * t n l' ≤ C * t n l := by
  obtain rfl | hl := hl.eq_or_lt
  · exact ⟨M, .of_forall fun n => by rw [sub_self, abs_zero, zero_add]⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hl.trans_le (Fin.le_last l')).ne
    refine ⟨|x i| + 2, ?_⟩
    filter_upwards [(h.tendsto_later i hl).2.abs.eventually_lt_const (lt_add_one |x i|),
      h.eventually_unit_lt hl M] with n h1 h2
    rw [abs_div, abs_of_pos (h.unit_pos n _), div_lt_iff₀ (h.unit_pos n _)] at h1
    linarith

theorem radius_pos (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (n : ℕ) (i : Fin m) :
    0 < chainRadius t n i :=
  Real.sqrt_pos.2 (mul_pos (h.unit_pos n _) (h.unit_pos n _))

/-- The half circles between two discs are small for the first one and large for the second. -/
theorem eventually_radius (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (i : Fin m)
    (M : ℝ) : ∀ᶠ n in atTop, M * t n i.succ < chainRadius t n i ∧
      M * chainRadius t n i < t n i.castSucc := by
  filter_upwards [h.eventually_unit_lt (Fin.castSucc_lt_succ (i := i)) (M ^ 2)] with n hn
  have h1 := h.radius_pos n i
  have h2 := h.unit_pos n i.succ
  have h3 := h.unit_pos n i.castSucc
  have h4 : chainRadius t n i ^ 2 = t n i.castSucc * t n i.succ := Real.sq_sqrt (by positivity)
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 h1.le ?_
    rw [h4, mul_pow, sq (t n i.succ), ← mul_assoc]
    exact mul_lt_mul_of_pos_right hn h2
  · refine lt_of_pow_lt_pow_left₀ 2 h3.le ?_
    rw [mul_pow, h4, mul_left_comm, sq (t n i.castSucc)]
    exact mul_lt_mul_of_pos_left hn h3

/-- The half circles between two discs are large for later discs. -/
theorem eventually_later_lt (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) {i : Fin m}
    {l : Fin (m + 1)} (hl : i.succ ≤ l) (M : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ᶠ n in atTop, Λ * (|q n l - q n i.succ| + M * t n l) < chainRadius t n i := by
  obtain ⟨C, h1⟩ := h.exists_later_le hl M
  filter_upwards [h1, h.eventually_radius i (Λ * C)] with n h1 h2
  refine (mul_le_mul_of_nonneg_left h1 hΛ).trans_lt ?_
  rw [← mul_assoc]
  exact h2.1

/-- The half circles between two discs are small for earlier discs. -/
theorem eventually_earlier_lt (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) {i : Fin m}
    {l : Fin (m + 1)} (hl : l ≤ i.castSucc) (M : ℝ) :
    ∀ᶠ n in atTop, M * chainRadius t n i < t n l := by
  obtain rfl | hl := hl.eq_or_lt
  · exact (h.eventually_radius i M).mono fun n hn => hn.2
  · filter_upwards [h.eventually_radius i M, h.eventually_unit_lt hl 1] with n h1 h2
    linarith

/-- **No energy is lost.**  There is little energy off compact parts of the discs of the chain. -/
theorem exists_energy_le [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Fin (m + 1) → Set ℂ, (∀ l, K l ⊆ {z | 0 < z.im} ∧ IsCompact (K l)) ∧
      ∀ Λ ≥ 1, ∀ᶠ n in atTop, ∀ l B, IsOpen B → Disjoint B (K l) →
        (∀ z ∈ B, (∀ i : Fin m, i.succ = l → t n l * ‖z‖ < Λ * chainRadius t n i) ∧
          ∀ i : Fin m, i.castSucc = l →
            chainRadius t n i < Λ * ‖q n l + t n l * z - q n i.succ‖) →
        ((T n).scale (s n l)⁻¹).energy upperHalf B
          (fun z => scaleFibre (s n l) (u n (q n l + t n l * z))) ≤ ENNReal.ofReal ε := by
  classical
  have := Fintype.ofFinite κ
  have hN : 0 < ((Fintype.card (Fin (m + 1)) : ℕ) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  choose O K hO hK hOK hK0 hE using fun l => h.exists_carrier (l := l) hS (div_pos hε hN)
  refine ⟨K, fun l => ⟨hK0 l, hK l⟩, fun Λ hΛ => ?_⟩
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨M, hM⟩ := (isCompact_iUnion hK).isBounded.exists_norm_le
  obtain ⟨d, hd, hdK⟩ := (isCompact_iUnion hK).exists_forall_le' Complex.continuous_im.continuousOn
    (iUnion_subset hK0)
  have h1 : ∀ᶠ n in atTop, ∀ l l', l < l' → M * t n l' < d * t n l := by
    refine eventually_all.2 fun l => eventually_all.2 fun l' => eventually_all.2 fun hl => ?_
    filter_upwards [h.eventually_unit_lt hl (M / d)] with n hn
    rwa [div_mul_eq_mul_div, div_lt_iff₀' hd] at hn
  have h2 : ∀ᶠ n in atTop, ∀ (i : Fin m) l, i.succ ≤ l →
      Λ * (|q n l - q n i.succ| + M * t n l) < chainRadius t n i :=
    eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun hl =>
      h.eventually_later_lt hl M hΛ0.le
  have h3 : ∀ᶠ n in atTop, ∀ (i : Fin m) l, l ≤ i.castSucc → Λ * chainRadius t n i < d * t n l := by
    refine eventually_all.2 fun i => eventually_all.2 fun l => eventually_all.2 fun hl => ?_
    filter_upwards [h.eventually_earlier_lt hl (Λ / d)] with n hn
    rwa [div_mul_eq_mul_div, div_lt_iff₀' hd] at hn
  filter_upwards [eventually_all.2 hE, h1, h2, h3] with n hE h1 h2 h3 l B hB hBK hBl
  set S : Fin (m + 1) → Set ℂ := fun l => {z | (z - q n l) / t n l ∈ O l} with hSdef
  have hS1 : ∀ l, ∀ z ∈ S l, ‖z - q n l‖ ≤ M * t n l ∧ d * t n l ≤ z.im := fun l z hz => by
    have ht := h.unit_pos n l
    have h4 := mem_iUnion_of_mem l (hOK l hz)
    have h5 := hM _ h4
    have h6 := hdK _ h4
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, div_le_iff₀ ht] at h5
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero, le_div_iff₀ ht] at h6
    exact ⟨h5, h6⟩
  have him : ∀ l, ∀ z : ℂ, z.im ≤ ‖z - q n l‖ := fun l z => by
    simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z - q n l))
  have hlt : ∀ l l', l < l' → Disjoint (S l) (S l') := fun l l' hl =>
    disjoint_left.2 fun z hz hz' => by
      linarith [(hS1 l z hz).2, (hS1 l' z hz').1, h1 l l' hl, him l' z]
  rw [← Target.energyMeasure_apply _ _ hB.measurableSet, (T n).energyMeasure_comp_affine hS.isFamily
    (h.mem n) (h.isEndDisc n).isCurve (h.unit_pos n l) (h.factor_pos n l) hB]
  have h4 := ((h.isEndDisc n).energyMeasure_univ hS (h.mem n)).2
  refine (measure_le_of_carriers (S := S) (ε := ENNReal.ofReal (ε / _))
    (fun l => ((hO l).preimage (by fun_prop)).measurableSet) (fun l l' hl => hl.lt_or_gt.elim
      (hlt l l') fun hl => (hlt l' l hl).symm) (fun l' => ?_) hE ?_
        (h4 ▸ ENNReal.ofReal_ne_top)).trans_eq ?_
  · refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨h5, h6⟩ := hS1 l' z hz'
    have ht := h.unit_pos n l
    have h7 : q n l + t n l * ((z - q n l) / t n l) = z := by
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]
    rcases lt_trichotomy l' l with hl | rfl | hl
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hl)
      have h8 := (hBl _ hz).1 i rfl
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le, mul_div_cancel₀ _ ht.ne'] at h8
      linarith [him i.succ z, h3 i l' (Fin.le_castSucc_iff.2 hl)]
    · exact disjoint_left.1 hBK hz (hOK _ hz')
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hl.trans_le (Fin.le_last l')).ne
      have h8 := (hBl _ hz).2 i rfl
      have h9 := norm_sub_le_norm_sub_add_norm_sub z (q n l' : ℂ) (q n i.succ)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h9
      rw [h7] at h8
      exact h8.not_gt ((mul_le_mul_of_nonneg_left (by linarith) hΛ0.le).trans_lt
        (h2 i l' (Fin.castSucc_lt_iff_succ_le.1 hl)))
  · rw [h4, action_sub_eq (g := g) (lev := lev), ENNReal.ofReal_sum_of_nonneg fun l _ =>
      sub_nonneg.2 ((h.isEndDisc_part l).energyMeasure_univ hS (h.mem_part l)).1]
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_div_cancel₀ _ hN.ne']

theorem norm_affine_sub {q t y : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖q + t * z - y‖ = t * ‖z - ((y - q) / t : ℝ)‖ := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  rw [← Real.norm_of_nonneg ht.le, ← Complex.norm_real, ← norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]
  congr 1
  push_cast
  field_simp
  ring

/-- Some puncture is near the place of each one. -/
theorem exists_near [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) (j : κ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∃ k, |(a n k - q n (lev j)) / t n (lev j) - b j| < ρ := by
  have := hS.finite
  obtain ⟨ℓ, hℓ, hℓ'⟩ := Pi.exists_forall_pos_add_lt (x := fun _ : ι => (0 : ℝ))
    (y := fun i => |V.action i|) fun i => abs_pos.2 (hS.action_ne_zero i)
  simp only [zero_add] at hℓ'
  obtain ⟨K, hK, hE⟩ := h.exists_energy_le hS hℓ
  obtain ⟨d, hd, hdK⟩ :=
    (hK (lev j)).2.exists_forall_le' Complex.continuous_im.continuousOn (hK (lev j)).1
  obtain ⟨d', hd', hdb⟩ := exists_forall_le_of_injective (h.isEndDisc_part (lev j)).1
  refine hS.exists_puncture hℓ.le hℓ'
    (fun n => hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n _)))
      (h.mem_part _) (h.tendsto_part _) (h.isEndDisc_part _) (fun n => ?_)
        (fun z hz => (h.conv _).tendsto_at hz) (Sum.inl ⟨j, rfl⟩) (lt_min hd hd') ?_ hρ
  · simpa only [IsTwoLevel.affine_ne_iff (h.unit_pos n _)] using h.isBoundedCurve hS _ n
  have h1 : ∀ᶠ n in atTop, ∀ i : Fin m, i.castSucc = lev j →
      |(q n i.succ - q n (lev j)) / t n (lev j) - x i| < d' ∧
        chainRadius t n i < d' * t n (lev j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun hi => ?_
    rw [← hi]
    filter_upwards [Metric.tendsto_nhds.1 (h.tendsto_centre i) d' hd',
      h.eventually_radius i d'⁻¹] with n h1 h2
    exact ⟨h1, (inv_mul_lt_iff₀ hd').1 h2.2⟩
  have h2 : ∀ᶠ n in atTop, ∀ i : Fin m, i.succ = lev j →
      (|b j| + d) * t n (lev j) < chainRadius t n i := by
    refine eventually_all.2 fun i => eventually_all.2 fun hi => ?_
    rw [← hi]
    exact (h.eventually_radius i _).mono fun n hn => hn.1
  filter_upwards [hE 1 le_rfl, h1, h2] with n hE h1 h2
  have ht := h.unit_pos n (lev j)
  refine hE _ _ isOpen_ball (disjoint_left.2 fun z hz hz' => ?_) fun z hz => ⟨fun i hi => ?_,
    fun i hi => ?_⟩
  · have h3 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h3
    exact (hdK _ hz').not_gt ((le_abs_self _).trans_lt (h3.trans_le (min_le_left _ _)))
  · have h3 := norm_lt_of_mem_ball hz
    rw [Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 : ‖z‖ < |b j| + d := h3.trans_le (add_le_add_right (min_le_left _ _) _)
    rw [one_mul, mul_comm]
    exact (mul_lt_mul_of_pos_right h4 ht).trans (h2 i hi)
  · obtain ⟨h3, h4⟩ := h1 i hi
    have h5 : ‖z - b j‖ < d' := (mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)
    have h6 : 4 * d' ≤ ‖(x i : ℂ) - b j‖ := hdb (Sum.inl ⟨j, rfl⟩) (Sum.inr ⟨i, hi⟩) (by simp)
    rw [one_mul, norm_affine_sub ht]
    refine h4.trans_le ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ ht.le))
    set y := (q n i.succ - q n (lev j)) / t n (lev j)
    have h7 := norm_sub_le_norm_sub_add_norm_sub (x i : ℂ) z (b j)
    have h8 := norm_sub_le_norm_sub_add_norm_sub (x i : ℂ) (y : ℂ) z
    rw [norm_sub_rev (x i : ℂ) y, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      norm_sub_rev (y : ℂ) z] at h8
    linarith

/-- **The punctures converge** to those of the chain. -/
theorem tendsto_puncture [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) (j : κ) :
    Tendsto (fun n => (a n j - q n (lev j)) / t n (lev j)) atTop (𝓝 (b j)) := by
  have hdiv : ∀ n j k ρ, |a n k - (q n (lev j) + t n (lev j) * b j)| < ρ * t n (lev j) ↔
      |(a n k - q n (lev j)) / t n (lev j) - b j| < ρ := fun n j k ρ => by
    have ht := h.unit_pos n (lev j)
    rw [← div_lt_iff₀ ht, ← abs_of_pos ht, ← abs_div, abs_of_pos ht, ← sub_sub, sub_div,
      mul_div_cancel_left₀ _ ht.ne']
  have h1 : ∀ j k, ∃ ρ > 0, ∀ᶠ n in atTop, a n j < a n k →
      q n (lev j) + t n (lev j) * b j + ρ * (t n (lev j) + t n (lev k)) ≤
        q n (lev k) + t n (lev k) * b k := by
    intro j k
    rcases lt_trichotomy (lev j) (lev k) with hjk | hjk | hjk
    · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 (hjk.trans_le (Fin.le_last _)).ne
      have h2 := h.lt_joint i j hi.symm
      rw [← hi] at hjk ⊢
      obtain ⟨h3, h4⟩ := h.tendsto_later i hjk
      have h5 := h4.add (h3.mul_const (b k))
      rw [zero_mul, add_zero] at h5
      refine ⟨(x i - b j) / 4, by linarith, ?_⟩
      filter_upwards [h5.eventually_const_lt (show b j + (x i - b j) / 2 < x i by linarith),
        h3.eventually_le_const one_pos] with n h5 h6 _
      have ht := h.unit_pos n i.castSucc
      rw [div_le_one ht] at h6
      rw [div_mul_eq_mul_div, ← add_div, lt_div_iff₀ ht] at h5
      nlinarith
    · rcases lt_trichotomy (b j) (b k) with hb | hb | hb
      · refine ⟨(b k - b j) / 2, by linarith, .of_forall fun n _ => ?_⟩
        rw [← hjk]
        linarith
      · have h2 : (⟨j, rfl⟩ : {k // lev k = lev j}) = ⟨k, hjk.symm⟩ :=
          Sum.inl_injective ((h.isEndDisc_part (lev j)).1 hb)
        exact ⟨1, one_pos, .of_forall fun n hn =>
          (hn.ne (congrArg _ (congrArg Subtype.val h2))).elim⟩
      · exact ⟨1, one_pos, .of_forall fun n hn =>
          (hn.not_gt (h.lt n k j (Or.inr ⟨hjk.symm, hb⟩))).elim⟩
    · exact ⟨1, one_pos, .of_forall fun n hn => (hn.not_gt (h.lt n k j (Or.inl hjk))).elim⟩
  exact Metric.tendsto_nhds.2 fun ρ hρ => (eventually_abs_sub_lt (fun n => (h.isEndDisc n).1) h1
    (fun j ρ hρ => (h.exists_near hS j hρ).mono fun n hn => hn.imp fun k => (hdiv n j k ρ).2)
      j hρ).mono fun n => (hdiv n j j ρ).1

theorem tendsto_radius (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (i : Fin m) :
    Tendsto (fun n => chainRadius t n i / t n i.castSucc) atTop (𝓝 0) ∧
      Tendsto (fun n => chainRadius t n i / t n i.succ) atTop atTop := by
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => ?_, tendsto_atTop.2 fun M => ?_⟩
  · filter_upwards [h.eventually_radius i ε⁻¹] with n hn
    have ht := h.unit_pos n i.castSucc
    rw [dist_zero_right, Real.norm_of_nonneg (div_pos (h.radius_pos n i) ht).le, div_lt_iff₀ ht]
    exact (inv_mul_lt_iff₀ hε).1 hn.2
  · exact (h.eventually_radius i M).mono fun n hn => (le_div_iff₀ (h.unit_pos n _)).2 hn.1.le

/-- Punctures of later discs are inside the half circles. -/
theorem eventually_later_puncture [Finite κ]
    (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (hS : IsSetting 𝒯 L R V) {i : Fin m}
    {j : κ} (hj : i.succ ≤ lev j) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ᶠ n in atTop, Λ * |a n j - q n i.succ| < chainRadius t n i := by
  filter_upwards [h.eventually_later_lt hj (|b j| + 1) hΛ,
    (h.tendsto_puncture hS j).abs.eventually_lt_const (lt_add_one _)] with n h1 h2
  have ht := h.unit_pos n (lev j)
  rw [abs_div, abs_of_pos ht, div_lt_iff₀ ht] at h2
  have h3 := abs_sub_le (a n j) (q n (lev j)) (q n i.succ)
  exact (mul_le_mul_of_nonneg_left (by linarith) hΛ).trans_lt h1

/-- Punctures of earlier discs are outside the half circles. -/
theorem eventually_earlier_puncture [Finite κ]
    (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s) (hS : IsSetting 𝒯 L R V) {i : Fin m}
    {j : κ} (hj : lev j ≤ i.castSucc) (Λ : ℝ) :
    ∀ᶠ n in atTop, Λ * chainRadius t n i < |a n j - q n i.succ| := by
  obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.2 (hj.trans_lt (Fin.castSucc_lt_last i)).ne
  have h1 := h.lt_joint i' j hi'.symm
  have h2 := (h.tendsto_later i' (hi' ▸ Fin.le_castSucc_iff.1 hj)).2
  rw [hi'] at h2
  have h3 : 0 < (x i' - b j) / 2 := by linarith
  filter_upwards [(h2.sub (h.tendsto_puncture hS j)).eventually_const_lt
    (show (x i' - b j) / 2 < x i' - b j by linarith),
    h.eventually_earlier_lt hj (Λ / ((x i' - b j) / 2))] with n h4 h5
  have ht := h.unit_pos n (lev j)
  rw [← sub_div, sub_sub_sub_cancel_right, lt_div_iff₀ ht] at h4
  rw [div_mul_eq_mul_div, div_lt_iff₀' h3] at h5
  rw [abs_sub_comm]
  exact (h5.trans h4).trans_le (le_abs_self _)

theorem of_mem_levelDomain (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    {l : Fin (m + 1)} {Λ : ℝ} {n : ℕ} {z : ℂ} (hz : z ∈ levelDomain
      (fun n => Sum.elim (fun j : {j // lev j = l} => (a n j - q n l) / t n l)
        fun i : {i : Fin m // i.castSucc = l} => (q n i.1.succ - q n l) / t n l)
      (fun n => Sum.elim 0 fun i => chainRadius t n i / t n l) (fun n => chainOuter t n l) Λ n) :
    (∀ i : Fin m, i.succ = l → t n l * ‖z‖ < Λ * chainRadius t n i) ∧
      ∀ i : Fin m, i.castSucc = l → chainRadius t n i < Λ * ‖q n l + t n l * z - q n i.succ‖ := by
  constructor
  · rintro i rfl
    have h1 : t n i.succ / chainRadius t n i * ‖z‖ < Λ := hz.1
    rwa [div_mul_eq_mul_div, div_lt_iff₀ (h.radius_pos n i)] at h1
  · intro i hi
    have h1 : chainRadius t n i / t n l < Λ * ‖z - ((q n i.succ - q n l) / t n l : ℝ)‖ :=
      (hz.2 (Sum.inr ⟨i, hi⟩)).2
    rw [norm_affine_sub (h.unit_pos n l), mul_left_comm]
    exact (div_lt_iff₀' (h.unit_pos n l)).1 h1

/-- The discs in the coordinate of a disc of the chain lose no energy. -/
theorem isLevel [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) (l : Fin (m + 1)) :
    IsLevel 𝒯 L R V (fun n => (T n).scale (s n l)⁻¹)
      (fun n z => scaleFibre (s n l) (u n (q n l + t n l * z)))
      (fun n => Sum.elim (fun j : {j // lev j = l} => (a n j - q n l) / t n l)
        fun i : {i : Fin m // i.castSucc = l} => (q n i.1.succ - q n l) / t n l)
      (fun n => Sum.elim 0 fun i => chainRadius t n i / t n l) (fun n => chainOuter t n l) (T' l)
      (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin m // i.castSucc = l} => x i)
      ((Fin.cons c g : Fin (m + 1) → ι) l)
      (Sum.elim (fun j : {j // lev j = l} => e j) fun i : {i : Fin m // i.castSucc = l} => g i)
      (w l) where
  mem n := hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n l))
  mem_limit := h.mem_part l
  tendsto_target := h.tendsto_part l
  isEndDisc := h.isEndDisc_part l
  tendsto_point := by
    rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact h.tendsto_puncture hS j
    · exact h.tendsto_centre i
  tendsto_size := by
    rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact tendsto_const_nhds
    · exact (h.tendsto_radius i).1
  tendsto_outer := by
    cases l using Fin.cases with
    | zero => exact tendsto_const_nhds
    | succ i => exact (h.tendsto_radius i).2.inv_tendsto_atTop.congr fun n => inv_div _ _
  outer_nonneg n := by
    cases l using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (div_pos (h.unit_pos n _) (h.radius_pos n i)).le
  isBoundedCurve Λ hΛ := by
    have h1 : ∀ᶠ n in atTop, ∀ (i : Fin m) j, i.succ ≤ lev j →
        Λ * |a n j - q n i.succ| < chainRadius t n i :=
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hj =>
        h.eventually_later_puncture hS hj (zero_le_one.trans hΛ)
    have h2 : ∀ᶠ n in atTop, ∀ (i : Fin m) j, lev j ≤ i.castSucc →
        Λ * chainRadius t n i < |a n j - q n i.succ| :=
      eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hj =>
        h.eventually_earlier_puncture hS hj Λ
    filter_upwards [h1, h2] with n h1 h2
    refine (h.isBoundedCurve hS l n).mono (IsTwoLevel.isOpen_levelDomain _ _ _ _ _)
      fun z hz j hzj => ?_
    obtain ⟨h3, h4⟩ := h.of_mem_levelDomain hz
    rcases lt_trichotomy (lev j) l with hj | hj | hj
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hj)
      have h5 : t n i.succ * ‖z‖ = |a n j - q n i.succ| := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hzj,
          add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.unit_pos n _).le]
      exact (h5 ▸ h3 i rfl).not_gt (h2 i j (Fin.le_castSucc_iff.2 hj))
    · exact (IsTwoLevel.affine_ne_iff (h.unit_pos n l)).2 (hz.2 (Sum.inl ⟨j, hj⟩)).1 hzj
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_le (Fin.le_last _)).ne
      have h5 := h4 i rfl
      rw [hzj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
      exact h5.not_gt (h1 i j (Fin.castSucc_lt_iff_succ_le.1 hj))
  energy_le := by
    have := Fintype.ofFinite κ
    refine ⟨V.action c - ∑ j, V.action (e j), Eventually.of_forall fun n => ?_⟩
    rw [← Target.energyMeasure_apply _ _ (IsTwoLevel.isOpen_levelDomain _ _ _ _ _).measurableSet,
      (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
        (h.unit_pos n l) (h.factor_pos n l) (IsTwoLevel.isOpen_levelDomain _ _ _ _ _)]
    exact (measure_mono (subset_univ _)).trans_eq
      ((h.isEndDisc n).energyMeasure_univ hS (h.mem n)).2
  energy_small ε hε := by
    obtain ⟨K, hK, hE⟩ := h.exists_energy_le hS hε
    exact ⟨K l, (hK l).1, (hK l).2, fun Λ hΛ => (hE Λ hΛ).mono fun n hn => hn l _
      ((IsTwoLevel.isOpen_levelDomain _ _ _ _ _).sdiff (hK l).2.isClosed) disjoint_sdiff_left
        fun z hz => h.of_mem_levelDomain hz.1⟩
  tendsto z hz := (h.conv l).tendsto_at hz

/-- **The discs converge to each disc of the chain** at all points, up to the half circles between
the discs, whose radii may be changed by a factor. -/
theorem tendstoDisc [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) (l : Fin (m + 1)) {Λ : ℝ} (hΛ : 1 ≤ Λ) : TendstoDisc
      (fun n => {z | z ∈ upperHalf ∧ (∀ j, q n l + t n l * z ≠ a n j) ∧
        (∀ i : Fin m, i.succ = l → t n l * ‖z‖ ≤ Λ * chainRadius t n i) ∧
        ∀ i : Fin m, i.castSucc = l → chainRadius t n i ≤ Λ * ‖q n l + t n l * z - q n i.succ‖})
      (fun n => Sum.elim (fun j : {j // lev j = l} => (a n j - q n l) / t n l)
        fun i : {i : Fin m // i.castSucc = l} => (q n i.1.succ - q n l) / t n l)
      (fun n z => scaleFibre (s n l) (u n (q n l + t n l * z)))
      (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin m // i.castSucc = l} => x i)
      (w l) := by
  refine (((h.isLevel hS l).div hΛ).tendstoDisc hS).mono fun n z ⟨hz, hza, hz1, hz2⟩ => ?_
  have ht := h.unit_pos n l
  have hΛ0 := one_pos.trans_le hΛ
  refine ⟨hz, ?_, ?_⟩
  · cases l using Fin.cases with
    | zero => simp [chainOuter]
    | succ i =>
      have hr := h.radius_pos n i
      change t n i.succ / chainRadius t n i / Λ * ‖z‖ ≤ 1
      rw [div_div, div_mul_eq_mul_div, div_le_one (mul_pos hr hΛ0), mul_comm (chainRadius t n i)]
      exact hz1 i rfl
  · rintro (⟨j, hj⟩ | ⟨i, hi⟩)
    · exact ⟨(IsTwoLevel.affine_ne_iff ht).1 (hza j), by simp⟩
    · have hr := h.radius_pos n i
      have h1 := hz2 i hi
      rw [norm_affine_sub ht] at h1
      refine ⟨sub_ne_zero.1 (norm_pos_iff.1 (pos_of_mul_pos_right
        (pos_of_mul_pos_right (hr.trans_le h1) hΛ0.le) ht.le)), ?_⟩
      change chainRadius t n i / t n l / Λ ≤ ‖z - ((q n i.succ - q n l) / t n l : ℝ)‖
      rw [div_div, div_le_iff₀ (mul_pos ht hΛ0)]
      exact h1.trans_eq (by ring)

/-- The discs converge to the chain at all points. -/
theorem tendstoChain [Finite κ] (h : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s)
    (hS : IsSetting 𝒯 L R V) : TendstoChain lev a u b x w q t s (chainRadius t) where
  pos := ⟨fun n l => ⟨h.unit_pos n l, h.factor_pos n l⟩, h.radius_pos⟩
  tendsto_radius := h.tendsto_radius
  tendsto l := by simpa only [one_mul] using h.tendstoDisc hS l le_rfl

end IsDiscChain

section

variable (h : IsSetting 𝒯 L R V) [Finite κ] {m : ℕ} {lev : κ → Fin (m + 1)} {e : κ → ι}
  {g : Fin m → ι} {a : ℕ → κ → ℝ} {b : κ → ℝ} {x : Fin m → ℝ} {w : Fin (m + 1) → ℂ → Phase}
  {T' : Fin (m + 1) → Target} {q t s : ℕ → Fin (m + 1) → ℝ}
  (hu : ∀ n, T n ∈ 𝒯 ∧ IsEndDisc (T n) L R V (a n) c e (u n))
  (hw : ∀ l, T' l ∈ 𝒯 ∧ IsEndDisc (T' l) L R V
    (Sum.elim (fun j : {j // lev j = l} => b j) fun i : {i : Fin m // i.castSucc = l} => x i)
    ((Fin.cons c g : Fin (m + 1) → ι) l)
    (Sum.elim (fun j : {j // lev j = l} => e j) fun i : {i : Fin m // i.castSucc = l} => g i) (w l))
  (hT : ∀ l, TendstoTarget (fun n => (T n).scale (s n l)⁻¹) (T' l))
  (hlast : ∀ i j, lev j = i.castSucc → b j < x i)
  (hord : ∀ n i j, (lev i < lev j ∨ lev i = lev j ∧ b i < b j) → a n i < a n j)
  (hpos : ∀ n l, 0 < t n l ∧ 0 < s n l)
  (hq : ∀ l : Fin m, Tendsto (fun n => (q n l.succ - q n l.castSucc) / t n l.castSucc) atTop
    (𝓝 (x l)))
  (ht : ∀ l : Fin m, Tendsto (fun n => t n l.succ / t n l.castSucc) atTop (𝓝 0))
  (hconv : ∀ l, TendstoLocallyUniformlyOn
    (fun n z => scaleFibre (s n l) (u n (q n l + t n l * z))) (w l) atTop {z | 0 < z.im})

include h hu hw hT hlast hord hpos hq ht hconv

/-- **Chains at all points.**  Discs that converge on compact sets to the discs of a chain, and have
its ends, converge to it at all points. -/
theorem IsSetting.exists_tendstoChain : ∃ r, TendstoChain lev a u b x w q t s r :=
  have h1 : IsDiscChain 𝒯 L R V lev T a u c e T' b x g w q t s :=
    ⟨fun n => (hu n).1, fun n => (hu n).2, fun l => (hw l).1, fun l => (hw l).2, hT, hlast, hord,
      fun n l => (hpos n l).1, fun n l => (hpos n l).2, hq, ht, hconv⟩
  ⟨_, h1.tendstoChain h⟩

end

end KnotContact.Compactness
