/-
No energy is lost when discs converge to a building that has their ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OneLevel

/-!
# Buildings with the ends of the discs

If discs converge, on compact parts of the open half plane, to the discs of a building of one or two
levels that has their ends, the energies of these add up to that of the discs.  So there is little
energy off compact parts of the discs of the building.

## Main definitions

* `KnotContact.Compactness.IsTwoLevel`: discs that converge to a building on compact sets.

## Main results

* `KnotContact.Compactness.IsTwoLevel.exists_energy_le`: no energy is lost.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ₁ : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {T : ℕ → Target} {T' : Target} {u : ℕ → ℂ → Phase} {w : ℂ → Phase} {c : ι}

/-- The discs `u n` converge, on compact parts of the open half plane, to the disc `w` and, zoomed
in at its punctures `b i` with `i` in `A`, to discs `w' i`; and they have the ends of this building.
-/
structure IsTwoLevel (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) (f : κ → κ₁)
    (A : Set κ₁) (T : ℕ → Target) (a : ℕ → κ → ℝ) (u : ℕ → ℂ → Phase) (c : ι) (e : κ → ι)
    (T' : Target) (b : κ₁ → ℝ) (e₁ : κ₁ → ι) (w : ℂ → Phase) (T'' : κ₁ → Target) (b' : κ → ℝ)
    (w' : κ₁ → ℂ → Phase) (q t s : ℕ → κ₁ → ℝ) : Prop where
  mem : ∀ n, T n ∈ 𝒯
  isEndDisc : ∀ n, IsEndDisc (T n) L R V (a n) c e (u n)
  mem_top : T' ∈ 𝒯
  isEndDisc_top : IsEndDisc T' L R V b c e₁ w
  tendsto_top : TendstoTarget T T'
  mem_lower : ∀ i ∈ A, T'' i ∈ 𝒯
  isEndDisc_lower : ∀ i ∈ A,
    IsEndDisc (T'' i) L R V (fun j : {j // f j = i} => b' j) (e₁ i) (fun j => e j) (w' i)
  tendsto_lower : ∀ i ∈ A, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T'' i)
  existsUnique : ∀ i ∉ A, ∃! j, f j = i
  end_eq : ∀ j, f j ∉ A → e j = e₁ (f j)
  lt : ∀ n j k, (b (f j) < b (f k) ∨ f j = f k ∧ b' j < b' k) → a n j < a n k
  conv : TendstoLocallyUniformlyOn u w atTop {z | 0 < z.im}
  unit_pos : ∀ n, ∀ i ∈ A, 0 < t n i
  factor_pos : ∀ n, ∀ i ∈ A, 0 < s n i
  tendsto_centre : ∀ i ∈ A, Tendsto (fun n => q n i) atTop (𝓝 (b i))
  tendsto_unit : ∀ i ∈ A, Tendsto (fun n => t n i) atTop (𝓝 0)
  conv_lower : ∀ i ∈ A, TendstoLocallyUniformlyOn
    (fun n z => scaleFibre (s n i) (u n (q n i + t n i * z))) (w' i) atTop {z | 0 < z.im}

namespace IsTwoLevel

variable {f : κ → κ₁} {A : Set κ₁} {a : ℕ → κ → ℝ} {e : κ → ι} {b : κ₁ → ℝ} {e₁ : κ₁ → ι}
  {T'' : κ₁ → Target} {b' : κ → ℝ} {w' : κ₁ → ℂ → Phase} {q t s : ℕ → κ₁ → ℝ}

/-- The energies of a building add up to that of the discs. -/
theorem action_sub_eq [Fintype κ] [Fintype κ₁] [Fintype A] [∀ i, Fintype {j // f j = i}]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) :
    V.action c - ∑ j, V.action (e j) = V.action c - ∑ i, V.action (e₁ i) +
      ∑ i : A, (V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)) := by
  classical
  have h1 : ∑ i : A, (V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)) =
      ∑ i, (V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ A)) (by simp)
      fun i => V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)]
    refine Finset.sum_filter_of_ne fun i _ hi => ?_
    by_contra hiA
    obtain ⟨j, hj, hj'⟩ := h.existsUnique i hiA
    have : Unique {j // f j = i} := ⟨⟨⟨j, hj⟩⟩, fun k => Subtype.ext (hj' k k.2)⟩
    refine hi ?_
    have h2 : f (default : {j // f j = i}) = i := (default : {j // f j = i}).2
    rw [Fintype.sum_unique, h.end_eq _ (by rwa [h2]), h2, sub_self]
  have h2 : ∑ i, ∑ j : {j // f j = i}, V.action (e j) = ∑ j, V.action (e j) := by
    rw [← Fintype.sum_sigma' fun i (j : {j // f j = i}) => V.action (e j)]
    exact (Equiv.sigmaFiberEquiv f).sum_comp fun j => V.action (e j)
  rw [h1, Finset.sum_sub_distrib, h2]
  ring

/-- The part of the open half plane in which the discs are curves. -/
theorem ball_im_subset {z : ℂ} : ball z z.im ⊆ {y | 0 < y.im} := fun y hy => by
  have h1 := (Complex.abs_im_le_norm (y - z)).trans_lt (mem_ball_iff_norm.1 hy)
  rw [Complex.sub_im, abs_lt] at h1
  exact show 0 < y.im by linarith [h1.1]

theorem isBoundedCurve_lower (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s)
    (hS : IsSetting 𝒯 L R V) {i : κ₁} (hi : i ∈ A) (n : ℕ) :
    IsBoundedCurve ((T n).scale (s n i)⁻¹) L R upperHalf {z | ∀ j, q n i + t n i * z ≠ a n j}
      fun z => scaleFibre (s n i) (u n (q n i + t n i * z)) :=
  (h.isEndDisc n).isBoundedCurve.comp_affine hS.isFamily hS.isLagrangianCone (h.mem n)
    (h.unit_pos n i hi) (q n i) (h.factor_pos n i hi)

/-- Compact parts of the open half plane carry the energy of the upper disc. -/
theorem exists_carrier_top [Fintype κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O K : Set ℂ, IsOpen O ∧ IsCompact K ∧ O ⊆ K ∧ K ⊆ {z | 0 < z.im} ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (V.action c - ∑ i, V.action (e₁ i)) ≤
        (T n).energyMeasure upperHalf (u n) O + ENNReal.ofReal ε :=
  hS.exists_carrier h.mem h.mem_top h.tendsto_top h.isEndDisc_top (fun z hz => ⟨z.im, hz,
    Eventually.of_forall fun n => (h.isEndDisc n).isBoundedCurve.toIsCurve.mono isOpen_ball
      fun y hy j hj => by
        have h1 := ball_im_subset hy
        rw [hj] at h1
        exact h1.out.ne' (Complex.ofReal_im _)⟩) h.conv hε

/-- Compact parts of the open half plane carry the energies of the lower discs. -/
theorem exists_carrier_lower {i : κ₁} [Fintype {j // f j = i}]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    (hi : i ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ O K : Set ℂ, IsOpen O ∧ IsCompact K ∧ O ⊆ K ∧ K ⊆ {z | 0 < z.im} ∧ ∀ᶠ n in atTop,
      ENNReal.ofReal (V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)) ≤
        (T n).energyMeasure upperHalf (u n) {z | (z - q n i) / t n i ∈ O} + ENNReal.ofReal ε := by
  have hne : ∀ n, ∀ z : ℂ, 0 < z.im → ∀ j, q n i + t n i * z ≠ a n j := fun n z hz j hj => by
    have h1 := congrArg Complex.im hj
    rw [im_affine, Complex.ofReal_im] at h1
    exact (mul_pos (h.unit_pos n i hi) hz).ne' h1
  obtain ⟨O, K, hO, hK, hOK, hK0, h1⟩ := hS.exists_carrier
    (fun n => hS.isFamily.scale_mem _ (h.mem n) _ (inv_pos.2 (h.factor_pos n i hi)))
    (h.mem_lower i hi) (h.tendsto_lower i hi) (h.isEndDisc_lower i hi) (fun z hz => ⟨z.im, hz,
      Eventually.of_forall fun n => (h.isBoundedCurve_lower hS hi n).toIsCurve.mono isOpen_ball
        fun y hy => hne n y (ball_im_subset hy)⟩) (h.conv_lower i hi) hε
  refine ⟨O, K, hO, hK, hOK, hK0, h1.mono fun n hn => ?_⟩
  rwa [← (T n).energyMeasure_comp_affine hS.isFamily (h.mem n) (h.isEndDisc n).isCurve
    (h.unit_pos n i hi) (h.factor_pos n i hi) hO]

/-- For large `n` the lower discs are near their punctures, apart from each other and from a compact
part of the open half plane, and small compared with the half circles that separate the levels. -/
theorem exists_forall_eventually [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) {K₀ : Set ℂ}
    (hK₀ : IsCompact K₀) (hK₀' : K₀ ⊆ {z | 0 < z.im}) :
    ∃ d > 0, (∀ z ∈ K₀, d ≤ z.im) ∧ ∀ M : ℝ, 0 < M → ∀ᶠ n in atTop, ∀ i ∈ A,
      M * √(t n i) < d ∧ M * t n i < √(t n i) ∧ M * t n i < d ∧
        ∀ j ∈ A, j ≠ i → 2 * d < ‖(q n j : ℂ) - q n i‖ := by
  obtain ⟨m, hm, hmK⟩ := hK₀.exists_forall_le' Complex.continuous_im.continuousOn hK₀'
  obtain ⟨d, hd, hdb⟩ := exists_forall_le_of_injective h.isEndDisc_top.1
  refine ⟨min m d, lt_min hm hd, fun z hz => (min_le_left _ _).trans (hmK z hz), fun M hM => ?_⟩
  refine (eventually_all_finite (toFinite A)).2 fun i hi => ?_
  have h1 : Tendsto (fun n => M * √(t n i)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto _).comp (h.tendsto_unit i hi)).const_mul M
  have h2 : Tendsto (fun n => M * t n i) atTop (𝓝 0) := by
    simpa using (h.tendsto_unit i hi).const_mul M
  have h3 : ∀ᶠ n in atTop, ∀ j ∈ A, j ≠ i → 2 * min m d < ‖(q n j : ℂ) - q n i‖ := by
    refine (eventually_all_finite (toFinite A)).2 fun j hj => ?_
    rcases eq_or_ne j i with rfl | hji
    · exact Eventually.of_forall fun n hn => (hn rfl).elim
    have h4 := (((Complex.continuous_ofReal.tendsto _).comp (h.tendsto_centre j hj)).sub
      ((Complex.continuous_ofReal.tendsto _).comp (h.tendsto_centre i hi))).norm
    exact (h4.eventually_const_lt (lt_of_lt_of_le (by linarith [min_le_right m d])
      (hdb i j hji))).mono fun n hn _ => hn
  filter_upwards [h1.eventually_lt_const (lt_min hm hd), h1.eventually_lt_const one_pos,
    h2.eventually_lt_const (lt_min hm hd), h3] with n h1 h1' h2 h3
  refine ⟨h1, ?_, h2, h3⟩
  have h4 := Real.sqrt_pos.2 (h.unit_pos n i hi)
  nlinarith [Real.mul_self_sqrt (h.unit_pos n i hi).le]

/-- **No energy is lost.**  Off compact parts of the discs of the building there is little energy.
-/
theorem exists_energy_le [Finite κ] [Finite κ₁]
    (h : IsTwoLevel 𝒯 L R V f A T a u c e T' b e₁ w T'' b' w' q t s) (hS : IsSetting 𝒯 L R V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ ⊆ {z : ℂ | 0 < z.im}, IsCompact K₀ ∧ ∃ K : κ₁ → Set ℂ,
      (∀ i ∈ A, K i ⊆ {z | 0 < z.im} ∧ IsCompact (K i)) ∧ ∀ Λ ≥ 1, ∀ᶠ n in atTop,
        (T n).energyMeasure upperHalf (u n) ({z | ∀ i ∈ A, √(t n i) < Λ * ‖z - q n i‖} \ K₀) ≤
          ENNReal.ofReal ε ∧ ∀ i ∈ A, (T n).energyMeasure upperHalf (u n)
            {z | ‖z - q n i‖ < Λ * √(t n i) ∧ (z - q n i) / t n i ∉ K i} ≤ ENNReal.ofReal ε := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ₁
  set N : ℝ := ((Fintype.card (Option A) : ℕ) : ℝ) with hN
  have hN0 : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨O₀, K₀, hO₀, hK₀, hOK₀, hK₀0, hE₀⟩ := h.exists_carrier_top hS (div_pos hε hN0)
  choose! O K hO hK hOK hK0 hE using fun i (hi : i ∈ A) =>
    h.exists_carrier_lower hS hi (div_pos hε hN0)
  refine ⟨K₀, hK₀0, hK₀, K, fun i hi => ⟨hK0 i hi, hK i hi⟩, fun Λ hΛ => ?_⟩
  obtain ⟨d, hd, hdK, hd'⟩ := h.exists_forall_eventually hK₀ hK₀0
  obtain ⟨M, hM, hMK⟩ : ∃ M ≥ 1, ∀ i ∈ A, ∀ z ∈ K i, ‖z‖ ≤ M := by
    obtain ⟨M, hM⟩ := ((toFinite A).isCompact_biUnion hK).isBounded.exists_norm_le
    exact ⟨max M 1, le_max_right _ _, fun i hi z hz =>
      (hM z (mem_biUnion hi hz)).trans (le_max_left _ _)⟩
  filter_upwards [hE₀, (eventually_all_finite (toFinite A)).2 hE, hd' (Λ * M) (by positivity)]
    with n hE₀ hE hd'
  have hMt : ∀ i ∈ A, M * t n i ≤ Λ * M * t n i := fun i hi => by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_pos (by positivity) (h.unit_pos n i hi)).le hΛ
  set S : Option A → Set ℂ := fun i => i.elim O₀ fun i => {z | (z - q n i) / t n i ∈ O i} with hS'
  have hSn : ∀ i : A, ∀ z ∈ S (some i), ‖z - q n i‖ ≤ M * t n i := fun i z hz => by
    have h1 := hMK i i.2 _ (hOK i i.2 hz)
    rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg (h.unit_pos n i i.2).le,
      div_le_iff₀ (h.unit_pos n i i.2)] at h1
  have him : ∀ i : κ₁, ∀ z : ℂ, z.im ≤ ‖z - q n i‖ := fun i z => by
    simpa using (le_abs_self _).trans (Complex.abs_im_le_norm (z - q n i))
  have hapart : ∀ i ∈ A, ∀ j ∈ A, ∀ z : ℂ, ‖z - q n i‖ < d → ‖z - q n j‖ < d → j = i :=
    fun i hi j hj z hz hz' => by
      by_contra hij
      have h1 := norm_sub_le_norm_sub_add_norm_sub (q n j : ℂ) z (q n i)
      rw [norm_sub_rev _ z] at h1
      linarith [(hd' i hi).2.2.2 j hj hij]
  have hSm : ∀ i, MeasurableSet (S i)
    | none => hO₀.measurableSet
    | some i => ((hO i i.2).preimage (by fun_prop)).measurableSet
  have h0 : ∀ i : A, Disjoint O₀ (S (some i)) := fun i => disjoint_left.2 fun z hz hz' => by
    linarith [hdK z (hOK₀ hz), him i z, hSn i z hz', hMt i i.2, (hd' i i.2).2.2.1]
  have hSd : Pairwise fun i j => Disjoint (S i) (S j)
    | none, none, hij => (hij rfl).elim
    | none, some j, _ => h0 j
    | some i, none, _ => (h0 i).symm
    | some i, some j, hij => disjoint_left.2 fun z hz hz' => hij (congrArg some (Subtype.ext
        (hapart j j.2 i i.2 z (by linarith [hSn j z hz', hMt j j.2, (hd' j j.2).2.2.1])
          (by linarith [hSn i z hz, hMt i i.2, (hd' i i.2).2.2.1]))))
  have key : ∀ B : Set ℂ, (∀ i, Disjoint B (S i)) →
      (T n).energyMeasure upperHalf (u n) B ≤ ENNReal.ofReal ε := by
    intro B hB
    set m : Option A → ℝ≥0∞ := fun i => i.elim
      (ENNReal.ofReal (V.action c - ∑ i, V.action (e₁ i))) fun i =>
        ENNReal.ofReal (V.action (e₁ i) - ∑ j : {j // f j = i}, V.action (e j)) with hm
    have h1 : (T n).energyMeasure upperHalf (u n) univ =
        ENNReal.ofReal (V.action c - ∑ j, V.action (e j)) :=
      ((h.isEndDisc n).energyMeasure_univ hS (h.mem n)).2
    have h2 : (T n).energyMeasure upperHalf (u n) univ ≤ ∑ i, m i := by
      rw [h1, h.action_sub_eq, Fintype.sum_option]
      refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
      rw [ENNReal.ofReal_sum_of_nonneg fun (i : A) _ => sub_nonneg.2
        ((h.isEndDisc_lower i i.2).energyMeasure_univ hS (h.mem_lower i i.2)).1]
      exact le_rfl
    refine (measure_le_of_carriers hSm hSd hB (m := m) (ε := ENNReal.ofReal (ε / N))
      (fun i => ?_) h2 (h1 ▸ ENNReal.ofReal_ne_top)).trans_eq ?_
    · rcases i with - | i
      · exact hE₀
      · exact hE i i.2
    · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        mul_div_cancel₀ _ hN0.ne']
  have hsqrt : ∀ i ∈ A, Λ * √(t n i) < d := fun i hi => by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)).trans_lt (hd' i hi).1
    exact le_mul_of_one_le_right (by positivity) hM
  refine ⟨key _ fun i => ?_, fun i hi => key _ fun j => ?_⟩
  · rcases i with - | i
    · exact disjoint_left.2 fun z hz hz' => hz.2 (hOK₀ hz')
    · refine disjoint_left.2 fun z hz hz' => ?_
      have h1 := hz.1 i i.2
      have h2 := mul_le_mul_of_nonneg_left (hSn i z hz') (zero_le_one.trans hΛ)
      linarith [(hd' i i.2).2.1]
  · rcases j with - | j
    · exact disjoint_left.2 fun z hz hz' => by
        linarith [hdK z (hOK₀ hz'), him i z, hz.1, hsqrt i hi]
    · refine disjoint_left.2 fun z hz hz' => hz.2 ?_
      have h1 := hapart i hi j j.2 z (hz.1.trans (hsqrt i hi))
        (by linarith [hSn j z hz', hMt j j.2, (hd' j j.2).2.2.1])
      rw [← h1]
      exact hOK j j.2 hz'

end IsTwoLevel

end KnotContact.Compactness
