/-
Functions of degree two on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel

/-!
# Functions of degree two on a closed surface

Functions on a closed quotient `ℍ/Γ` of the half-plane with at most two poles, over the theorem that
a one-form does not have exactly one simple pole.

## Main results

* `meromorphicOrderAt_ne_neg_one`: a one-form does not have exactly one simple pole.
* `HasMultiplier.exists_eq_sub` and `HasMultiplier.exists_eq_add_sub`: multiplicative functions with
  one or two simple poles have as many zeros.
* `exists_moebius_of_isMultiplicative`: the second pole of a function with two simple poles is
  determined by the first, if some differential has a simple zero there.
* `IsMultiplicative.differentials_eq_zero`: a differential that vanishes at one of the two poles
  vanishes at the other.
* `IsMultiplicative.ne_neg_one` and `IsMultiplicative.ne_neg_two`: a function does not have exactly
  one simple or one double pole.
-/

open Complex Set Filter Topology MeasureTheory
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {F : Γ →* Circle} {D D' : ℂ → ℤ} {f f' : ℂ → ℂ}

/-- A one-form on a closed surface does not have exactly one simple pole. -/
theorem meromorphicOrderAt_ne_neg_one (h : IsProperCocompact ι) {q : ℂ → ℂ}
    (hq : MeromorphicOn q upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z,
      q (moebius (ι γ) w) * deriv (moebius (ι γ)) w = q w) {x : ℂ} (hx : x ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1)
    (hreg : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = z) → 0 ≤ meromorphicOrderAt q z) :
    meromorphicOrderAt q x ≠ -1 := fun hpole => by
  classical
  set p := toMeromorphicNFOn q upperHalfPlaneSet with hp
  have hpq : ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, p w = q w := fun z hz =>
    hq.toMeromorphicNFOn_eq_self_on_nhdsNE hz
  have hpa : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = z) → AnalyticAt ℂ p z :=
    fun z hz hn => ((meromorphicNFOn_toMeromorphicNFOn q upperHalfPlaneSet
      hz).meromorphicOrderAt_nonneg_iff_analyticAt).1 (by
        rw [meromorphicOrderAt_toMeromorphicNFOn hq hz]
        exact hreg z hz hn)
  obtain ⟨g, hga, hg0, hg⟩ := (meromorphicOrderAt_eq_int_iff (n := -1) (hq x hx)).1 hpole
  obtain ⟨χ, hχ⟩ := exists_isCutoff h
  have key := hχ.integral_eq_neg_sum_residue h (F := {x}) (q := p) (D := 0) (r := fun _ => g x)
    (by simpa using hx) (by simpa using hfree)
    (fun z hz hn => (hpa z hz (by simpa using hn)).contDiffAt.restrict_scalars ℝ)
    (fun γ z hz hn => ?_) ?_ continuousOn_const (fun z hz hn => ?_)
  · simp [Real.pi_ne_zero, hg0] at key
  · have hn' : ∀ δ, moebius (ι δ) x ≠ z := by simpa using hn
    have hn1 : ¬∃ δ, moebius (ι δ) x = z := fun ⟨δ, hδ⟩ => hn' δ hδ
    have hn2 : ¬∃ δ, moebius (ι δ) x = moebius (ι γ) z := fun ⟨δ, hδ⟩ => hn' (γ⁻¹ * δ) (by
      rw [map_mul, moebius_mul _ _ hx, hδ, map_inv, moebius_inv_moebius _ hz])
    have h1 : ContinuousAt (fun w => p (moebius (ι γ) w) * deriv (moebius (ι γ)) w - p w) z :=
      (((hpa _ (moebius_mem _ hz) hn2).continuousAt.comp
        (analyticAt_moebius (ι γ) hz).1.continuousAt).mul
        (analyticAt_moebius (ι γ) hz).1.deriv.continuousAt).sub (hpa z hz hn1).continuousAt
    have h2 : ∀ᶠ w in 𝓝[≠] z, p (moebius (ι γ) w) * deriv (moebius (ι γ)) w - p w = 0 := by
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hz).eventually (hpq _ (moebius_mem _ hz)),
        hpq z hz, hinv γ z hz] with w h1 h2 h3
      rw [h1, h2, h3, sub_self]
    exact sub_eq_zero.1 (tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun w hw => hw.symm)))
  · rintro y hy
    obtain rfl := Finset.mem_singleton.1 hy
    obtain ⟨P, hP⟩ := hga
    refine ⟨dslope g y, (hP.has_fpower_series_dslope_fslope.analyticAt.contDiffAt).restrict_scalars
      ℝ, ?_⟩
    filter_upwards [hpq y hx, hg, self_mem_nhdsWithin] with w h1 h2 h3
    have h4 : w - y ≠ 0 := sub_ne_zero.2 h3
    rw [h1, h2, dslope_of_ne _ h3, slope_def_field, zpow_neg_one, smul_eq_mul]
    field_simp
    ring
  · rw [dzbar_eq_wirtingerBar, (wirtinger_of_differentiableAt
      (hpa z hz (by simpa using hn)).differentiableAt).2]
    rfl

/-! ### Zeros of multiplicative functions with one or two poles -/

/-- A multiplicative function with one simple pole has one simple zero. -/
theorem HasMultiplier.exists_eq_sub (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h : HasMultiplier ι D F) {x : ℂ} (hx : x ∈ upperHalfPlaneSet) (hDx : D x < 0)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z) :
    ∃ p ∈ upperHalfPlaneSet, EqOn D (orbitDivisor ι p - orbitDivisor ι x) upperHalfPlaneSet := by
  obtain ⟨p, hp, hDp⟩ := h.exists_pos hι hx hDx
  obtain ⟨F', h'⟩ := exists_hasMultiplier_sub hfree hι hp hx
  obtain ⟨f, hf⟩ := h.mul h'.inv
  have key := (hf.eq_zero_of_nonneg hι fun z hz => ?_).2
  · refine ⟨p, hp, fun z hz => ?_⟩
    have := key z hz
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at this ⊢
    omega
  · have h1 := hD z hz
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    by_cases hz' : ∃ γ, moebius (ι γ) p = z
    · have h2 := orbitDivisor_nonneg (ι := ι) x z
      rw [orbitDivisor_of_mem hz']
      obtain ⟨γ, rfl⟩ := hz'
      rw [h.divisor_moebius γ hp]
      omega
    · rw [orbitDivisor_of_notMem hz']
      omega

/-- A multiplicative function with two simple poles has two zeros. -/
theorem HasMultiplier.exists_eq_add_sub (hι : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (h : HasMultiplier ι D F) {x y : ℂ} (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet)
    (hxy : ¬∃ γ, moebius (ι γ) x = y) (hDy : D y < 0)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z + orbitDivisor ι y z)
    {p : ℂ} (hp : p ∈ upperHalfPlaneSet) (hDp : 0 < D p) :
    ∃ q ∈ upperHalfPlaneSet, EqOn D (orbitDivisor ι p + orbitDivisor ι q - orbitDivisor ι x -
      orbitDivisor ι y) upperHalfPlaneSet := by
  obtain ⟨F', h'⟩ := exists_hasMultiplier_sub hfree hι hp hx
  have hpy : ¬∃ γ, moebius (ι γ) p = y := by
    rintro ⟨γ, rfl⟩
    rw [h.divisor_moebius γ hp] at hDy
    omega
  obtain ⟨q, hq, hDq⟩ := (h.mul h'.inv).exists_eq_sub hι hfree hy (by
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, orbitDivisor_of_notMem hxy,
        orbitDivisor_of_notMem hpy]
      omega) fun z hz => by
    have h1 := hD z hz
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
    by_cases hz' : ∃ γ, moebius (ι γ) p = z
    · have h2 := orbitDivisor_nonneg (ι := ι) x z
      have h3 := orbitDivisor_nonneg (ι := ι) y z
      rw [orbitDivisor_of_mem hz']
      obtain ⟨γ, rfl⟩ := hz'
      rw [h.divisor_moebius γ hp]
      omega
    · rw [orbitDivisor_of_notMem hz']
      omega
  refine ⟨q, hq, fun z hz => ?_⟩
  have := hDq hz
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at this ⊢
  omega

/-! ### Orders of a function minus a constant -/

/-- Subtracting a constant does not change the order at a pole. -/
theorem meromorphicOrderAt_sub_const_of_neg {z : ℂ} (hz : meromorphicOrderAt f z < 0) (c : ℂ) :
    meromorphicOrderAt (fun w => f w - c) z = meromorphicOrderAt f z := by
  have h1 : (fun w => f w - c) = f + fun _ => -c := funext fun w => sub_eq_add_neg _ _
  rw [h1]
  exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
    (hz.trans_le analyticAt_const.meromorphicOrderAt_nonneg)

/-- Subtracting a constant does not create poles. -/
theorem meromorphicOrderAt_sub_const_nonneg {z : ℂ} (hf : MeromorphicAt f z)
    (hz : 0 ≤ meromorphicOrderAt f z) (c : ℂ) :
    0 ≤ meromorphicOrderAt (fun w => f w - c) z := by
  obtain ⟨b, hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf hz
  exact (tendsto_nhds_iff_meromorphicOrderAt_nonneg (hf.sub (MeromorphicAt.const _ _))).1
    ⟨b - c, hb.sub_const c⟩

/-- The function minus its limit has a zero. -/
theorem one_le_meromorphicOrderAt_sub_const {z c : ℂ} (hf : MeromorphicAt f z)
    (hc : Tendsto f (𝓝[≠] z) (𝓝 c)) : 1 ≤ meromorphicOrderAt (fun w => f w - c) z := by
  have h0 : Tendsto (fun w => f w - c) (𝓝[≠] z) (𝓝 0) := by simpa using hc.sub_const c
  have h1 : 0 < meromorphicOrderAt (fun w => f w - c) z :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hf.sub (MeromorphicAt.const c z))).1 h0
  cases hm : meromorphicOrderAt (fun w => f w - c) z with
  | top => exact le_top
  | coe m =>
    rw [hm] at h1
    exact_mod_cast h1

/-- An invariant function has one order along an orbit. -/
theorem meromorphicOrderAt_moebius {g : ℂ → ℂ} {a : SL(2, ℝ)} {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (h : ∀ᶠ w in 𝓝[≠] z, g (moebius a w) = g w) :
    meromorphicOrderAt g (moebius a z) = meromorphicOrderAt g z := by
  rw [← meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moebius a hz).1
    (analyticAt_moebius a hz).2]
  exact meromorphicOrderAt_congr h

/-- A differential changes by the derivative of the transformation. -/
theorem differentials_moebius_mul_deriv (ω : differentials ι) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    ω.1 (moebius (ι γ) z) * deriv (moebius (ι γ)) z = ω.1 z := by
  rw [ω.2.2.1 γ z hz, deriv_moebius_eq _ hz, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), one_mul]

/-- A differential is analytic on the half-plane. -/
theorem analyticAt_differentials (ω : differentials ι) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    AnalyticAt ℂ ω.1 z :=
  ω.2.1.analyticOnNhd isOpen_upperHalfPlaneSet z hz

/-- An invariant function times a differential does not have exactly one simple pole. -/
theorem meromorphicOrderAt_mul_differentials_ne (h : IsProperCocompact ι)
    (hf : MeromorphicOn f upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ᶠ w in 𝓝[≠] z, f (moebius (ι γ) w) = f w)
    (ω : differentials ι) {x : ℂ} (hx : x ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1)
    (hreg : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) x = z) →
      0 ≤ meromorphicOrderAt f z + meromorphicOrderAt ω.1 z) :
    meromorphicOrderAt f x + meromorphicOrderAt ω.1 x ≠ -1 := by
  have hω : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt ω.1 z := fun z hz =>
    (analyticAt_differentials ω hz).meromorphicAt
  rw [← meromorphicOrderAt_mul (hf x hx) (hω x hx)]
  refine meromorphicOrderAt_ne_neg_one h (fun z hz => (hf z hz).mul (hω z hz)) (fun γ z hz => ?_) hx
    hfree fun z hz hn => by
      rw [meromorphicOrderAt_mul (hf z hz) (hω z hz)]
      exact hreg z hz hn
  filter_upwards [hinv γ z hz, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)]
    with w hw hwU
  rw [Pi.mul_apply, Pi.mul_apply, hw, mul_assoc, differentials_moebius_mul_deriv ω γ hwU]

/-- The order of an invariant function with simple poles minus its value at a point. -/
theorem le_meromorphicOrderAt_sub_const (hf : IsMultiplicative ι 1 D f) {y y' z c : ℂ}
    (hy' : y' ∈ upperHalfPlaneSet) (hn : ¬∃ γ, moebius (ι γ) y' = y)
    (hy : y ∈ upperHalfPlaneSet) (hc : Tendsto f (𝓝[≠] y') (𝓝 c)) (hz : z ∈ upperHalfPlaneSet)
    (hDz : 0 ≤ D z + orbitDivisor ι y z) :
    ((orbitDivisor ι y' z - orbitDivisor ι y z : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun w => f w - c) z := by
  by_cases hz' : ∃ γ, moebius (ι γ) y' = z
  · rw [orbitDivisor_of_mem hz', orbitDivisor_of_notMem fun h =>
      hn (exists_moebius_trans hy' hz' (exists_moebius_symm hy h))]
    obtain ⟨γ, rfl⟩ := hz'
    rw [meromorphicOrderAt_moebius hy']
    · exact_mod_cast one_le_meromorphicOrderAt_sub_const (hf.meromorphicOn y' hy') hc
    · filter_upwards [hf.apply_moebius γ y' hy'] with w hw
      rw [hw]
      simp
  · rw [orbitDivisor_of_notMem hz', zero_sub]
    have h0 := hf.order_eq z hz
    have h1 := orbitDivisor_nonneg (ι := ι) y z
    by_cases hD : D z < 0
    · rw [meromorphicOrderAt_sub_const_of_neg (by rw [h0]; exact_mod_cast hD), h0]
      exact_mod_cast (by omega : -orbitDivisor ι y z ≤ D z)
    · exact le_trans (by exact_mod_cast (by omega : -orbitDivisor ι y z ≤ 0))
        (meromorphicOrderAt_sub_const_nonneg (hf.meromorphicOn z hz)
          (by rw [h0]; exact_mod_cast not_lt.1 hD) c)

/-- **The partner of a point.**  If functions on the surface have simple poles at `x` and `y`, and
at `x` and `y'`, then `y` and `y'` are one point, provided that some differential has a simple zero
at `x`. -/
theorem exists_moebius_of_isMultiplicative (h : IsProperCocompact ι) {x y y' : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet) (hy' : y' ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) x = x → γ = 1) {ω : differentials ι}
    (hω : meromorphicOrderAt ω.1 x = 1) (hf : IsMultiplicative ι 1 D f)
    (hf' : IsMultiplicative ι 1 D' f') (hDx : D x = -1) (hDx' : D' x = -1)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι x z + orbitDivisor ι y z)
    (hD' : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D' z + orbitDivisor ι x z + orbitDivisor ι y' z)
    (hxy : ¬∃ γ, moebius (ι γ) x = y) (hxy' : ¬∃ γ, moebius (ι γ) x = y') :
    ∃ γ, moebius (ι γ) y = y' := by
  by_contra hn
  have hn' : ¬∃ γ, moebius (ι γ) y' = y := fun hs => hn (exists_moebius_symm hy' hs)
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf.meromorphicOn y' hy') (by
    rw [hf.order_eq y' hy']
    have := hD y' hy'
    rw [orbitDivisor_of_notMem hxy', orbitDivisor_of_notMem hn] at this
    exact_mod_cast (by omega : 0 ≤ D y'))
  obtain ⟨c', hc'⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hf'.meromorphicOn y hy) (by
    rw [hf'.order_eq y hy]
    have := hD' y hy
    rw [orbitDivisor_of_notMem hxy, orbitDivisor_of_notMem hn'] at this
    exact_mod_cast (by omega : 0 ≤ D' y))
  have hm : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (fun w => f w - c) z := fun z hz =>
    (hf.meromorphicOn z hz).sub (MeromorphicAt.const _ _)
  have hm' : ∀ z ∈ upperHalfPlaneSet, MeromorphicAt (fun w => f' w - c') z := fun z hz =>
    (hf'.meromorphicOn z hz).sub (MeromorphicAt.const _ _)
  refine meromorphicOrderAt_mul_differentials_ne h
    (f := (fun w => f w - c) * fun w => f' w - c') (fun z hz => (hm z hz).mul (hm' z hz))
    (fun γ z hz => ?_) ω hx hfree (fun z hz hzx => ?_) ?_
  · filter_upwards [hf.apply_moebius γ z hz, hf'.apply_moebius γ z hz] with w h1 h2
    simp [h1, h2]
  · have h1 := hD z hz
    have h2 := hD' z hz
    rw [orbitDivisor_of_notMem hzx, add_zero] at h1 h2
    rw [meromorphicOrderAt_mul (hm z hz) (hm' z hz)]
    have h3 := add_le_add (le_meromorphicOrderAt_sub_const hf hy' hn' hy hc hz h1)
      (le_meromorphicOrderAt_sub_const hf' hy hn hy' hc' hz h2)
    refine add_nonneg (le_trans (le_of_eq ?_) h3)
      (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
    rw [← WithTop.coe_add]
    simp
  · rw [meromorphicOrderAt_mul (hm x hx) (hm' x hx), hω,
      meromorphicOrderAt_sub_const_of_neg (by rw [hf.order_eq x hx, hDx]; decide),
      meromorphicOrderAt_sub_const_of_neg (by rw [hf'.order_eq x hx, hDx']; decide),
      hf.order_eq x hx, hf'.order_eq x hx, hDx, hDx']
    rfl

/-- A differential that vanishes at a point has positive order there. -/
theorem one_le_meromorphicOrderAt_differentials {ω : differentials ι} {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (h0 : ω.1 z = 0) : 1 ≤ meromorphicOrderAt ω.1 z := by
  have h1 := one_le_meromorphicOrderAt_sub_const (c := 0)
    (analyticAt_differentials ω hz).meromorphicAt (by
      rw [← h0]
      exact (analyticAt_differentials ω hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa using h1

/-- A differential that vanishes at a point vanishes on its orbit. -/
theorem differentials_moebius_eq_zero (ω : differentials ι) (γ : Γ) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (h0 : ω.1 z = 0) : ω.1 (moebius (ι γ) z) = 0 := by
  have h1 := differentials_moebius_mul_deriv ω γ hz
  rw [h0] at h1
  exact (mul_eq_zero.1 h1).resolve_right (analyticAt_moebius (ι γ) hz).2

/-- A function with two simple poles gives a relation between the values of the differentials
there. -/
theorem IsMultiplicative.differentials_eq_zero (h : IsProperCocompact ι)
    (hf : IsMultiplicative ι 1 D f) {a b : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hb : b ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) b = b → γ = 1) (hDb : D b = -1)
    (hD : ∀ z ∈ upperHalfPlaneSet, 0 ≤ D z + orbitDivisor ι a z + orbitDivisor ι b z)
    {ω : differentials ι} (h0 : ω.1 a = 0) : ω.1 b = 0 := by
  by_contra hne
  refine meromorphicOrderAt_mul_differentials_ne h hf.meromorphicOn (fun γ z hz => by
    simpa using hf.apply_moebius γ z hz) ω hb hfree (fun z hz hzb => ?_) ?_
  · have h1 := hD z hz
    rw [orbitDivisor_of_notMem hzb, add_zero] at h1
    rw [hf.order_eq z hz]
    by_cases hza : ∃ γ, moebius (ι γ) a = z
    · rw [orbitDivisor_of_mem hza] at h1
      obtain ⟨γ, rfl⟩ := hza
      refine le_trans ?_ (add_le_add (WithTop.coe_le_coe.2 (by omega : -1 ≤ D (moebius (ι γ) a)))
        (one_le_meromorphicOrderAt_differentials hz (differentials_moebius_eq_zero ω γ ha h0)))
      decide
    · rw [orbitDivisor_of_notMem hza, add_zero] at h1
      exact add_nonneg (by exact_mod_cast h1)
        (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg
  · rw [hf.order_eq b hb, hDb, (analyticAt_differentials ω hb).meromorphicOrderAt_eq,
      (analyticAt_differentials ω hb).analyticOrderAt_eq_zero.2 hne]
    rfl

/-- A function on the surface with poles in one orbit alone, and the order of a differential
there. -/
theorem IsMultiplicative.add_meromorphicOrderAt_ne (h : IsProperCocompact ι)
    (hf : IsMultiplicative ι 1 D f) {a : ℂ} (ha : a ∈ upperHalfPlaneSet)
    (hfree : ∀ γ, moebius (ι γ) a = a → γ = 1) (ω : differentials ι)
    (hD : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) a = z) → 0 ≤ D z) :
    (D a : WithTop ℤ) + meromorphicOrderAt ω.1 a ≠ -1 := by
  rw [← hf.order_eq a ha]
  exact meromorphicOrderAt_mul_differentials_ne h hf.meromorphicOn (fun γ z hz => by
    simpa using hf.apply_moebius γ z hz) ω ha hfree fun z hz hza => by
      rw [hf.order_eq z hz]
      exact add_nonneg (by exact_mod_cast hD z hz hza)
        (analyticAt_differentials ω hz).meromorphicOrderAt_nonneg

/-- A function on the surface has no simple pole alone, where some differential does not vanish. -/
theorem IsMultiplicative.ne_neg_one (h : IsProperCocompact ι) (hf : IsMultiplicative ι 1 D f)
    {a : ℂ} (ha : a ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) a = a → γ = 1)
    {ω : differentials ι} (hω : ω.1 a ≠ 0)
    (hD : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) a = z) → 0 ≤ D z) : D a ≠ -1 := fun hDa =>
  hf.add_meromorphicOrderAt_ne h ha hfree ω hD (by
    rw [hDa, (analyticAt_differentials ω ha).meromorphicOrderAt_eq,
      (analyticAt_differentials ω ha).analyticOrderAt_eq_zero.2 hω]
    rfl)

/-- A function on the surface has no double pole alone, where some differential has a simple
zero. -/
theorem IsMultiplicative.ne_neg_two (h : IsProperCocompact ι) (hf : IsMultiplicative ι 1 D f)
    {a : ℂ} (ha : a ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι γ) a = a → γ = 1)
    {ω : differentials ι} (hω : meromorphicOrderAt ω.1 a = 1)
    (hD : ∀ z ∈ upperHalfPlaneSet, (¬∃ γ, moebius (ι γ) a = z) → 0 ≤ D z) : D a ≠ -2 := fun hDa =>
  hf.add_meromorphicOrderAt_ne h ha hfree ω hD (by
    rw [hDa, hω]
    rfl)

end FurtherTheory.Faithful
