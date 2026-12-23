/-
Discs covered by a compact set and cusp half-planes have finite area.
-/
import Canon.Lemmas.Kleinian.Gluing.FiniteAreaCriterion
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity
import Canon.Lemmas.Kleinian.Jordan.DomainCover

/-!
# Discs with cusped covers have finite area

Let every point of a Jordan disc be moved by a group of matrices preserving it into a compact
subset, or high into one of finitely many half-planes inside the disc on each of which an element
of the group acts as a translation by `1`. Then modulo that group the disc has finite area: each
half-plane contributes a vertical half-strip.

## Main results

* `Kleinian.Gluing.hasFiniteArea_of_halfPlanes`: the disc has finite area.
* `Kleinian.Gluing.hasFiniteArea_of_frontier`: so it has when every point of its boundary is
  radial or bounded parabolic for the matrices of its stabiliser.
-/

open Set Complex MeasureTheory Hyperbolic
open scoped MatrixGroups ENNReal

noncomputable section

namespace Kleinian.Gluing

/-- A vertical half-strip has finite area. -/
theorem setLIntegral_strip_lt_top (x₁ x₂ : ℝ) :
    ∫⁻ z in {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ 1 ≤ z.im}, ENNReal.ofReal (1 / z.im ^ 2) < ∞ := by
  set T : ℕ → Set ℂ := fun n => Complex.measurableEquivRealProd ⁻¹'
    (Icc x₁ x₂ ×ˢ Icc ((n : ℝ) + 1) ((n : ℝ) + 2))
  have hsub : {z : ℂ | x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ 1 ≤ z.im} ⊆ ⋃ n, T n := fun z ⟨h1, h2, h3⟩ =>
    mem_iUnion.2 ⟨⌊z.im - 1⌋₊, ⟨h1, h2⟩, by
      show (⌊z.im - 1⌋₊ : ℝ) + 1 ≤ z.im
      linarith [Nat.floor_le (sub_nonneg.2 h3)], by
      show z.im ≤ (⌊z.im - 1⌋₊ : ℝ) + 2
      linarith [Nat.lt_floor_add_one (z.im - 1)]⟩
  refine ((lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)).trans_lt ?_
  have hbound : ∀ n : ℕ, ∫⁻ z in T n, ENNReal.ofReal (1 / z.im ^ 2) ≤
      ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ)) ^ 2) * ENNReal.ofReal (x₂ - x₁) := by
    intro n
    have hm : MeasurableSet (T n) :=
      Complex.measurableEquivRealProd.measurable (measurableSet_Icc.prod measurableSet_Icc)
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (1 / (((n + 1 : ℕ) : ℝ)) ^ 2)) hm
      fun z hz => ENNReal.ofReal_le_ofReal ?_).trans (le_of_eq ?_)
    · push_cast
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hz.2.1 2)
    · rw [setLIntegral_const, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      norm_num
  refine (ENNReal.tsum_le_tsum hbound).trans_lt ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two))]
  exact ENNReal.ofReal_lt_top

/-- If `τ` translates by `1` in the coordinates `M`, its powers translate by integers. -/
theorem moebiusAtInfinity_zpow_of_translation {M τ : SL(2, ℂ)}
    (h : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity M z) =
      moebiusAtInfinity M ((z + 1 : ℂ) : OnePoint ℂ)) (n : ℤ) :
    ∀ z : ℂ, moebiusAtInfinity (τ ^ n) (moebiusAtInfinity M z) =
      moebiusAtInfinity M ((z + n : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => intro z; simp [moebiusAtInfinity_one]
  | succ k ih =>
    intro z
    rw [zpow_add_one, moebiusAtInfinity_mul, h, ih]
    simp [add_assoc, add_comm (1 : ℂ)]
  | pred k ih =>
    intro z
    have e := ih (z - 1)
    rw [zpow_sub_one, moebiusAtInfinity_mul]
    have hback : moebiusAtInfinity τ⁻¹ (moebiusAtInfinity M z) =
        moebiusAtInfinity M ((z - 1 : ℂ) : OnePoint ℂ) := by
      have h' := h (z - 1)
      rw [sub_add_cancel] at h'
      rw [← h', ← moebiusAtInfinity_mul, inv_mul_cancel, moebiusAtInfinity_one]
    rw [hback, e]
    congr 2
    push_cast
    ring

/-- **A disc with a cusped cover has finite area.** -/
theorem hasFiniteArea_of_halfPlanes
    {G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {Γ : Subgroup SL(2, ℂ)}
    (hΓ : Γ ≤ (G ⊓ setStabiliser U).comap moebius) {C : Set (OnePoint ℂ)} (hC : IsCompact C)
    (hCU : C ⊆ U) {ι : Type*} [Finite ι] (M τ : ι → SL(2, ℂ)) (hτ : ∀ j, τ j ∈ Γ)
    (htrans : ∀ j (z : ℂ), moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hM : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U)
    (hcov : ∀ u ∈ U, ∃ γ ∈ Γ, moebiusAtInfinity γ u ∈ C ∨
      ∃ j, ∃ z : ℂ, 1 ≤ z.im ∧ moebiusAtInfinity γ u = moebiusAtInfinity (M j) z) :
    HasFiniteArea G U := by
  refine hasFiniteArea_of_cover hU hC hCU M (fun _ => {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ 1 ≤ z.im})
    hM (fun _ z hz => show 0 < z.im from one_pos.trans_le hz.2.2)
    (fun _ => ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))).measurableSet)
    (fun _ => setLIntegral_strip_lt_top 0 1) fun x hx => ?_
  obtain ⟨γ, hγ, h | ⟨j, z, hz, hjz⟩⟩ := hcov x hx
  · exact ⟨moebius γ, hΓ hγ, .inl (by rwa [sphereMap_moebius])⟩
  · refine ⟨moebius (τ j ^ (-⌊z.re⌋) * γ), hΓ (mul_mem (zpow_mem (hτ j) _) hγ),
      .inr ⟨j, z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · push_cast
      simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re]
      linarith [Int.floor_le z.re]
    · push_cast
      simp only [Complex.add_re, Complex.neg_re, Complex.intCast_re]
      linarith [Int.lt_floor_add_one z.re]
    · simpa using hz
    · rw [sphereMap_moebius, moebiusAtInfinity_mul, hjz,
        moebiusAtInfinity_zpow_of_translation (htrans j)]

/-- **A Jordan disc has finite area** when every point of its boundary is radial or bounded
parabolic for the matrices of its stabiliser. -/
theorem hasFiniteArea_of_frontier
    {G : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U)
    [DiscreteTopology ((G ⊓ setStabiliser U).comap moebius)]
    (h : ∀ x ∈ frontier U, IsRadialPoint ((G ⊓ setStabiliser U).comap moebius) x ∨
      IsBoundedParabolicPoint ((G ⊓ setStabiliser U).comap moebius) (frontier U) x) :
    HasFiniteArea G U := by
  have hinv : ∀ γ ∈ (G ⊓ setStabiliser U).comap moebius, ∀ x ∈ U,
      moebiusAtInfinity γ x ∈ U := fun γ hγ x hx => by
    rw [← sphereMap_moebius]
    exact (mem_setStabiliser.1 hγ.2).subset (mem_image_of_mem _ hx)
  obtain ⟨a, b, -, ha, hb, -, hab, -, -⟩ := hU.exists_three_mem_frontier
  obtain ⟨C, hC, hCU, n, M, τ, hτ, hM, hcov⟩ :=
    Jordan.exists_isCompact_halfPlanes_cover hU.isOpen hinv ⟨a, ha, b, hb, hab⟩ h
  exact hasFiniteArea_of_halfPlanes hU le_rfl hC hCU M τ (fun j => (hτ j).1)
    (fun j => (hτ j).2.2.2) hM hcov

end Kleinian.Gluing
