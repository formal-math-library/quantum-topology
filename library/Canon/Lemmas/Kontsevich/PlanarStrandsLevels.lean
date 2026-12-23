/-
The integrals of the forms of the chords of descending strands over the pairs of decreasing
levels, and the way they split when the box is cut into its upper and its lower half.
-/
import Canon.Lemmas.Kontsevich.PlanarStrandsChords
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pairs of levels of descending strands, and the two halves of the box

The coefficients of degree two of the Kontsevich integral of the strands of
`TangleB.planarStrands` are integrals, over the pairs of levels `h > τ 0 > τ 1 > 0`, of a product
of a function of the upper level and a function of the lower level.  This file writes such an
integral as an iterated integral and splits it when the box of height `2 h` is cut at the height
`h`: both levels lie in the upper half, or the upper level lies in the upper half and the lower
level in the lower half, or both lie in the lower half.  For the forms of the chords this is the
part of degree two of the product formula `Z(A · B) = Z(A) Z(B)`.

## Main results

* `Kontsevich.levelForm_upper`, `Kontsevich.levelForm_lower`: the forms of the chords of the
  two halves.
* `Kontsevich.setIntegral_two_levels_eq_iterated`: the integral over the pairs of decreasing
  levels as an iterated integral.
* `Kontsevich.setIntegral_two_levels_double`: the integral over the pairs of levels of the box of
  height `2 h`, split at the height `h`.
* `Kontsevich.integral_levelForm_double`, `Kontsevich.integral_levelForm_two_levels_double`: the
  integrals of the forms of the chords over the levels and over the pairs of levels of the box
  of height `2 h`, in terms of the two halves.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

open TangleB

section Halves

variable {n : ℕ} (h : ℝ) {x : Fin n → ℝ → ℝ}

/-- The forms of the chords of the upper half of the strands: at the height `τ` of the upper
half, the form of the whole at the height `τ + h`. -/
theorem levelForm_upper (hh : 0 < h) (hx : IsStrandPositions x) (i i' : Fin n) (τ : ℝ) :
    levelForm h (fun i t => x i (t / 2)) i i' τ = levelForm (2 * h) x i i' (τ + h) := by
  have hd : ∀ k s, deriv (fun t => x k (t / 2)) s = deriv (x k) (s / 2) * (1 / 2) := by
    intro k s
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := (hasDerivAt_id' s).div_const 2
    exact ((hx.hasDerivAt k _).comp s h1).deriv
  have hs : (1 - τ / h) / 2 = 1 - (τ + h) / (2 * h) := by
    field_simp
    ring
  unfold levelForm
  simp only [hd, hs]
  congr 1
  field_simp

/-- The forms of the chords of the lower half of the strands: at the height `τ` of the lower
half, the form of the whole at the height `τ`. -/
theorem levelForm_lower (hh : 0 < h) (hx : IsStrandPositions x) (i i' : Fin n) (τ : ℝ) :
    levelForm h (fun i t => x i ((t + 1) / 2)) i i' τ = levelForm (2 * h) x i i' τ := by
  have hd : ∀ k s,
      deriv (fun t => x k ((t + 1) / 2)) s = deriv (x k) ((s + 1) / 2) * (1 / 2) := by
    intro k s
    have h1 : HasDerivAt (fun t : ℝ => (t + 1) / 2) (1 / 2) s :=
      ((hasDerivAt_id' s).add_const 1).div_const 2
    exact ((hx.hasDerivAt k _).comp s h1).deriv
  have hs : (1 - τ / h + 1) / 2 = 1 - τ / (2 * h) := by
    field_simp
    ring
  unfold levelForm
  simp only [hd, hs]
  congr 1
  field_simp

end Halves

section Levels

variable (h : ℝ)

/-- **The integral over the pairs of decreasing levels, as an iterated integral.**  Over the
pairs of levels `h > τ 0 > τ 1 > 0`, the integral of the product of a function `f` of the upper
level and a function `g` of the lower level is the integral over the upper level `t` of `f t`
times the integral of `g` over the levels below `t`. -/
theorem setIntegral_two_levels_eq_iterated {S : Set (Fin 2 → ℝ)}
    (hS : ∀ τ, τ ∈ S ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h) {F : (Fin 2 → ℝ) → ℂ} {f g : ℝ → ℂ}
    (hF : ∀ τ ∈ S, F τ = f (τ 0) * g (τ 1)) (hf : IntegrableOn f (Ioo 0 h))
    (hg : IntegrableOn g (Ioo 0 h)) :
    ∫ τ in S, F τ = ∫ t in Ioo (0 : ℝ) h, f t * ∫ u in Ioo (0 : ℝ) t, g u := by
  rw [setIntegral_congr_fun (measurableSet_two_levels h hS) hF]
  set φ : ℝ × ℝ → ℂ := {z : ℝ × ℝ | z.2 < z.1}.indicator fun z => f z.1 * g z.2 with hφ
  have hD : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hsub : S ⊆ MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) := by
    intro τ hτ
    obtain ⟨h10, h1, h0⟩ := (hS τ).1 hτ
    exact ⟨⟨h1.trans h10, h0⟩, h1, h10.trans h0⟩
  have hQ : MeasurableSet
      (MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) : Set (Fin 2 → ℝ)) :=
    MeasurableEquiv.finTwoArrow.measurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have h1 : ∫ τ in S, f (τ 0) * g (τ 1) = ∫ τ in S, φ (MeasurableEquiv.finTwoArrow τ) := by
    refine setIntegral_congr_fun (measurableSet_two_levels h hS) fun τ hτ => ?_
    have hmem : MeasurableEquiv.finTwoArrow τ ∈ {z : ℝ × ℝ | z.2 < z.1} := ((hS τ).1 hτ).1
    rw [hφ, Set.indicator_of_mem hmem]
    rfl
  have hzero : ∀ τ ∈ MeasurableEquiv.finTwoArrow ⁻¹' (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h) \ S,
      φ (MeasurableEquiv.finTwoArrow τ) = 0 := by
    rintro τ ⟨⟨⟨-, h0'⟩, h1, -⟩, hτ⟩
    have hnot : MeasurableEquiv.finTwoArrow τ ∉ {z : ℝ × ℝ | z.2 < z.1} := fun hlt =>
      hτ ((hS τ).2 ⟨hlt, h1, h0'⟩)
    rw [hφ, Set.indicator_of_notMem hnot]
  have hint : IntegrableOn φ (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    unfold IntegrableOn
    rw [← Measure.prod_restrict]
    exact (hf.mul_prod hg).indicator hD
  rw [h1, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQ hsub hzero,
    (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) φ (Ioo (0 : ℝ) h ×ˢ Ioo (0 : ℝ) h),
    Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hφt : (fun y => φ (t, y)) = (Iio t).indicator fun y => f t * g y := by
    funext y
    by_cases hy : y < t
    · rw [hφ, Set.indicator_of_mem (show (t, y) ∈ {z : ℝ × ℝ | z.2 < z.1} from hy),
        Set.indicator_of_mem (show y ∈ Iio t from hy)]
    · rw [hφ, Set.indicator_of_notMem (show (t, y) ∉ {z : ℝ × ℝ | z.2 < z.1} from hy),
        Set.indicator_of_notMem (show y ∉ Iio t from hy)]
  have hset : Ioo (0 : ℝ) h ∩ Iio t = Ioo 0 t := by
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.trans ht.2⟩, hy.2⟩⟩
  rw [hφt, setIntegral_indicator measurableSet_Iio, integral_const_mul, hset]

/-- **The iterated integral over the levels of the box of height `2 h`, split at the height
`h`.**  The three summands are the parts in which both levels lie in the upper half, the upper
level lies in the upper half and the lower level in the lower half, and both levels lie in the
lower half. -/
theorem integral_iterated_double (hh : 0 < h) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * h))) (hg : ContinuousOn g (Icc 0 (2 * h))) :
    ∫ t in Ioo (0 : ℝ) (2 * h), f t * ∫ u in Ioo (0 : ℝ) t, g u =
      (∫ t in Ioo (0 : ℝ) h, f (t + h) * ∫ u in Ioo (0 : ℝ) t, g (u + h)) +
        (∫ t in Ioo (0 : ℝ) h, f (t + h)) * (∫ u in Ioo (0 : ℝ) h, g u) +
          ∫ t in Ioo (0 : ℝ) h, f t * ∫ u in Ioo (0 : ℝ) t, g u := by
  have conv : ∀ {a : ℝ} (φ : ℝ → ℂ), 0 ≤ a →
      ∫ t in Ioo (0 : ℝ) a, φ t = ∫ t in (0 : ℝ)..a, φ t := by
    intro a φ ha
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  have inner : ∀ (φ ψ : ℝ → ℂ) (a : ℝ),
      ∫ t in Ioo (0 : ℝ) a, φ t * ∫ u in Ioo (0 : ℝ) t, ψ u =
        ∫ t in Ioo (0 : ℝ) a, φ t * ∫ u in (0 : ℝ)..t, ψ u := by
    intro φ ψ a
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [conv ψ ht.1.le]
  have h2h : (0 : ℝ) ≤ 2 * h := by positivity
  rw [inner f g (2 * h), inner f g h, inner (fun t => f (t + h)) (fun u => g (u + h)) h,
    conv _ h2h, conv _ hh.le, conv _ hh.le, conv _ hh.le, conv _ hh.le]
  have m0 : (0 : ℝ) ∈ Icc 0 (2 * h) := ⟨le_rfl, h2h⟩
  have m1 : h ∈ Icc 0 (2 * h) := ⟨hh.le, by linarith⟩
  have m2 : 2 * h ∈ Icc 0 (2 * h) := ⟨h2h, le_rfl⟩
  have hgi : ∀ a b : ℝ, a ∈ Icc 0 (2 * h) → b ∈ Icc 0 (2 * h) →
      IntervalIntegrable g volume a b := fun a b ha hb =>
    (hg.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hGc : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, g u) (Icc 0 (2 * h)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 2 * h) (f := g)
      (μ := volume) (by rw [uIcc_of_le h2h]; exact hg.integrableOn_Icc)
    rwa [uIcc_of_le h2h] at hc
  have hfG : ContinuousOn (fun t => f t * ∫ u in (0 : ℝ)..t, g u) (Icc 0 (2 * h)) :=
    hf.mul hGc
  have hfGi : ∀ a b : ℝ, a ∈ Icc 0 (2 * h) → b ∈ Icc 0 (2 * h) →
      IntervalIntegrable (fun t => f t * ∫ u in (0 : ℝ)..t, g u) volume a b := fun a b ha hb =>
    (hfG.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hmaps : MapsTo (fun σ : ℝ => σ + h) (Icc 0 h) (Icc 0 (2 * h)) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hadd : ContinuousOn (fun σ : ℝ => σ + h) (Icc 0 h) :=
    (continuous_id.add continuous_const).continuousOn
  have hfs : ContinuousOn (fun σ => f (σ + h)) (Icc 0 h) := hf.comp hadd hmaps
  have hgs : ContinuousOn (fun σ => g (σ + h)) (Icc 0 h) := hg.comp hadd hmaps
  have hGs : ContinuousOn (fun σ => ∫ u in (0 : ℝ)..σ, g (u + h)) (Icc 0 h) := by
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := h)
      (f := fun u => g (u + h)) (μ := volume)
      (by rw [uIcc_of_le hh.le]; exact hgs.integrableOn_Icc)
    rwa [uIcc_of_le hh.le] at hc
  have hshift : ∫ t in h..2 * h, f t * ∫ u in (0 : ℝ)..t, g u =
      ∫ σ in (0 : ℝ)..h, f (σ + h) * ∫ u in (0 : ℝ)..σ + h, g u := by
    rw [intervalIntegral.integral_comp_add_right (fun t => f t * ∫ u in (0 : ℝ)..t, g u) h,
      zero_add, ← two_mul]
  have hsplit : ∀ σ ∈ Icc (0 : ℝ) h, ∫ u in (0 : ℝ)..σ + h, g u =
      (∫ u in (0 : ℝ)..h, g u) + ∫ u in (0 : ℝ)..σ, g (u + h) := by
    intro σ hσ
    rw [intervalIntegral.integral_comp_add_right g h, zero_add,
      intervalIntegral.integral_add_adjacent_intervals (hgi 0 h m0 m1)
        (hgi h (σ + h) m1 (hmaps hσ))]
  have hcongr : ∫ σ in (0 : ℝ)..h, f (σ + h) * ∫ u in (0 : ℝ)..σ + h, g u =
      ∫ σ in (0 : ℝ)..h, (f (σ + h) * (∫ u in (0 : ℝ)..h, g u) +
        f (σ + h) * ∫ u in (0 : ℝ)..σ, g (u + h)) := by
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hh.le] at hσ
    rw [hsplit σ hσ, mul_add]
  have hi₁ : IntervalIntegrable (fun σ => f (σ + h) * ∫ u in (0 : ℝ)..h, g u) volume 0 h :=
    (hfs.mul continuousOn_const).intervalIntegrable_of_Icc hh.le
  have hi₂ : IntervalIntegrable (fun σ => f (σ + h) * ∫ u in (0 : ℝ)..σ, g (u + h)) volume 0 h :=
    (hfs.mul hGs).intervalIntegrable_of_Icc hh.le
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfGi 0 h m0 m1) (hfGi h (2 * h) m1 m2),
    hshift, hcongr, intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_mul_const]
  ring

/-- **The integral over the pairs of levels of the box of height `2 h`, split at the height
`h`.**  Over the pairs of levels `2 h > τ 0 > τ 1 > 0`, the integral of the product of a
function `f` of the upper level and a function `g` of the lower level is the sum of three
parts: the integral of the same product over the pairs of levels of the upper half, the product
of the integral of `f` over the upper half and the integral of `g` over the lower half, and the
integral of the product over the pairs of levels of the lower half. -/
theorem setIntegral_two_levels_double (hh : 0 < h) {S₂ S₁ : Set (Fin 2 → ℝ)}
    (hS₂ : ∀ τ, τ ∈ S₂ ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < 2 * h)
    (hS₁ : ∀ τ, τ ∈ S₁ ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 (2 * h))) (hg : ContinuousOn g (Icc 0 (2 * h))) :
    ∫ τ in S₂, f (τ 0) * g (τ 1) =
      (∫ τ in S₁, f (τ 0 + h) * g (τ 1 + h)) +
        (∫ t in Ioo (0 : ℝ) h, f (t + h)) * (∫ t in Ioo (0 : ℝ) h, g t) +
          ∫ τ in S₁, f (τ 0) * g (τ 1) := by
  have h2h : (0 : ℝ) ≤ 2 * h := by positivity
  have hsub : Icc (0 : ℝ) h ⊆ Icc 0 (2 * h) := Icc_subset_Icc_right (by linarith)
  have hmaps : MapsTo (fun σ : ℝ => σ + h) (Icc 0 h) (Icc 0 (2 * h)) := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hadd : ContinuousOn (fun σ : ℝ => σ + h) (Icc 0 h) :=
    (continuous_id.add continuous_const).continuousOn
  have int : ∀ {a : ℝ} {φ : ℝ → ℂ}, ContinuousOn φ (Icc 0 a) → IntegrableOn φ (Ioo 0 a) :=
    fun hφ => hφ.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_two_levels_eq_iterated (2 * h) hS₂ (fun τ _ => rfl) (int hf) (int hg),
    setIntegral_two_levels_eq_iterated h hS₁ (f := fun t => f (t + h)) (g := fun t => g (t + h))
      (fun τ _ => rfl) (int (hf.comp hadd hmaps)) (int (hg.comp hadd hmaps)),
    setIntegral_two_levels_eq_iterated h hS₁ (f := f) (g := g) (fun τ _ => rfl)
      (int (hf.mono hsub)) (int (hg.mono hsub))]
  exact integral_iterated_double h hh hf hg

end Levels

section Forms

variable {n : ℕ} (h : ℝ) {x : Fin n → ℝ → ℝ}

/-- **The form of a chord over the levels of the two halves.**  The integral of the form of a
chord over the levels of the box of height `2 h` is the sum of the integrals of the forms of
that chord in the upper half and in the lower half. -/
theorem integral_levelForm_double (hh : 0 < h) (hx : IsStrandPositions x) {i i' : Fin n}
    (hii' : i < i') :
    ∫ τ in Ioo (0 : ℝ) (2 * h), (levelForm (2 * h) x i i' τ : ℂ) =
      (∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => x i (t / 2)) i i' τ : ℂ)) +
        ∫ τ in Ioo (0 : ℝ) h, (levelForm h (fun i t => x i ((t + 1) / 2)) i i' τ : ℂ) := by
  rw [integral_levelForm (2 * h) (by positivity) hx hii', integral_levelForm h hh hx.upper hii',
    integral_levelForm h hh hx.lower hii', ← Complex.ofReal_add]
  norm_num

/-- **The forms of two chords over the pairs of levels of the two halves.**  Over the pairs of
decreasing levels of the box of height `2 h`, the integral of the product of the form of a
chord at the upper level and the form of a chord at the lower level is the sum of three parts:
the same integral for the upper half, the product of the integral of the first form over the
levels of the upper half and the integral of the second form over the levels of the lower half,
and the same integral for the lower half. -/
theorem integral_levelForm_two_levels_double (hh : 0 < h) (hx : IsStrandPositions x)
    {i₀ i₀' i₁ i₁' : Fin n} (h₀ : i₀ < i₀') (h₁ : i₁ < i₁') {S₂ S₁ : Set (Fin 2 → ℝ)}
    (hS₂ : ∀ τ, τ ∈ S₂ ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < 2 * h)
    (hS₁ : ∀ τ, τ ∈ S₁ ↔ τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h) :
    ∫ τ in S₂, (levelForm (2 * h) x i₀ i₀' (τ 0) : ℂ) * (levelForm (2 * h) x i₁ i₁' (τ 1) : ℂ) =
      (∫ τ in S₁, (levelForm h (fun i t => x i (t / 2)) i₀ i₀' (τ 0) : ℂ) *
          (levelForm h (fun i t => x i (t / 2)) i₁ i₁' (τ 1) : ℂ)) +
        (∫ t in Ioo (0 : ℝ) h, (levelForm h (fun i t => x i (t / 2)) i₀ i₀' t : ℂ)) *
          (∫ t in Ioo (0 : ℝ) h, (levelForm h (fun i t => x i ((t + 1) / 2)) i₁ i₁' t : ℂ)) +
        ∫ τ in S₁, (levelForm h (fun i t => x i ((t + 1) / 2)) i₀ i₀' (τ 0) : ℂ) *
          (levelForm h (fun i t => x i ((t + 1) / 2)) i₁ i₁' (τ 1) : ℂ) := by
  have h2h : (0 : ℝ) < 2 * h := by positivity
  have hc : ∀ {i i' : Fin n}, i < i' →
      ContinuousOn (fun τ => (levelForm (2 * h) x i i' τ : ℂ)) (Icc 0 (2 * h)) := fun hii' =>
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_levelForm (2 * h) h2h hx hii')
  simp only [levelForm_upper h hh hx, levelForm_lower h hh hx]
  exact setIntegral_two_levels_double h hh hS₂ hS₁ (hc h₀) (hc h₁)

end Forms

end Kontsevich

end
