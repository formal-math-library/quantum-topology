/-
Almost every perturbation separates, at nonzero speed, the coinciding critical values of the
two end knots of a family.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight
import Canon.Lemmas.Analysis.NondegenerateCritical
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Perturbed heights at the two ends of a family of knots

At the times `0` and `1` the damping function `Kontsevich.Invariance.timeCut` vanishes, so the
perturbed height of a family `F` of knots is the height of the knot itself, whatever the
perturbation; but its derivative in the time there contains the second coordinate of the
polynomial field `Reidemeister.Smooth.pertField S D p` along the knot, with the nonzero factor
`deriv timeCut`.  The difference of the values of this coordinate at two different points of
space is a nonzero linear functional of the coefficients `p`, so each of its level sets is a
proper affine subspace, which is null for every Haar measure.  A Morse knot has finitely many
critical parameters in a period, hence for almost every `p` the heights of two critical points
of the end knot at different places of the circle move at different speeds.

## Main definitions

* `Kontsevich.Invariance.pertDiffL`: the difference of the second coordinates of the perturbation
  field at two points, as a linear functional of the coefficients.

## Main results

* `Kontsevich.Invariance.exists_pertDiffL_ne_zero`, `Kontsevich.Invariance.ae_pertDiffL_ne`: the
  functional of two different points is not zero, and almost never takes a given value.
* `Kontsevich.Invariance.pertHeight_eq_height`, `Kontsevich.Invariance.deriv_pertHeight_time`:
  the perturbed height and its derivative in the time where the damping function vanishes.
* `Kontsevich.Invariance.ae_pertHeight_pair_end`: almost every perturbation separates at nonzero
  speed the critical values of the knot at the time `0` or `1`.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The difference of the second coordinates of the perturbation field at two points, as a
linear functional of the coefficients. -/
def pertDiffL (S D : ℕ) (x x' : EuclideanSpace ℝ (Fin 3)) :
    (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ where
  toFun p := (pertField S D p x) 1 - (pertField S D p x') 1
  map_add' p q := by
    rw [pertField_add, pertField_add]
    simp only [PiLp.add_apply]
    ring
  map_smul' c p := by
    rw [pertField_smul, pertField_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The functional `pertDiffL` of two different points does not vanish. -/
theorem exists_pertDiffL_ne_zero {S D : ℕ} (hS : 3 ≤ S) (hD : 1 ≤ D)
    {x x' : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x') : ∃ p, pertDiffL S D x x' p ≠ 0 := by
  obtain ⟨s₀, hs₀, hsep⟩ := exists_sepFun_ne_zero ({()} : Finset Unit) (fun _ => x - x')
    (fun _ _ => sub_ne_zero.mpr hx) (S := 3) (by simp)
  have hsep' : sepFun s₀ x - sepFun s₀ x' ≠ 0 := by
    rw [← sepFun_sub]
    exact hsep () (Finset.mem_singleton_self _)
  refine ⟨fun s m => if (s : ℕ) = s₀ then
    (if m = (⟨1, by omega⟩ : Fin (D + 1)) then vert 1 else 0) else 0, ?_⟩
  have key : ∀ y : EuclideanSpace ℝ (Fin 3),
      (pertField S D (fun s m => if (s : ℕ) = s₀ then
        (if m = (⟨1, by omega⟩ : Fin (D + 1)) then vert 1 else 0) else 0) y) 1 = sepFun s₀ y := by
    intro y
    rw [pertField_single (lt_of_lt_of_le hs₀ hS),
      Finset.sum_eq_single (⟨1, by omega⟩ : Fin (D + 1))]
    · simp [vert]
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  show (pertField S D _ x) 1 - (pertField S D _ x') 1 ≠ 0
  rw [key x, key x']
  exact hsep'

/-- For almost every coefficient vector the difference of the second coordinates of the
perturbation field at two different points is not a given number: the exceptions form a proper
affine subspace. -/
theorem ae_pertDiffL_ne {S D : ℕ} (hS : 3 ≤ S) (hD : 1 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure]
    {x x' : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x') (d : ℝ) :
    ∀ᵐ p ∂μ, pertDiffL S D x x' p ≠ d := by
  obtain ⟨p₁, hp₁⟩ := exists_pertDiffL_ne_zero hS hD hx
  set L := pertDiffL S D x x' with hL
  set p₀ := (d / L p₁) • p₁ with hp₀
  have hLp₀ : L p₀ = d := by rw [hp₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp₁]
  have hset : {p | L p = d} = (AffineSubspace.mk' p₀ (LinearMap.ker L) : Set _) := by
    ext p
    simp [AffineSubspace.mem_mk', LinearMap.mem_ker, map_sub, hLp₀, sub_eq_zero]
  have hne : AffineSubspace.mk' p₀ (LinearMap.ker L) ≠ ⊤ := by
    intro h
    have hmem : p₀ + p₁ ∈ AffineSubspace.mk' p₀ (LinearMap.ker L) :=
      h ▸ AffineSubspace.mem_top _ _ _
    rw [AffineSubspace.mem_mk'] at hmem
    simp only [vsub_eq_sub, add_sub_cancel_left, LinearMap.mem_ker] at hmem
    exact hp₁ hmem
  have h0 : μ {p | L p = d} = 0 := by
    rw [hset]
    exact Measure.addHaar_affineSubspace μ _ hne
  exact measure_eq_zero_iff_ae_notMem.mp h0

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- At a time where the damping function vanishes the perturbed height is the height of the
knot. -/
theorem pertHeight_eq_height (S D : ℕ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    {a : ℝ} (ha : timeCut a = 0) : pertHeight S D p F a = (F a).height 0 := by
  funext s
  simp [pertHeight, ha, Knot.Link.height]

/-- The derivative in the time of the perturbed height, at a time where the damping function
vanishes: the derivative of the height of the family plus the derivative of the damping function
times the second coordinate of the perturbation field. -/
theorem deriv_pertHeight_time (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : timeCut a = 0) (s : ℝ) :
    deriv (fun v => pertHeight S D p F v s) a =
      deriv (fun v => F v 0 s 2) a + deriv timeCut a * (pertField S D p (F a 0 s)) 1 := by
  have hcurve : ContDiff ℝ ∞ fun v : ℝ => F v 0 s :=
    hF.comp (contDiff_id.prodMk contDiff_const)
  have h1 : DifferentiableAt ℝ (fun v => F v 0 s 2) a :=
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      hcurve).differentiable (by simp)) a
  have h2 : DifferentiableAt ℝ (fun v => (pertField S D p (F v 0 s)) 1) a :=
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      ((contDiff_pertField_right S D p).comp hcurve)).differentiable (by simp)) a
  have h3 : DifferentiableAt ℝ timeCut a := (contDiff_timeCut.differentiable (by simp)) a
  have h := (h1.hasDerivAt.add (h3.hasDerivAt.mul h2.hasDerivAt)).deriv
  have hfun : (fun v => pertHeight S D p F v s) =
      (fun v => F v 0 s 2) + (timeCut * fun v => (pertField S D p (F v 0 s)) 1) := rfl
  rw [hfun, h, ha]
  ring

/-- **Separation of the critical values of the end knots.**  At the time `0` or `1`, where the
knot of the family is a Morse knot, for almost every perturbation the heights of two critical
points with different positions on the circle move at different speeds. -/
theorem ae_pertHeight_pair_end (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure]
    {a : ℝ} (ha : a = 0 ∨ a = 1) (hM : (F a).IsMorse) :
    ∀ᵐ p ∂μ, ∀ s s', deriv (pertHeight S D p F a) s = 0 →
      deriv (pertHeight S D p F a) s' = 0 →
      pertHeight S D p F a s = pertHeight S D p F a s' →
      (¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) →
      deriv (fun v => pertHeight S D p F v s) a ≠ deriv (fun v => pertHeight S D p F v s') a := by
  have hta : timeCut a = 0 := by
    rcases ha with rfl | rfl
    exacts [timeCut_zero, timeCut_one]
  have hda : deriv timeCut a ≠ 0 := by
    rcases ha with rfl | rfl
    · rw [deriv_timeCut_zero]; norm_num
    · rw [deriv_timeCut_one]; norm_num
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hh : ContDiff ℝ 2 ((F a).height 0) :=
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (hF.comp (contDiff_const.prodMk contDiff_id))).of_le (by norm_cast) :
        ContDiff ℝ 2 fun s : ℝ => F a 0 s 2)
  have hfin := NondegenerateCritical.finite_critical hh (hM 0) 0 (2 * Real.pi)
  -- the finitely many pairs of critical parameters in a period
  have hae : ∀ᵐ p ∂μ, ∀ x ∈ hfin.toFinset ×ˢ hfin.toFinset, F a 0 x.1 ≠ F a 0 x.2 →
      pertDiffL S D (F a 0 x.1) (F a 0 x.2) p ≠
        (deriv (fun v => F v 0 x.2 2) a - deriv (fun v => F v 0 x.1 2) a) / deriv timeCut a := by
    rw [Filter.eventually_all_finset]
    intro x _
    by_cases hxx : F a 0 x.1 = F a 0 x.2
    · exact Filter.Eventually.of_forall fun p h => absurd hxx h
    · filter_upwards [ae_pertDiffL_ne (by omega) (by omega) μ hxx
        ((deriv (fun v => F v 0 x.2 2) a - deriv (fun v => F v 0 x.1 2) a) / deriv timeCut a)]
        with p hp _
      exact hp
  -- every parameter is congruent to one in the period
  have hred : ∀ t : ℝ, ∃ t₀ ∈ Icc 0 (2 * Real.pi), ∃ k : ℤ, t₀ = t - k * (2 * Real.pi) := by
    intro t
    refine ⟨toIcoMod hpi 0 t, Ico_subset_Icc_self ?_, toIcoDiv hpi 0 t, ?_⟩
    · simpa using toIcoMod_mem_Ico hpi 0 t
    · rw [toIcoMod, zsmul_eq_mul]
  have hcrit : ∀ (t : ℝ) (k : ℤ), deriv ((F a).height 0) t = 0 →
      deriv ((F a).height 0) (t - k * (2 * Real.pi)) = 0 := by
    intro t k ht
    have hfun : (fun x => (F a).height 0 (x - k * (2 * Real.pi))) = (F a).height 0 := by
      funext x
      show F a 0 (x - k * (2 * Real.pi)) 2 = F a 0 x 2
      rw [((F a).periodic 0).sub_int_mul_eq k]
    rw [← deriv_comp_sub_const, hfun]
    exact ht
  filter_upwards [hae] with p hp s s' hs hs' _ hne
  rw [pertHeight_eq_height S D p hta] at hs hs'
  obtain ⟨s₀, hs₀, k, hk⟩ := hred s
  obtain ⟨s₀', hs₀', k', hk'⟩ := hred s'
  have hFs : ∀ v, F v 0 s₀ = F v 0 s := fun v => by
    rw [hk]
    exact ((F v).periodic 0).sub_int_mul_eq k
  have hFs' : ∀ v, F v 0 s₀' = F v 0 s' := fun v => by
    rw [hk']
    exact ((F v).periodic 0).sub_int_mul_eq k'
  have hm : s₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs₀, by rw [hk]; exact hcrit s k hs⟩
  have hm' : s₀' ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs₀', by rw [hk']; exact hcrit s' k' hs'⟩
  have hneF : F a 0 s₀ ≠ F a 0 s₀' := by
    intro h
    rw [hFs, hFs'] at h
    exact hne ((F a).injective h).2
  have hmain := hp (s₀, s₀') (Finset.mk_mem_product hm hm') hneF
  rw [deriv_pertHeight_time hF S D p hta, deriv_pertHeight_time hF S D p hta]
  intro heq
  apply hmain
  show (pertField S D p (F a 0 s₀)) 1 - (pertField S D p (F a 0 s₀')) 1 = _
  simp only [hFs, hFs']
  rw [eq_div_iff hda]
  linarith

end Invariance

end Kontsevich

end
