/-
The gradient of a perturbation is covariant under isomorphisms of marked bundles.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.SpinPush
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebValueGauge

/-!
# Covariance of the gradient

An isomorphism of bundles that extends to the lifts and carries one connection to another leaves
the cylinder functions unchanged, so it carries the gradient of a perturbation at the one to that at
the other, and critical points of a perturbation to critical points in their class.

## Main results

* `GaugeAnalysis.gradient_eq_conjForm`: covariance of the gradient.
* `GaugeAnalysis.exists_criticalPoint_of_iso`: critical points carried within their class.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb GaugeAnalysis.BifoldConnection MeasureTheory
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A} {B B' : FrameOneForm A}

/-- A one-form conjugated by rotations of the frames. -/
def conjForm (τ : FrameZeroForm A) (b : FrameOneForm A) : FrameOneForm A :=
  fun i x μ => τ i x * b i x μ * star (τ i x)

private theorem conjForm_eq_zero (τ : FrameZeroForm A) {b : FrameOneForm A} {i : A.Index}
    {x : Coord n} (h : b i x = 0) : conjForm τ b i x = 0 := funext fun μ => by
  rw [conjForm, h, Pi.zero_apply, mul_zero, zero_mul]

private theorem star_mul_mul_star {u v : End3} (h : star v = -v) :
    star (u * v * star u) = -(u * v * star u) := by
  rw [star_mul, star_mul, star_star, h, neg_mul_end3, mul_neg_end3, mul_assoc]

private theorem mul_star_mul_star {u v : End3} (h : u * star u = 1) :
    u * (star u * v * star (star u)) * star u = v := by
  rw [star_star, ← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]

/-- An isomorphism of bundles conjugates one-forms of the first to one-forms of the second. -/
theorem isOneForm_conjForm (hτ : P.IsBundleIso Q τ) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    Q.IsOneForm (conjForm τ b) := by
  refine ⟨fun i μ => ((hτ.1 i).clm_comp (hb.1 i μ)).clm_comp
      (contDiff_star.comp_contDiffOn (hτ.1 i)), fun i x hx => conjForm_eq_zero τ (hb.2.1 i x hx),
    fun i x μ => star_mul_mul_star (hb.2.2.1 i x μ), fun i j V ψ hψ r hr hf μ => ?_⟩
  · have hi := hψ.2.1 hr
    have hc := (hψ.2.2.2.2 r hr).symm
    have hj : A.IsRegularPoint j (ψ r) := ⟨hψ.2.2.1 hr, not_not.1 fun h =>
      ((A.chart_mem_iff i r hi).1 (hc ▸ (A.chart_mem_iff j _ (hψ.2.2.1 hr)).2 h)) hf⟩
    have hQ : Q.transition i j r (ψ r) =
        τ j (ψ r) * P.transition i j r (ψ r) * star (τ i r) := by
      rw [← hτ.2.2 i j r (ψ r) ⟨hi, hf⟩ hj hc, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i r hi), mul_one]
    have hsum : ∑ ν, jacobian ψ r ν μ • conjForm τ b j (ψ r) ν =
        τ j (ψ r) * (∑ ν, jacobian ψ r ν μ • b j (ψ r) ν) * star (τ j (ψ r)) := by
      simp only [conjForm, Finset.mul_sum, Finset.sum_mul, GaugeAnalysis.mul_smul_end3,
        GaugeAnalysis.smul_mul_end3]
    rw [hsum, hQ, conjForm]
    simp only [mul_assoc]
    rw [← mul_assoc (star (τ j (ψ r))), (hτ.2.1 j _ hj.1).1, one_mul,
      ← mul_assoc (∑ ν, jacobian ψ r ν μ • b j (ψ r) ν), hb.2.2.2 i j V ψ hψ r hr hf μ,
      ← mul_assoc (star (τ i r)), (hτ.2.1 i r hi).1, one_mul]
    simp only [mul_assoc]

/-- Conjugation by the inverse rotations undoes conjugation on a one-form of a bundle. -/
theorem conjForm_conjForm (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) {b : FrameOneForm A}
    (hb : ∀ i, ∀ x ∉ A.domain i, b i x = 0) :
    conjForm τ (conjForm (fun i x => star (τ i x)) b) = b := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · exact funext fun μ => mul_star_mul_star (mul_star_of_isRotation (hτ i x hx))
  · rw [hb i x hx, conjForm_eq_zero τ (conjForm_eq_zero _ (hb i x hx))]

/-- Rotations that carry `B` to `B'` carry a line through `B` to the conjugate line through `B'`. -/
theorem carries_add_smul (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x)) (h : Carries τ B B')
    (b : FrameOneForm A) (s : ℝ) : Carries τ (B + s • b) (B' + s • conjForm τ b) := by
  intro i x hx μ
  simp only [Pi.add_apply, Pi.smul_apply, conjForm, add_mul, mul_add, GaugeAnalysis.smul_mul_end3,
    GaugeAnalysis.mul_smul_end3, mul_assoc, (hτ i x hx).1, mul_one, h i x hx μ]
  abel

/-- The density of two one-forms is invariant under rotations of the frames. -/
theorem innerDensity_conjForm (g : BifoldMetric A) {i : A.Index} {x : Coord n}
    (h : IsRotation (τ i x)) (a b : FrameOneForm A) :
    Perturbation.innerDensity g i (conjForm τ a) (conjForm τ b) x =
      Perturbation.innerDensity g i a b x := by
  simp only [Perturbation.innerDensity, conjForm, innerEnd_conj h]

variable [IsManifold I ∞ M] (π : Perturbation A U w) (g : BifoldMetric A)
  {L : SpinLift P (U \ (S ∪ w))} {L' : SpinLift Q (U \ (S ∪ w))}

/-- An isomorphism that extends to the lifts leaves the function of a perturbation unchanged. -/
theorem perturbationEval_eq (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) : π.eval L B = π.eval L' B' := by
  unfold Perturbation.eval
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [eval_eq_of_isBundleIso hτ hc hB hB' (MarkedExamples.isOpen_range L) hL
    fun k hk t' y hy => marked_mem t.2 hk hy t']

/-- An isomorphism that extends to the lifts carries gradients to gradients. -/
theorem isGradient_conjForm (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) {ν : FrameOneForm A}
    (hν : π.IsGradient g L B ν) : π.IsGradient g L' B' (conjForm τ ν) := by
  refine ⟨isOneForm_conjForm hτ hν.1, fun i K hK hreg hinj b' hb' hsupp => ?_⟩
  set b := conjForm (fun i x => star (τ i x)) b'
  have hbP : P.IsOneForm b := isOneForm_conjForm (isBundleIso_star hτ) hb'
  have he : conjForm τ b = b' := conjForm_conjForm hτ.2.1 hb'.2.1
  have hd := hν.2 i K hK hreg hinj b hbP fun j y hy hyK => conjForm_eq_zero _ (hsupp j y hy hyK)
  have hf : (fun s : ℝ => π.eval L' (B' + s • b')) = fun s : ℝ => π.eval L (B + s • b) :=
    funext fun s => (perturbationEval_eq π hτ (he ▸ carries_add_smul hτ.2.1 hc b s)
      (isConnection_add hB (isOneForm_smul s hbP)) (isConnection_add hB' (isOneForm_smul s hb'))
      hL).symm
  rw [hf]
  refine hd.congr_deriv (setIntegral_congr_fun hK.measurableSet fun x hx => ?_)
  rw [← he, innerDensity_conjForm g (hτ.2.1 i x (hreg x hx).1)]

variable [T2Space M]

/-- **Covariance of the gradient.**  An isomorphism of bundles that extends to the lifts and
carries `B` to `B'` carries the gradient at `B` to the gradient at `B'`. -/
theorem gradient_eq_conjForm (hτ : P.IsBundleIso Q τ) (hc : Carries τ B B')
    (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    (hL : L.IsCompatible L' (U \ (S ∪ w)) τ) :
    π.gradient g L' B' = conjForm τ (π.gradient g L B) := by
  by_cases h : ∃ ν, π.IsGradient g L B ν
  · obtain ⟨ν, hν⟩ := h
    rw [gradient_eq_of_isGradient hν,
      gradient_eq_of_isGradient (isGradient_conjForm π g hτ hc hB hB' hL hν)]
  · have h' : ¬ ∃ ν, π.IsGradient g L' B' ν := fun ⟨ν, hν⟩ =>
      h ⟨_, isGradient_conjForm π g (isBundleIso_star hτ) (carries_symm hτ.1 hτ.2.1 hc) hB' hB
        (isCompatible_symm hτ hL) hν⟩
    rw [Perturbation.gradient, Perturbation.gradient,
      dif_neg fun e => h' e.exists, dif_neg fun e => h e.exists]
    funext i x μ
    simp [conjForm]

end GaugeAnalysis

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M}

/-- **Critical points carried along isomorphisms.**  For an isomorphism `τ` from the bundle of a
critical point to `Q` that extends to a marking `L₀` of `Q`, the carried connection is critical
for `L₀` and has the class of the point. -/
theorem exists_criticalPoint_of_iso (a : FloerData I S U w) (c : a.CriticalPoint)
    {Q : BifoldBundle a.atlas} {τ : FrameZeroForm a.atlas} (hτ : c.1.bundle.IsBundleIso Q τ)
    {L₀ : SpinLift Q (U \ (S ∪ w))} (hL₀ : L₀.IsMarking U w)
    (hc : c.1.spin.IsCompatible L₀ (U \ (S ∪ w)) τ) :
    Marking.carriedForm τ c.1.form ∈ criticalForms a.metric a.perturbation L₀ ∧
      ∃ c' : a.CriticalPoint,
        c'.1 = ⟨Q, Marking.carriedForm τ c.1.form,
            Marking.isConnection_carriedForm hτ c.1.isConnection, L₀, hL₀⟩ ∧
          (Quot.mk _ c' : a.CriticalClass) = Quot.mk _ c :=
  exists_criticalPoint_push a c hτ hL₀ hc fun i x _ μ => congrFun (congrFun (congrFun
    (gradient_eq_conjForm a.perturbation a.metric hτ (Marking.carries_carriedForm hτ)
      c.1.isConnection (Marking.isConnection_carriedForm hτ c.1.isConnection) hc) i) x) μ

end GaugeAnalysis
