/-
Hitchin's operators on the sections of a line bundle, read in a local section of its circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Operator
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Section

/-!
# Hitchin's operators in a local section

A smooth family of sections of a power of a line bundle is, in a local section of the circle bundle
over a chart, a function on a vector space.  Hitchin's operators of a family of complex structures
act on the germs of these functions by the operators studied before.

## Main results

* `FurtherTheory.Faithful.IsLocalSection.fieldDeriv_eq`: derivatives along horizontal lifts;
* `FurtherTheory.Faithful.IsLocalSection.isGermOf_hitchin`: Hitchin's operators.
-/

open Filter Module Set QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The covariant derivative along the second variable, for a fixed value of the first one. -/
theorem frameCov_eq_fibreCov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ : E → E →L[ℝ] ℝ) (k : ℕ) {f : T × E → ℂ} {z : T × E} (hf : DifferentiableAt ℝ f z) :
    frameCov θ k (fun x => f (z.1, x)) z.2 = fibreCov θ (k * Complex.I) f z := by
  ext v
  have h1 := fderiv_comp_prodMk hf v
  have h2 : frameCov θ k (fun x => f (z.1, x)) z.2 v =
      fderiv ℝ (fun y => f (z.1, y)) z.2 v + f z * (k * Complex.I) * (θ z.2 v : ℂ) := rfl
  rw [h2, h1, fibreCov_apply]
  ring

/-- The derivative of a family of linear maps is determined by its values on vectors along lines. -/
theorem fderiv_apply_eq_of_hasDerivAt {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {z u : E} {w : F} {a : G} (hz : DifferentiableAt ℝ f z)
    (h : HasDerivAt (fun τ : ℝ => f (z + τ • u) w) a 0) : fderiv ℝ f z u w = a := by
  have h2 : HasDerivAt (fun τ : ℝ => z + τ • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have h0 : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • u) := by
    simpa using hz.hasFDerivAt
  have h1 : HasDerivAt (fun τ : ℝ => f (z + τ • u)) (fderiv ℝ f z u) 0 :=
    h0.comp_hasDerivAt (0 : ℝ) h2
  have h3 : HasDerivAt (fun τ : ℝ => f (z + τ • u) w) (fderiv ℝ f z u w) 0 := by
    simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) w)
  exact h3.unique h

/-- The derivative of a family of complex structures in a chart. -/
theorem fderiv_chartFamily {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {c : OpenPartialHomeomorph M E}
    {J J' : T → M → E →L[ℝ] E} {v : T}
    (hJ' : ∀ t x u, HasDerivAt (fun τ : ℝ => J (t + τ • v) x u) (J' t x u) 0) {z : T × E}
    (hz : DifferentiableAt ℝ (chartFamily c J) z) (w : E) :
    fderiv ℝ (chartFamily c J) z (v, 0) w = chartFamily c J' z w := by
  let R := rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.2
  have h1 : HasDerivAt (fun τ : ℝ => R.inverse (J (z.1 + τ • v) (c.symm z.2) (R w)))
      (R.inverse (J' z.1 (c.symm z.2) (R w))) 0 :=
    R.inverse.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hJ' z.1 (c.symm z.2) (R w))
  refine fderiv_apply_eq_of_hasDerivAt hz (h1.congr_of_eventuallyEq (.of_forall fun τ => ?_))
  have h2 : z + τ • (v, (0 : E)) = (z.1 + τ • v, z.2) := by
    ext <;> simp
  exact congrArg (fun y => chartFamily c J y w) h2

/-- The derivative in a chart of a smooth family of real functions. -/
theorem fderiv_ofReal_comp_chart {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {c : OpenPartialHomeomorph M E}
    (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target) {φ : T → M → ℝ}
    (hφ : ContMDiff (𝓘(ℝ, T).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ fun q : T × M => φ q.1 q.2) {z : T × E}
    (hz : z.2 ∈ c.target) (v : E) : fderiv ℝ (fun z => (φ z.1 (c.symm z.2) : ℂ)) z (0, v) =
      (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ) (φ z.1) (c.symm z.2) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm z.2 v) : ℂ) := by
  have h1 := fderiv_comp_chart (ζ := φ) hc hz (hφ _)
  have h2 : HasFDerivAt (fun z : T × E => (φ z.1 (c.symm z.2) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun z : T × E => φ z.1 (c.symm z.2)) z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (h1.1.differentiableAt (by simp)).hasFDerivAt
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, h1.2, Complex.ofRealCLM_apply]

/-- The derivative in a chart of a differentiable function. -/
theorem fderiv_comp_symm_apply {E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : OpenPartialHomeomorph M E} (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target)
    {f : M → G} {x : E} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm x)) (hx : x ∈ c.target)
    (v : E) : fderiv ℝ (fun x => f (c.symm x)) x v =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, G) f (c.symm x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x v) := by
  have h1 := mfderiv_comp x hf
    ((hc.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  exact congrArg (fun L : E →L[ℝ] G => L v) (mfderiv_eq_fderiv.symm.trans h1)

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω₀ Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  (hF : IsHamiltonianFrame π θ Ω H X Y W)
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
  (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {k : ℕ}

include hF hc hn in
/-- The derivative of a section along a horizontal lift, in a local section of the circle bundle. -/
theorem IsLocalSection.fieldDeriv_eq {m₀ : M} {σ : EuclideanSpace ℝ (Fin m) → P}
    {x₀ : EuclideanSpace ℝ (Fin m)}
    (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ f : P → ℂ, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f →
      (∀ t p, f (r t p) * Complex.exp (k * t * Complex.I) = f p) → ∀ i,
        fieldDeriv (W i) f (σ x) = frameCov (pullForm θ σ) k (f ∘ σ) x
          (chartField (chartAt _ m₀) (X i) x) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  filter_upwards [h.covDeriv_eq hc.contMDiff_proj θ k, h.proj, c.open_target.mem_nhds h.mem_target]
    with x hx hp hxt f hf hr i
  have h1 : covDeriv (𝓡 n) θ k f (σ x) (W i (σ x)) = fieldDeriv (W i) f (σ x) := by
    have h1 : covDeriv (𝓡 n) θ k f (σ x) (W i (σ x)) = fieldDeriv (W i) f (σ x) +
      ((k : ℕ) * θ (σ x) (W i (σ x)) : ℝ) * Complex.I * f (σ x) := rfl
    rw [h1, hF.form_lift, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  rw [← h1]
  refine hx f (hf.mdifferentiableAt (by simp)) (fun v => hc.covDeriv_eq_zero hdim
    (hf.mdifferentiableAt (by simp)) fun t => hr t (σ x)) _ _ ?_
  exact ((hF.proj_lift i (σ x)).trans (congrArg (X i) hp)).trans (rawDeriv_chartField hxt _).symm

include hF hnd in
/-- The second order part of Hitchin's operator, with one derivative left out. -/
theorem IsHamiltonianFrame.sum_hitchinCoeff_mul
    {J J' : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} {x : M}
    (hJ : ∀ v, J x (J x v) = -v) (hJΩ : ∀ v w, Ω x (J x v) (J x w) = Ω x v w)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ) (w : EuclideanSpace ℝ (Fin m)) :
    ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x w : ℂ) *
        ∑ j, hitchinCoeff Ω Y (fun x => J x) (fun x => J' x) i j x * L (X j x) =
      2⁻¹ * (L (J' x w) - Complex.I * L (J x (J' x w))) := by
  have h1 : ∀ v, ∑ j, (Ω x v (Y j x) : ℂ) * L (X j x) = L v := fun v => by
    conv_rhs => rw [← hF.sum_form_smul (hnd x) v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h2 : ∀ v w, Ω x v (J x w) = -Ω x (J x v) w := fun v w => by
    rw [← hJΩ v (J x w), hJ, map_neg]
  have h3 : ∀ j, ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x w : ℂ) *
      hitchinCoeff Ω Y (fun x => J x) (fun x => J' x) i j x =
        2⁻¹ * ((Ω x (J' x w) (Y j x) : ℂ) - Complex.I * Ω x (J x (J' x w)) (Y j x)) := fun j => by
    have h4 : ∀ B : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ,
        ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x w : ℂ) * (B (Y i x) : ℂ) = B w := fun B => by
      conv_rhs => rw [← hF.sum_smul_dual x w]
      simp only [map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    have h5 := h4 (((Ω x).flip (Y j x)).comp (J' x))
    have h6 := h4 (((Ω x).flip (Y j x)).comp ((J x).comp (J' x)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply] at h5 h6
    rw [← h5, ← h6, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hitchinCoeff, hitchinTensor, h2]
    push_cast
    ring
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← h1 (J' x w), ← h1 (J x (J' x w)), Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, h3]
  ring

omit [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] in
/-- A smooth family of functions on the total space, in a local section. -/
theorem IsLocalSection.eventually_contDiffAt {S : T × P → ℂ}
    (hS : ContMDiff (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ S) {m₀ : M} {σ : EuclideanSpace ℝ (Fin m) → P}
    {x₀ : EuclideanSpace ℝ (Fin m)}
    (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀) (t₀ : T) :
    ∀ᶠ z : T × EuclideanSpace ℝ (Fin m) in 𝓝 (t₀, x₀),
      ContDiffAt ℝ ∞ (fun z => S (z.1, σ z.2)) z := by
  filter_upwards [continuousAt_snd.eventually h.contMDiffAt] with z hz
  exact ((hS (z.1, σ z.2)).comp z (contDiffAt_fst.contMDiffAt.prodMk
    (hz.comp z contDiffAt_snd.contMDiffAt))).contDiffAt

section Operator

open smoothGerm

variable [T2Space M] [T2Space P]
  {J J' : T → M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)} {v : T}
  (hJ' : ∀ t x u, HasDerivAt (fun τ : ℝ => J (t + τ • v) x u) (J' t x u) 0)
  (hJJ : ∀ t x u, J t x (J t x u) = -u) (hJΩ : ∀ t x u w, Ω x (J t x u) (J t x w) = Ω x u w)
  (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
    Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
  (hA : ∀ i j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M =>
    hitchinCoeff Ω Y (fun x => J q.1 x) (fun x => J' q.1 x) i j q.2)
  {S : T → P → ℂ} (hS : ContMDiff (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ fun q : T × P => S q.1 q.2)
  (hSr : ∀ t τ p, S t (r τ p) * Complex.exp (k * τ * Complex.I) = S t p)
  {φ : T → M → ℝ} (hφ : ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ) ∞ fun q : T × M => φ q.1 q.2)
  {m₀ : M} {σ : EuclideanSpace ℝ (Fin m) → P} {x₀ : EuclideanSpace ℝ (Fin m)} {t₀ : T}
  (h : IsLocalSection (EuclideanSpace ℝ (Fin n)) π (chartAt _ m₀) σ x₀)
  {ζ : T × EuclideanSpace ℝ (Fin m) → κ → ℂ}
  (hK : IsKaehlerFamilyAt (pullForm θ σ) (chartFamily (chartAt _ m₀) J) ζ (t₀, x₀))
  (b : Module.Basis (κ ⊕ κ) ℝ (EuclideanSpace ℝ (Fin m))) {F Φ : smoothGerm (t₀, x₀)}
  (hFS : IsGermOf F fun z => S z.1 (σ z.2))
  (hΦ : IsGermOf Φ fun z => (φ z.1 ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm z.2) : ℂ))

include hF hc hn hnd hJ' hJJ hJΩ hS hSr h hK in
omit [DecidableEq κ] [T2Space M] [T2Space P] in
/-- The second order part of Hitchin's operator in a local section, with one derivative left out. -/
theorem IsLocalSection.eventually_sum_hitchinCoeff : ∀ᶠ z in 𝓝 (t₀, x₀), ∀ w,
    ∑ i, (fderiv ℝ (fun x => H i ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm x)) z.2 w : ℂ) *
      ∑ j, hitchinCoeff Ω Y (fun x => J z.1 x) (fun x => J' z.1 x) i j
        ((chartAt (EuclideanSpace ℝ (Fin m)) m₀).symm z.2) * fieldDeriv (W j) (S z.1) (σ z.2) =
    2⁻¹ * (fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z
        (fderiv ℝ (chartFamily (chartAt _ m₀) J) z (v, 0) w) -
      Complex.I * fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z
        (chartFamily (chartAt _ m₀) J z (fderiv ℝ (chartFamily (chartAt _ m₀) J) z (v, 0) w))) := by
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hct : ∀ᶠ x in 𝓝 x₀, x ∈ c.target := c.open_target.mem_nhds h.mem_target
  have hσ := h.fieldDeriv_eq hF hc hn (k := k)
  have hd : ∀ᶠ z in 𝓝 (t₀, x₀), DifferentiableAt ℝ (chartFamily c J) z :=
    ((hK.contDiffAt_complexStructure.of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun _ h => h.differentiableAt (by simp)
  filter_upwards [continuousAt_snd.eventually hσ, continuousAt_snd.eventually hct,
    h.eventually_contDiffAt hS t₀, hd] with z hz hzt hzS hzd w
  let Λ := fibreCov (pullForm θ σ) (k * Complex.I) (fun z => S z.1 (σ z.2)) z
  let R := rawDeriv (𝓡 m) (𝓡 m) c (c.symm z.2)
  have hR : ∀ u, R (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 u) = u := rawDeriv_chart_symm hcc hci hzt
  have h1 := hF.sum_hitchinCoeff_mul hnd (J := fun x => J z.1 x) (J' := fun x => J' z.1 x)
    (hJJ z.1 (c.symm z.2)) (hJΩ z.1 (c.symm z.2)) (Λ.comp R) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 w)
  have h2 : ∀ j, fieldDeriv (W j) (S z.1) (σ z.2) = Λ (R (X j (c.symm z.2))) := fun j => by
    rw [hz (S z.1) (hS.comp (contMDiff_const.prodMk contMDiff_id)) (hSr z.1) j]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ => L (chartField c (X j) z.2))
      (frameCov_eq_fibreCov (pullForm θ σ) k (hzS.differentiableAt (by simp)))
  have h3 : ∀ I : T → M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m), ∀ u,
      R (I z.1 (c.symm z.2) (rawDeriv (𝓡 m) (𝓡 m) c.symm z.2 u)) = chartFamily c I z u :=
    fun I u => by rw [← rawDeriv_chartFamily hzt, hR]
  have h4 := rawDeriv_chartFamily hzt J' w
  rw [fderiv_chartFamily hJ' hzd]
  simp only [h2, fderiv_comp_symm_apply hci
    ((hF.contMDiff_function _).mdifferentiableAt (by simp)) hzt]
  refine h1.trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [h3 J', ← h4, h3 J]

include hF hc hn hnd hJ' hJJ hJΩ hΩ₀ hΩ hA hS hSr hφ h hFS hΦ in
/-- **Hitchin's operators on germs** are those on the sections of the line bundle. -/
theorem IsLocalSection.isGermOf_hitchin : IsGermOf
    ((hK.hitchinFrame b (k * Complex.I) Φ).hitchin (deriv (v, 0)) F) fun z =>
      secondOrderOperator W
        (fun i j p => hitchinCoeff Ω Y (fun x => J z.1 x) (fun x => J' z.1 x) i j (π p))
        (fun j p => hitchinDrift Ω X Y (fun x => J z.1 x) (fun x => J' z.1 x) (φ z.1) j (π p))
        (fun _ => 0) (S z.1) (σ z.2) := by
  set c := chartAt (EuclideanSpace ℝ (Fin m)) m₀
  have hci : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
  have hcc : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c c.source := contMDiffOn_chart
  have hct : ∀ᶠ x in 𝓝 x₀, x ∈ c.target := c.open_target.mem_nhds h.mem_target
  -- the first derivatives
  let β : ι → T × P → ℂ := fun i q =>
    ∑ j, hitchinCoeff Ω Y (fun x => J q.1 x) (fun x => J' q.1 x) i j (π q.2) *
      fieldDeriv (W j) (S q.1) q.2
  have hβ : ∀ i, ContMDiff (𝓘(ℝ, T).prod (𝓡 n)) 𝓘(ℝ, ℂ) ∞ (β i) := fun i =>
    contMDiff_finsetSum fun j _ => contMDiff_complex_mul
      ((hA i j).comp (contMDiff_fst.prodMk (hc.contMDiff_proj.comp contMDiff_snd)))
      (contMDiff_fieldDeriv_family hS (hF.contMDiff_lift j))
  have hSt : ∀ t, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have hrot : ∀ t τ p, S t (r τ p) = Complex.exp (-(k * τ * Complex.I)) * S t p := fun t τ p => by
    rw [← hSr t τ p, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hβr : ∀ i t τ p, β i (t, r τ p) * Complex.exp (k * τ * Complex.I) = β i (t, p) :=
    fun i t τ p => by
      have h1 : π (r τ p) = π p := ((hc.proj_eq_iff _ _).2 ⟨τ, rfl⟩).symm
      simp only [β, h1, hF.fieldDeriv_rotation hc hn hnd (hSt t) (hrot t τ), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, mul_right_comm (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, one_mul]
  have key := hK.isGermOf_hitchin b (q := k * Complex.I) (v := v) hΦ (α := ι)
    (H := fun i x => H i (c.symm x)) (X := fun i => chartField c (X i))
    (β := fun i z => β i (z.1, σ z.2)) (F := F) ?_ ?_ ?_ ?_ hFS ?_
  · refine key.congr ?_
    have hσ := h.fieldDeriv_eq hF hc hn (k := k)
    filter_upwards [continuousAt_snd.eventually hσ, continuousAt_snd.eventually h.proj,
      continuousAt_snd.eventually hct,
      eventually_all.2 fun i => h.eventually_contDiffAt (hβ i) t₀] with z hz hπ hzt hzβ
    have h1 : ∀ i, fibreCov (pullForm θ σ) (k * Complex.I) (fun z => β i (z.1, σ z.2)) z
        (chartField c (X i) z.2) = fieldDeriv (W i) (fun p => β i (z.1, p)) (σ z.2) := fun i => by
      rw [hz (fun p => β i (z.1, p)) ((hβ i).comp (contMDiff_const.prodMk contMDiff_id))
        (fun τ p => hβr i z.1 τ p) i,
        ← frameCov_eq_fibreCov _ _ ((hzβ i).differentiableAt (by simp))]
      rfl
    have h2 : ∀ i, fderiv ℝ (fun z => (φ z.1 (c.symm z.2) : ℂ)) z (0, chartField c (X i) z.2) =
        (rawDeriv (𝓡 m) 𝓘(ℝ) (φ z.1) (π (σ z.2)) (X i (π (σ z.2))) : ℂ) := fun i => by
      rw [fderiv_ofReal_comp_chart hci hφ hzt, rawDeriv_chartField hzt, hπ]
    simp only [h1, h2]
    rw [Finset.sum_add_distrib, secondOrderOperator, zero_mul, add_zero]
    refine congrArg (_ + ·) ?_
    simp only [hitchinDrift, β, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact fun i => (((hF.contMDiff_function i).contMDiffAt).comp x₀
      (hci.contMDiffAt (c.open_target.mem_nhds h.mem_target))).contDiffAt
  · exact fun i => contDiffAt_chart_field hcc hci (hF.contMDiff_hamiltonian i) h.mem_target
  · filter_upwards [hct, h.eventually_curvatureOf hc hΩ₀ hΩ] with x hx hxΩ i w
    rw [hxΩ, rawDeriv_chartField hx, hF.form_hamiltonian,
      fderiv_comp_symm_apply hci ((hF.contMDiff_function i).mdifferentiableAt (by simp)) hx]
  · exact fun i => (h.eventually_contDiffAt (hβ i) t₀).self_of_nhds
  · filter_upwards [h.eventually_sum_hitchinCoeff hF hc hn hnd hJ' hJJ hJΩ hS hSr hK,
      continuousAt_snd.eventually h.proj] with z hz hπ w
    refine Eq.trans ?_ (hz w)
    simp only [β, hπ]
    rfl

end Operator

end FurtherTheory.Faithful

end
