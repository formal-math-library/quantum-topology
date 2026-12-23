/-
Vector fields on the three-sphere as one-forms over it.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImmersedField
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.RootQuotient
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Tangent
import Canon.Lemmas.FurtherProofs.SingularForms.ComplexStructure
import Canon.Lemmas.FurtherProofs.SingularForms.PathReading
import Canon.Lemmas.FurtherProofs.SingularForms.Sections

/-!
# Vector fields on the three-sphere as one-forms

The metric turns a vector field on the complement of a link into a one-form, which has components in
the orthonormal frame of a manifold over the sphere.  On the double cover along the link the lift of
a smooth field which is tangent to the link need not be smooth, but it is bounded, and so are its
derivatives.

## Main results

* `FurtherProofs.Orbifold.readField_unitField`: a field divided by its length.
* `FurtherProofs.Orbifold.isSmoothAt_readField`: smooth fields.
* `FurtherProofs.Orbifold.exists_norm_readField_le`: fields which are tangent to the link.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set SingularInstanton Filter Metric
open FurtherProofs.InstantonKnot (IsReading)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : InstantonKnot.QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

/-- The components in the left-invariant frame. -/
theorem sum_mul_readField (h : IsReading V G A₀ R F p) (hy : p y ∈ V) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (a : Fin 3) : ∑ i, R (p y) i a * readField G R p v y i = v a (p y) := by
  have h1 : (R (p y))ᵀ * R (p y) * G (p y) = 1 := by
    have h2 := h.mul_mul_transpose hy
    rw [Matrix.mul_assoc, mul_eq_one_comm, Matrix.mul_assoc, mul_eq_one_comm] at h2
    exact h2
  have h2 : (R (p y))ᵀ *ᵥ (R (p y) *ᵥ (G (p y) *ᵥ fun d => v d (p y))) = fun d => v d (p y) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  exact congrFun h2 a

/-- The length of a field. -/
theorem norm_sq_readField (h : IsReading V G A₀ R F p) (hy : p y ∈ V) (v : Fin 3 → ℍ[ℝ] → ℝ) :
    ‖readField G R p v y‖ ^ 2 = ∑ b, ∑ c, G (p y) b c * v b (p y) * v c (p y) := by
  have h1 : ‖readField G R p v y‖ ^ 2 =
      ∑ i, readField G R p v y i * ∑ a, R (p y) i a * ∑ d, G (p y) a d * v d (p y) := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ => (Real.norm_eq_abs _ ▸ sq_abs _).trans (sq _)
  rw [h1]
  simp only [Finset.mul_sum (s := Finset.univ) (a := readField G R p v y _)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∑ i, readField G R p v y i * (R (p y) i a * ∑ d, G (p y) a d * v d (p y)) =
      v a (p y) * ∑ d, G (p y) a d * v d (p y) := by
    rw [← sum_mul_readField h hy v a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- A field divided by its length. -/
theorem readField_unitField (h : IsReading V G A₀ R F p) (hy : p y ∈ V) (v : Fin 3 → ℍ[ℝ] → ℝ) :
    readField G R p (unitField G v) y = ‖readField G R p v y‖⁻¹ • readField G R p v y := by
  have h1 (d : Fin 3) : unitField G v d (p y) = ‖readField G R p v y‖⁻¹ * v d (p y) := by
    rw [unitField, ← norm_sq_readField h hy v, Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]
  generalize ‖readField G R p v y‖⁻¹ = s at h1 ⊢
  refine PiLp.ext fun i => ?_
  simp only [readField, h1, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => by ring

/-- The vector of a field. -/
theorem sum_readField_smul_frameDeriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℍ[ℝ] → W} (h : IsReading V G A₀ R F p) (hf : SmoothOn f V) (hy : p y ∈ V)
    (v : Fin 3 → ℍ[ℝ] → ℝ) : ∑ i, readField G R p v y i • Manifold.frameDeriv T.frame i (f ∘ p) y =
      ∑ a, v a (p y) • frameDeriv a f (p y) := by
  simp only [h.frameDeriv_comp hf hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_smul, ← sum_mul_readField h hy v a]
  exact congrArg (· • _) (Finset.sum_congr rfl fun i _ => mul_comm _ _)

/-- **Smooth fields** are smooth forms. -/
theorem isSmoothAt_readField [CompleteSpace E] {v : Fin 3 → ℍ[ℝ] → ℝ}
    (h : IsReading V G A₀ R F p) (hv : ∀ a, SmoothOn (v a) V) (hy : p y ∈ V) :
    (InstantonKnot.MetricBundle.trivial T ℝ).forms.IsSmoothAt (readField G R p v) y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 (i : Fin 3) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun z => ∑ a, R (p z) i a * ∑ d, G (p z) a d * v d (p z)) y :=
    contMDiffAt_finsetSum fun a _ => (h.contMDiffAt_comp (h.smoothOn i a) hy).mul
      (contMDiffAt_finsetSum fun d _ => (h.contMDiffAt_comp (h.smoothOn_gram a d) hy).mul
        (h.contMDiffAt_comp (hv d) hy))
  have h3 := (PiLp.contDiff_toLp (p := 2) (n := ∞)).contMDiff.contMDiffAt.comp y
    (contMDiffAt_pi_space.2 h2)
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2 (h3.congr_of_eventuallyEq ?_)
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
  refine PiLp.ext fun i => (InstantonKnot.MetricBundle.forms_turn_apply _ k z _ i).trans ?_
  simp [(h1 z hz).2.1, Matrix.one_apply, readField]

/-- The vector field with the components `v`, extended along rays. -/
private def rayField (v : Fin 3 → ℍ[ℝ] → ℝ) (x : ℍ[ℝ]) : ℍ[ℝ] :=
  ∑ a, v a (‖x‖⁻¹ • x) • (x * imUnit a)

private theorem contDiffAt_rayField {v : Fin 3 → ℍ[ℝ] → ℝ} (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : ContDiffAt ℝ ∞ (rayField v) x :=
  ContDiffAt.sum fun a _ => (SmoothOn.contDiffAt_radial isOpen_univ (univ_inter _).symm (hv a)
    (mem_sphere_zero_iff_norm.2 hx)).smul (contDiffAt_fun_id.mul contDiffAt_const)

/-- The vectors of a smooth field on the sphere, as a function on a manifold over it. -/
theorem contMDiff_sum_smul_mul_imUnit {v : Fin 3 → ℍ[ℝ] → ℝ}
    (hv : ∀ a, SmoothOn (v a) (sphere 0 1)) (hp : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ p)
    (h1 : ∀ y, ‖p y‖ = 1) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ∑ a, v a (p y) • (p y * imUnit a) := fun y =>
  ((contDiffAt_rayField hv (h1 y)).comp_contMDiffAt (hp y)).congr_of_eventuallyEq
    (.of_forall fun z => by simp [rayField, h1])

/-- **Fields which are tangent to the branch set** are bounded on the double cover, with their
derivatives. -/
theorem exists_norm_readField_le [CompleteSpace E] {ζ : SimpleFunction} {v : Fin 3 → ℍ[ℝ] → ℝ}
    (h : IsReading V G A₀ R F p) (hV : ∀ x ∈ V, ‖x‖ = 1 ∧ ζ.toFun x ≠ 0)
    (hv : ∀ a, SmoothOn (v a) (sphere 0 1))
    (h0 : ∀ x, ‖x‖ = 1 → ζ.toFun x = 0 → ∑ a, v a x • frameDeriv a ζ.toFun x = 0)
    {e : N → DoubleCover ζ} (he : ContMDiffAt I (𝓡 3) ∞ e y)
    (hey : Function.Injective (mfderiv I (𝓡 3) e y)) (hep : ∀ᶠ z in 𝓝 y, (e z).point = p z) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 y, p z ∈ V → ‖readField G R p v z‖ ≤ C ∧
      ∀ i, ‖(InstantonKnot.MetricBundle.trivial T ℝ).forms.deriv i (readField G R p v) z‖ ≤ C := by
  let g (x : ℍ[ℝ]) : ℂ := fderiv ℝ ζ.extension x (rayField v x)
  have hg1 {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : g x = ∑ a, v a x • frameDeriv a ζ.toFun x := by
    simp only [g, rayField, map_sum, map_smul, ζ.fderiv_extension hx, hx, inv_one, one_smul]
  have hg : ContDiffAt ℝ ∞ g (e y).point :=
    ((ζ.contDiff_extension.fderiv_right (m := ∞) (by simp)).contDiffAt).clm_apply
      (contDiffAt_rayField hv (e y).norm_point)
  obtain ⟨q, C, hq⟩ := DoubleCover.exists_quotient (e y) hg fun x hx hx0 =>
    (hg1 hx).trans (h0 x hx hx0)
  let P (z : N) : ℍ[ℝ] × ℂ := (e z).pair
  have hP : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ P y := DoubleCover.contMDiff_pair.contMDiffAt.comp y he
  have hPy : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ] × ℂ) P y) := by
    have h1 : mfderiv I 𝓘(ℝ, ℍ[ℝ] × ℂ) P y =
        (DoubleCover.ambient (e y)).comp (mfderiv I (𝓡 3) e y) :=
      mfderiv_comp y (DoubleCover.contMDiff_pair.mdifferentiableAt (by simp))
        (he.mdifferentiableAt (by simp))
    rw [h1]
    exact (DoubleCover.injective_ambient (e y)).comp hey
  have hid : SmoothOn (fun x : ℍ[ℝ] => x) V := fun x hx =>
    (contDiffAt_inv_norm_smul fun h => by simpa [h] using (hV _ hx).1).contDiffWithinAt
  have hζ : SmoothOn ζ.toFun V := ζ.smoothOn.mono fun x hx => mem_sphere_zero_iff_norm.2 (hV _ hx).1
  have hPd : ∀ᶠ z in 𝓝 y, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] × ℂ) P z := by
    have : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hP.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞))).mono fun y hy => hy.mdifferentiableAt one_ne_zero
  let β (w : ℍ[ℝ] × ℂ) : ℍ[ℝ] × ℂ := (rayField v w.1, q w)
  have h1 : ∀ᶠ z in 𝓝 y, p z ∈ V → (e z).root ≠ 0 ∧
      ∑ i, readField G R p v z i • Manifold.frameDeriv T.frame i P z = β (P z) := by
    filter_upwards [hPd, hep.eventually_nhds, hP.continuousAt.eventually hq] with z hz hzp hzq hzV
    set X := ∑ i, readField G R p v z i • Manifold.frameDeriv T.frame i P z
    have h2 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : ℍ[ℝ] → W} (hf : SmoothOn f V)
        {φ : ℍ[ℝ] × ℂ → W} (hφ : DifferentiableAt ℝ φ (P z))
        (hφf : ∀ᶠ u in 𝓝 z, φ (P u) = f (p u)) :
        fderiv ℝ φ (P z) X = ∑ a, v a (p z) • frameDeriv a f (p z) := by
      rw [← sum_readField_smul_frameDeriv h hf hzV v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← InstantonKnot.frameDeriv_postcomp hφ hz]
      exact congrArg (fun L : TangentSpace I z →L[ℝ] W => _ • L (T.frame i z))
        (EventuallyEq.mfderiv_eq hφf)
    have hzp' : (e z).point = p z := hzp.self_of_nhds
    have h3 : (e z).root ≠ 0 := fun h => (hV _ hzV).2 (by
      rw [← hzp', ← (e z).root_sq, h, zero_pow two_ne_zero])
    have h4 := h2 hid differentiableAt_fst (hzp.mono fun u hu => hu)
    have h5 := h2 (φ := fun w => w.2 ^ 2) hζ (by fun_prop) (hzp.mono fun u hu => by
      rw [← hu, ← (e u).root_sq]
      rfl)
    have hz1 : ‖p z‖ = 1 := h.norm_eq_one z
    refine ⟨h3, Prod.ext ?_ ?_⟩
    · rw [fderiv_fst] at h4
      refine h4.trans ?_
      show _ = rayField v (e z).point
      simp only [hzp', rayField, frameDeriv_id, hz1, inv_one, one_smul]
    · have h6 : HasFDerivAt (fun w : ℍ[ℝ] × ℂ => w.2 ^ 2) ((2 * (P z).2) • .snd ℝ ℍ[ℝ] ℂ) (P z) :=
        (((hasDerivAt_pow 2 (P z).2).hasFDerivAt.restrictScalars ℝ).comp (P z)
          (hasFDerivAt_snd (p := P z))).congr_fderiv (by ext v <;> simp [mul_comm])
      rw [h6.fderiv, ← hg1 hz1] at h5
      show X.2 = q (P z)
      refine (eq_div_of_mul_eq (mul_ne_zero two_ne_zero h3) ?_).trans ((hzq h3).2.2.2 (e z).2).symm
      exact (mul_comm _ _).trans (h5.trans (congrArg g hzp'.symm))
  have hr := contDiffAt_rayField hv (e y).norm_point
  obtain ⟨B, hB⟩ := exists_norm_fderiv_le (hr.of_le (by simp))
  refine InstantonKnot.exists_norm_le_of_immersion hP hPy (β := β) (C := max B C)
    (D := {z | p z ∈ V}) ?_
  filter_upwards [h1.eventually_nhds, hP.continuousAt.eventually hq,
    hP.continuousAt.fst.eventually hB] with z hz hzq ⟨hz2, hz1, hz3⟩ hzV
  obtain ⟨h2, h3, h4, -⟩ := hzq (hz.self_of_nhds hzV).1
  refine ⟨(isSmoothAt_readField h (fun a => (hv a).mono fun x hx =>
    mem_sphere_zero_iff_norm.2 (hV _ hx).1) hzV).isDiffAt, ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, hk, h5⟩ := h.exists_gauge hzV
    filter_upwards [hz, (T.isOpen_source k).mem_nhds hk] with u hu huk using (hu (h5 u huk).1).2
  · exact max_le_max hz2 h2
  · exact (hz1.comp (P z) differentiableAt_fst).prodMk h3
  · have h5 : HasFDerivAt β ((fderiv ℝ (rayField v) (P z).1 ∘L .fst ℝ ℍ[ℝ] ℂ).prod
        (fderiv ℝ q (P z))) (P z) :=
      (hz1.hasFDerivAt.comp (P z) hasFDerivAt_fst).prodMk h3.hasFDerivAt
    rw [h5.fderiv, ContinuousLinearMap.opNorm_prod]
    refine max_le_max ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) h4
    exact (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans hz3

end FurtherProofs.Orbifold
