/-
The Sobolev norm of one-forms over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weight
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gradient
import Canon.Lemmas.FurtherProofs.SingularCobordism.SquareSpaces
import Canon.Lemmas.FurtherProofs.SingularCobordism.TestSections
import Canon.Lemmas.FurtherProofs.SingularSigns.EllipticBound

/-!
# The Sobolev norm of one-forms over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  On
smooth one-forms with compact support over the complement of the surface and the sheet, the norm of
the covariant derivative in `exp (-ε t) L²` is that of an operator on the Sobolev space of the
orbifold, which with the norm of the form itself bounds the Sobolev norm.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_weightedGradient`: the covariant derivative of
  sections with a weight.
* `FurtherProofs.Orbifold.IsCobordism.exists_gradient`: **the Sobolev norm** over a cobordism.
* `FurtherProofs.Orbifold.IsCobordism.exists_le_of_isClosure`: **the elliptic estimates**.
-/

open scoped Quaternion RealInnerProductSpace Matrix NNReal ENNReal
open SingularInstanton MeasureTheory
open SingularInstanton.SobolevData (IsClosure gradient)
open FurtherProofs.InstantonKnot (ImaginaryForm component readPath)
open Quaternion (linearIsometryEquivTuple)

noncomputable section

/-- The norm of a tensor of order two in an orthonormal frame. -/
theorem SingularInstanton.tensorInner_transpose_mul_self (R : Matrix (Fin 4) (Fin 4) ℝ)
    (X : Fin 4 → Fin 4 → ℍ[ℝ]) : tensorInner (Rᵀ * R) X X =
      ∑ i, ∑ j, ‖∑ μ, ∑ ν, (R i μ * R j ν) • X μ ν‖ ^ 2 := by
  have h1 (i j : Fin 4) : ‖∑ μ, ∑ ν, (R i μ * R j ν) • X μ ν‖ ^ 2 =
      ∑ μ, ∑ μ', ∑ ν, ∑ ν', R i μ * R i μ' * (R j ν * R j ν') * ⟪X μ ν, X μ' ν'⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun μ' _ =>
      Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ => ?_)
    ring
  have h2 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ i, ∑ μ, ∑ μ', ∑ ν, ∑ ν',
      f i μ μ' ν ν' = ∑ μ, ∑ μ', ∑ ν, ∑ ν', ∑ i, f i μ μ' ν ν' :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)))
  refine Eq.trans ?_ (((h2 fun j μ μ' ν ν' => ∑ i, R i μ * R i μ' * (R j ν * R j ν') *
    ⟪X μ ν, X μ' ν'⟫).symm.trans (Finset.sum_congr rfl fun j _ => (h2 _).symm.trans
      (Finset.sum_congr rfl fun i _ => (h1 i j).symm))).trans Finset.sum_comm)
  simp only [tensorInner, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]

namespace FurtherProofs.Orbifold

open OrbifoldSpace

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X]

/-- **The covariant derivative of sections with a weight.** -/
theorem MetricBundle.exists_weightedGradient [T2Space X] {n : ℕ} {T : MetricFrame I X n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (F : MetricBundle T V) {τ : X → ℝ} (hτ : T.IsExponent τ) (ε : ℝ) :
    ∃ P : F.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume,
      (∃ C : ℝ, ∀ J, ‖J‖ ≤ C * (‖F.jetValue J‖ + ‖P J‖)) ∧
        ∀ {u : X → V} {J : F.jets}, F.IsSmooth u → HasCompactSupport u →
          F.jetValue J =ᵐ[T.volume] (fun x => Real.exp (ε * τ x) • u x) →
            P J =ᵐ[T.volume] fun x => Real.exp (ε * τ x) • F.gradient u x := by
  let γ (i : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm :
      (Fin n → V) →L[ℝ] PiLp 2 fun _ : Fin n => V) ∘L ContinuousLinearMap.single ℝ (fun _ => V) i
  let B : Lp V 2 T.volume →L[ℝ] Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume :=
    T.weightTerm γ (hτ.const_mul ε)
  refine ⟨F.jetGradient - B ∘L F.jetValue, ⟨1 + ‖B‖, fun J => ?_⟩, fun {u J} hu hc hJ => ?_⟩
  · have h1 : ‖J‖ ^ 2 = ‖F.jetValue J‖ ^ 2 + ‖F.jetGradient J‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 J.1
    have h2 : ‖J‖ ≤ ‖F.jetValue J‖ + ‖F.jetGradient J‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [mul_nonneg (norm_nonneg (F.jetValue J)) (norm_nonneg (F.jetGradient J))]
    have h3 := norm_le_insert' (F.jetGradient J) (B (F.jetValue J))
    have h4 := B.le_opNorm (F.jetValue J)
    have h5 := mul_nonneg (norm_nonneg B) (norm_nonneg (F.jetGradient J - B (F.jetValue J)))
    change ‖J‖ ≤ (1 + ‖B‖) * (‖F.jetValue J‖ + ‖F.jetGradient J - B (F.jetValue J)‖)
    linarith
  · have h0 : IsSmoothFunction I fun x => Real.exp (ε * τ x) :=
      Real.contDiff_exp.comp_contMDiff (hτ.const_mul ε).contMDiff
    obtain ⟨K, hK⟩ := (hu.smul h0).exists_isJet (hc.smul_left (f := fun x => Real.exp (ε * τ x)))
    obtain rfl : K = J := F.injective_jetValue (Lp.ext (hK.fst_ae_eq.trans hJ.symm))
    filter_upwards [hK.snd_ae_eq, hJ, Lp.coeFn_sub (F.jetGradient K) (B (F.jetValue K)),
      T.coeFn_weightTerm γ (hτ.const_mul ε) (F.jetValue K)] with x e1 e2 e3 e4
    have e1 : F.jetGradient K x = F.gradient (fun x => Real.exp (ε * τ x) • u x) x := e1
    refine e3.trans ?_
    rw [Pi.sub_apply, e1, e4, e2, gradient_smul (h0.isDiffFunctionAt x) (hu.isDiffAt x),
      add_sub_assoc, add_eq_left, sub_eq_zero]
    refine PiLp.ext fun i => ?_
    have h1 : T.frameDeriv i (fun x => Real.exp (ε * τ x)) x =
        Real.exp (ε * τ x) * T.frameDeriv i (fun x => ε * τ x) x := by
      rw [T.frameDeriv_fun_comp (hτ.const_mul ε).contMDiff Real.differentiableAt_exp,
        Real.deriv_exp]
    rw [T.tensorDeriv_apply, h1, mul_comm, mul_smul]
    simp [γ, Pi.single_apply]

namespace IsCobordism

variable {T : MetricFrame I X 4} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {F : QuaternionBundle T} {r : X → ℝ × ℍ[ℝ]}

omit [MeasurableSpace X] [BorelSpace X] in
/-- The norm of the covariant derivative at a point. -/
private theorem norm_gradient_sq (h : IsCobordism V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces V G).testSections) {u : X → ImaginaryForm 4}
    (hu : F.imaginaryForms.IsSmooth u) (e : ∀ x, InstantonKnot.toForm (u x) = readPath R r φ x)
    {x : X} (hx : (r x).2 ∈ V (r x).1) : ‖F.imaginaryForms.gradient u x‖ ^ 2 =
      tensorInner (G (r x).1 (r x).2)⁻¹ (fun μ ν => gradient G A₀ φ μ ν (r x).1 (r x).2)
        fun μ ν => gradient G A₀ φ μ ν (r x).1 (r x).2 := by
  have h1 (i : Fin 4) : InstantonKnot.toForm (F.imaginaryForms.deriv i u x) =
      F.forms.deriv i (readPath R r φ) x := by
    rw [← funext e]
    exact (QuaternionBundle.isParallel_toForm.deriv (hu.isDiffAt x) i).symm
  have h2 (i j : Fin 4) := h.isReading.deriv_readPath (h.isSmoothOver_component hφ) (y := lift x)
    (by rwa [Function.comp_apply, proj_lift]) i j
  simp only [Function.comp_apply, proj_lift] at h2
  rw [← h.isReading.transpose_mul_self hx, tensorInner_transpose_mul_self, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MetricBundle.gradient_apply, ← InstantonKnot.toForm.norm_map, h1, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ => congrArg (‖·‖ ^ 2) (h2 i j)

/-- **The Sobolev norm** over a cobordism: on smooth sections with compact support the covariant
derivative is an operator over the orbifold. -/
theorem exists_gradient (h : IsCobordism V G A₀ R F r) (hr : T.IsExponent fun x => (r x).1)
    (ε : ℝ) :
    ∃ P : F.imaginaryForms.jets →L[ℝ] Lp (PiLp 2 fun _ : Fin 4 => ImaginaryForm 4) 2 T.volume,
      (∃ C : ℝ, ∀ J, ‖J‖ ≤ C * (‖F.imaginaryForms.jetValue J‖ + ‖P J‖)) ∧
        ∀ {φ : PairPath} {J : F.imaginaryForms.jets}, φ ∈ (cobordismSpaces V G).testSections →
          (∀ᵐ x ∂T.volume, InstantonKnot.toForm (F.imaginaryForms.jetValue J x) =
            Real.exp (ε * (r x).1) • readPath R r φ x) →
              (cobordismSpaces V G).gradientEnergy G A₀ ε φ = ENNReal.ofReal (‖P J‖ ^ 2) := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  obtain ⟨P, hP, h1⟩ := F.imaginaryForms.exists_weightedGradient hr ε
  refine ⟨P, hP, fun {φ J} hφ hJ => ?_⟩
  obtain ⟨u, hu, hc, e⟩ := h.exists_isSmooth_readPath hφ
  have h2 := h1 hu hc (J := J) <| by
    filter_upwards [hJ] with x hx
    exact InstantonKnot.toForm.injective (hx.trans (by rw [map_smul, e]))
  have h3 := eLpNorm_nnreal_pow_eq_lintegral (μ := T.volume) (f := P J) (p := 2) two_ne_zero
  simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h3
  let g (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ := Real.exp (2 * ε * p.1) *
    tensorInner (G p.1 (toQuaternion p.2))⁻¹
      (fun μ ν => gradient G A₀ φ μ ν p.1 (toQuaternion p.2))
        fun μ ν => gradient G A₀ φ μ ν p.1 (toQuaternion p.2)
  have h4 : (fun x => ENNReal.ofReal (g ((r x).1, linearIsometryEquivTuple (r x).2)))
      =ᵐ[T.volume] fun x => ‖P J x‖ₑ ^ 2 := by
    filter_upwards [h2, h.ae_mem] with x e1 e2
    have e3 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
      linearIsometryEquivTuple.symm_apply_apply _
    simp only [g, e3]
    rw [e1, ← h.norm_gradient_sq hφ hu e e2, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 3
    push_cast
    ring
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, h3, ← lintegral_congr_ae h4,
    ← h.isVolume.setLIntegral_eq (g := fun p => ENNReal.ofReal (g p))]
  · rw [← lintegral_indicator h.isSmoothPart.measurableSet]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ (cobordismSpaces V G).part
    · rw [Set.indicator_of_mem hp, ← ENNReal.ofReal_mul (h.isSmoothPart.density_pos hp).le]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hp]
      simp [SobolevData.gradient_eq_zero_of_notMem hφ hp, tensorInner]
  · exact ((Lp.aestronglyMeasurable (P J)).enorm.pow_const 2).congr h4.symm

/-- The components of the class of a smooth section with compact support. -/
theorem readPath_ofClass_toClass (h : IsCobordism V G A₀ R F r) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces V G).testSections) :
    ∀ᵐ x ∂T.volume, readPath R r (ofClass (toClass φ)) x = readPath R r φ x := by
  filter_upwards [h.isVolume.quasiMeasurePreserving.ae
    (coeFn_toClass (SobolevData.aestronglyMeasurable_of_test hφ))] with x hx
  have h1 : toQuaternion (linearIsometryEquivTuple (r x).2) = (r x).2 :=
    linearIsometryEquivTuple.symm_apply_apply _
  simp only [valueAt, h1] at hx
  have h2 (ν : Fin 4) : component (ofClass (toClass φ)) ν (r x).1 (r x).2 =
      component φ ν (r x).1 (r x).2 :=
    Fin.cases (congrArg Prod.fst hx) (fun a => congrFun (congrArg Prod.snd hx) a) ν
  simp only [readPath, h2]

/-- **The elliptic estimates** over a cobordism. -/
theorem exists_le_of_isClosure (h : IsCobordism V G A₀ R F r) (hr : T.IsExponent fun x => (r x).1)
    {ε : ℝ} {A : (cobordismSpaces V G).SquareSpace (formNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume)}
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : (cobordismSpaces V G).SquareSpace (selfDualNorm G) ε Z} {D : PairPath → PairPath}
    {L : F.imaginaryForms.jets →L[ℝ] Z} (hD : IsClosure A B F.imaginaryForms.jetValue D L) :
    ∃ C : ℝ≥0, ∀ φ ∈ (cobordismSpaces V G).testSections,
      (cobordismSpaces V G).normSq (selfDualNorm G) ε (toClass (D φ)) ≤
        C * ((cobordismSpaces V G).normSq (formNorm G) ε (toClass φ) +
          (cobordismSpaces V G).gradientEnergy G A₀ ε φ) ∧
      (cobordismSpaces V G).gradientEnergy G A₀ ε φ ≤
        C * ((cobordismSpaces V G).normSq (formNorm G) ε (toClass φ) +
          (cobordismSpaces V G).normSq (selfDualNorm G) ε (toClass (D φ))) := by
  obtain ⟨P, hP, h1⟩ := h.exists_gradient hr ε
  refine hD.exists_le hP fun φ hφ J hJ => h1 hφ ?_
  filter_upwards [(hA _ hJ.mem _).1 hJ, h.readPath_ofClass_toClass hφ] with x e1 e2
  rw [e1, e2]

end IsCobordism

end FurtherProofs.Orbifold
