/-
Slice terms and the extended Hessian at gauge transforms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GapTransform

/-!
# Derivatives at gauge transforms

Gauge transformations act on one-forms by conjugation.  The covariant exterior derivative, the
covariant divergence, the extended Hessian and the derivative of a slice term at the transform of a
connection are conjugate to those at the connection.  So the gradient of a slice term varies by
brackets in the directions of the gauge orbits.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.conjPair`: the conjugate of a pair.
* `FurtherProofs.Orbifold.QuaternionBundle.conjPairs`: conjugation is an isometry of the pairs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.hessian_gaugeTransform`: the extended Hessian.
* `FurtherProofs.Orbifold.SliceTerm.deriv_gaugeTransform`: the derivative of a slice term.
* `FurtherProofs.Orbifold.SliceTerm.deriv_covForm`: its values on gauge directions.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (mapForm mapForm_apply)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm conjForm_smul)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [I.Boundaryless]

namespace QuaternionBundle

section Conjugate

variable {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}
  {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : N → ℍ[ℝ]}

omit [I.Boundaryless] in
/-- The transform of a line of connections. -/
theorem gaugeTransform_add (u : N → ℍ[ℝ]) (A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    F.gaugeTransform u (A + a) = F.gaugeTransform u A + conjForm u a := by
  funext x
  ext i : 1
  show (u x)⁻¹ * (A x i + a x i) * u x + _ = (u x)⁻¹ * A x i * u x + _ + (u x)⁻¹ * a x i * u x
  rw [mul_add, add_mul]
  abel

theorem IsConnection.conjForm [T2Space N] (ha : F.IsConnection a) (hu : u ∈ F.gaugeGroup) :
    F.IsConnection (conjForm u a) := by
  have h := (ha.gaugeTransform hu).sub ((isConnection_zero (F := F)).gaugeTransform hu)
  rwa [← zero_add a, gaugeTransform_add, add_sub_cancel_left] at h

omit [I.Boundaryless] in
/-- The covariant derivatives of a conjugate. -/
theorem deriv_conjForm {x : N} (ha : F.forms.IsDiffAt a x) (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0)
    (i j : Fin n) : F.forms.deriv i (conjForm u a) x j =
      (u x)⁻¹ * F.forms.deriv i a x j * u x + ⁅conjForm u a x j, (u x)⁻¹ * F.deriv i u x⁆ := by
  have h1 := (isSmoothAt_inv hu h0).isDiffAt
  have h2 := F.isParallelPairing_mul.flip.forms.isDiffAt hu.isDiffAt ha
  have h3 := F.isParallelPairing_mul.forms.deriv h1 h2 i
  rw [F.isParallelPairing_mul.flip.forms.deriv hu.isDiffAt ha, deriv_inv hu h0] at h3
  have h4 : conjForm u a = fun y => (mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]) (u y)⁻¹
      ((mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip) (u y) (a y)) := by
    funext y
    ext i : 1
    simp [conjForm, mul_assoc]
  rw [h4, h3]
  simp only [LinearMap.comp_apply, PiLp.add_apply, mapForm_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, Ring.lie_def, neg_mul, mul_add, mul_assoc, mul_inv_cancel_left₀ h0]
  abel

omit [I.Boundaryless] in
/-- **The covariant exterior derivative** at a gauge transform. -/
theorem covExtDeriv_gaugeTransform {x : N} (ha : F.forms.IsDiffAt a x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) (i j : Fin n) : F.covExtDeriv (F.gaugeTransform u A) (conjForm u a) i j x =
      (u x)⁻¹ * F.covExtDeriv A a i j x * u x := by
  rw [covExtDeriv, covExtDeriv, MetricBundle.extDeriv, MetricBundle.extDeriv,
    deriv_conjForm ha hu h0, deriv_conjForm ha hu h0, gaugeTransform_apply, gaugeTransform_apply]
  simp only [conjForm, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    mul_inv_cancel_left₀ h0]
  abel

omit [I.Boundaryless] in
/-- **The covariant divergence** at a gauge transform. -/
theorem divergence_conjForm_add {x : N} (ha : F.forms.IsDiffAt a x) (hu : F.IsSmoothAt u x)
    (h0 : u x ≠ 0) : F.divergence (conjForm u a) x +
      ∑ i, ⁅F.gaugeTransform u A x i, conjForm u a x i⁆ =
        (u x)⁻¹ * (F.divergence a x + ∑ i, ⁅A x i, a x i⁆) * u x := by
  rw [MetricBundle.divergence, MetricBundle.divergence, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_conjForm ha hu h0, gaugeTransform_apply]
  simp only [conjForm, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc,
    mul_inv_cancel_left₀ h0]
  abel

end Conjugate

end QuaternionBundle

section Pairs

variable [MeasurableSpace E] [BorelSpace E] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]}

namespace QuaternionBundle

/-- The conjugate of a pair by a gauge transformation. -/
def conjPair (hu : u ∈ F.gaugeGroup) (p : SmoothSection F.imaginaryPairs) :
    SmoothSection F.imaginaryPairs :=
  .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2 ((u x)⁻¹ * (p x).1.fst * u x,
    conjForm u (fun y => (p y).1.snd) x), by
      have h (q : ℍ[ℝ]) (hq : q.re = 0) : ((u x)⁻¹ * q * u x).re = 0 := by
        have h1 (p q : ℍ[ℝ]) : (p * q).re = (q * p).re := by
          simp only [Quaternion.re_mul]
          ring
        rw [h1, mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x), hq]
      exact ⟨h _ (p x).2.1, fun i => h _ ((p x).2.2 i)⟩⟩) <| by
    have h := isSmooth_imaginaryPairs.1 p.isSmooth
    have h1 : F.IsConnection fun y => (p y).1.snd := ⟨h.2, fun x i => (p x).2.2 i⟩
    exact isSmooth_imaginaryPairs.2
      ⟨isSmooth_mul (isSmooth_mul (inv_mem_gaugeGroup hu).1 h.1) hu.1, (h1.conjForm hu).1⟩

/-- **The extended Hessian at a gauge transform.** -/
theorem hessian_gaugeTransform (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup)
    (p : SmoothSection F.imaginaryPairs) :
    F.hessian (hA.gaugeTransform hu).1 (conjPair hu p) = conjPair hu (F.hessian hA.1 p) := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have h := isSmooth_imaginaryPairs.1 p.isSmooth
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine (hessian_fst _ _ x).trans (Eq.trans ?_
      (congrArg (fun q => (u x)⁻¹ * q * u x) (hessian_fst hA.1 p x)).symm)
    exact divergence_conjForm_add (h.2.isDiffAt x) (hu.1.isSmoothAt x) (h0 x)
  · refine PiLp.ext fun i => (hessian_snd _ _ x i).trans (Eq.trans ?_
      (congrArg (fun q => (u x)⁻¹ * q * u x) (hessian_snd hA.1 p x i)).symm)
    refine (congrArg₂ (· - ·)
      (covExtDeriv_gaugeTransform (h.2.isDiffAt x) (hu.1.isSmoothAt x) (h0 x) _ _)
      (covForm_gaugeTransform (hu.1.isSmoothAt x) (h0 x) (h.1.isDiffAt x) i)).trans ?_
    rw [mul_sub, sub_mul]

variable [MeasurableSpace N] [BorelSpace N]

/-- Conjugation preserves the norm. -/
theorem norm_conjPair (hu : u ∈ F.gaugeGroup) (p : SmoothSection F.imaginaryPairs) :
    ‖conjPair hu p‖ = ‖p‖ := by
  have h (x : N) : ‖conjPair hu p x‖ = ‖p x‖ := by
    have hq (q : ℍ[ℝ]) : ‖(u x)⁻¹ * q * u x‖ = ‖q‖ := by
      rw [norm_mul, norm_mul, norm_inv, hu.2 x, inv_one, one_mul, mul_one]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Submodule.coe_norm, Submodule.coe_norm, WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact congrArg₂ (· + ·) (by rw [← hq (p x).1.fst]; rfl)
      (Finset.sum_congr rfl fun i _ => by rw [← hq ((p x).1.snd i)]; rfl)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
    SmoothSection.inner_def]
  simp only [real_inner_self_eq_norm_sq, h]

/-- **Conjugation by a gauge transformation** is an isometry of the pairs. -/
def conjPairs (hu : u ∈ F.gaugeGroup) :
    SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs where
  toFun := conjPair hu
  invFun := conjPair (inv_mem_gaugeGroup hu)
  map_add' p q := by
    have h (x : N) (a b : ℍ[ℝ]) :
        (u x)⁻¹ * (a + b) * u x = (u x)⁻¹ * a * u x + (u x)⁻¹ * b * u x := by rw [mul_add, add_mul]
    exact DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (h x _ _) (PiLp.ext fun i => h x _ _)
  map_smul' c p := by
    have h (x : N) (a : ℍ[ℝ]) : (u x)⁻¹ * c • a * u x = c • ((u x)⁻¹ * a * u x) := by
      rw [mul_smul_comm, smul_mul_assoc]
    exact DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (h x _) (PiLp.ext fun i => h x _)
  left_inv p := by
    have h (x : N) (a : ℍ[ℝ]) : (u⁻¹ x)⁻¹ * ((u x)⁻¹ * a * u x) * u⁻¹ x = a := by
      simp [mul_assoc, ne_zero_of_mem_gaugeGroup hu x]
    exact DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (h x _) (PiLp.ext fun i => h x _)
  right_inv p := by
    have h (x : N) (a : ℍ[ℝ]) : (u x)⁻¹ * ((u⁻¹ x)⁻¹ * a * u⁻¹ x) * u x = a := by
      simp [mul_assoc, ne_zero_of_mem_gaugeGroup hu x]
    exact DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (h x _) (PiLp.ext fun i => h x _)
  norm_map' := norm_conjPair hu

end QuaternionBundle

end Pairs

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)
  {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u f : N → ℍ[ℝ]}

namespace SliceTerm

open FurtherProofs.Orbifold.QuaternionBundle

omit [T2Space N] [I.Boundaryless] in
/-- The derivative of the gradient along a line. -/
theorem hasDerivAt_line (hA : F.IsConnection A) (ha : F.IsConnection a) (x : N) :
    HasDerivAt (fun s : ℝ => S.toFun (A + s • a) x) (S.deriv A a x) 0 := by
  have h := S.hasDerivAt 0 x (hA.line ha)
  have h1 : (fun y => _root_.deriv (fun s : ℝ => (A + s • a) y) 0) = a := funext fun y => by
    have h2 : HasDerivAt (fun s : ℝ => (A + s • a) y) (a y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a y)).const_add (A y)
    exact h2.deriv
  rwa [h1, zero_smul, add_zero] at h

/-- **The derivative of the gradient at a gauge transform.** -/
theorem deriv_gaugeTransform (hA : F.IsConnection A) (ha : F.IsConnection a)
    (hu : u ∈ F.gaugeGroup) :
    S.deriv (F.gaugeTransform u A) (conjForm u a) = conjForm u (S.deriv A a) := by
  funext x
  have h1 := S.hasDerivAt_line (hA.gaugeTransform hu) (ha.conjForm hu) x
  have h2 : HasDerivAt (fun s : ℝ => S.toFun (F.gaugeTransform u A + s • conjForm u a) x)
      (conjForm u (S.deriv A a) x) 0 := by
    have h3 (s : ℝ) : S.toFun (F.gaugeTransform u A + s • conjForm u a) x =
        conjForm u (S.toFun (A + s • a)) x := by
      rw [← conjForm_smul, ← gaugeTransform_add]
      exact PiLp.ext fun i => S.toFun_gaugeTransform ((hA.line ha).isConnection s) hu x i
    simp only [h3]
    have h4 := S.hasDerivAt_line hA ha x
    have h5 (i : Fin 3) : HasDerivAt (fun s : ℝ => (u x)⁻¹ * S.toFun (A + s • a) x i * u x)
        ((u x)⁻¹ * S.deriv A a x i * u x) 0 :=
      (((PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
        h4).const_mul _).mul_const _
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.2 h5)
  exact h1.unique h2

omit [T2Space N] [I.Boundaryless] in
/-- Averages of bounded functions are bounded. -/
theorem majorant_le {g : N → ℝ≥0∞} {c : ℝ≥0} (hg : ∀ x, g x ≤ c) (x : N) :
    S.majorant.toFun g x ≤ c * S.bound := by
  refine (S.majorant.mono (h := fun _ => c * 1) (fun x => by simpa using hg x) x).trans ?_
  rw [S.majorant.smul c measurable_const]
  exact mul_le_mul_right (S.majorant_one_le x) _

omit [T2Space N] in
/-- **The gradient varies by brackets along gauge orbits.** -/
theorem deriv_covForm [CompactSpace N] (hA : F.IsConnection A) (hf : F.IsSmooth f)
    (h0 : ∀ x, (f x).re = 0) (x : N) (i : Fin 3) :
    S.deriv A (F.covForm A f) x i = ⁅S.toFun A x i, f x⁆ := by
  set a := F.covForm A f
  have ha : F.IsConnection a := hA.covForm hf h0
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ y,
      ‖(WithLp.toLp 2 fun i => f y * a y i : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])‖ₑ ≤ K := by
    have h1 : F.forms.IsSmooth fun y => WithLp.toLp 2 fun i => f y * a y i :=
      F.isParallelPairing_mul.forms.isSmooth hf ha.1
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuous_norm.continuousOn
    refine ⟨K.toNNReal, fun y => ?_⟩
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by simpa using hK y trivial)
  -- the error of the intertwining relation is of the second order
  have h1 (s : ℝ) : ‖(1 + s • f x) * S.toFun (A + s • a) x i - S.toFun A x i * (1 + s • f x)‖ ≤
      s ^ 2 * (K * S.bound) := by
    have h2 := S.enorm_mul_sub_le (f := fun y => 1 + s • f y) x hA ((hA.line ha).isConnection s)
      (isSmooth_one.add (hf.const_smul s))
    have h3 (y : N) : (WithLp.toLp 2 fun i => F.deriv i (fun y => 1 + s • f y) y +
        A y i * (1 + s • f y) - (1 + s • f y) * (A + s • a) y i : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) =
        (-s ^ 2) • WithLp.toLp 2 fun i => f y * a y i := by
      ext i : 1
      have h4 : F.deriv i (fun y => 1 + s • f y) y = s • F.deriv i f y := by
        rw [MetricBundle.deriv_add (isSmooth_one.isDiffAt y) ((hf.const_smul s).isDiffAt y),
          QuaternionBundle.deriv_one, zero_add, MetricBundle.deriv_const_smul (hf.isDiffAt y)]
      have h5 : (A + s • a) y i = A y i + s • (F.deriv i f y + ⁅A y i, f y⁆) := rfl
      rw [PiLp.toLp_apply, h4, h5]
      show _ = (-s ^ 2) • (f y * (F.deriv i f y + ⁅A y i, f y⁆))
      simp only [Ring.lie_def, mul_add, add_mul, mul_one, one_mul, mul_sub, smul_add, smul_sub,
        mul_smul_comm, smul_mul_assoc, neg_smul, sq, mul_smul]
      abel
    simp only [h3, enorm_smul] at h2
    have h6 := h2.trans (S.majorant_le (c := ‖-s ^ 2‖₊ * K) (fun y => by
      rw [ENNReal.coe_mul]; exact mul_le_mul_right (hK y) _) x)
    have h7 := ENNReal.toReal_mono (by finiteness) h6
    rw [toReal_enorm, ENNReal.toReal_mul] at h7
    refine (PiLp.norm_apply_le (WithLp.toLp 2 fun i => (1 + s • f x) * S.toFun (A + s • a) x i -
      S.toFun A x i * (1 + s • f x) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) i).trans (h7.trans_eq ?_)
    simp [mul_assoc]
  have h2 : HasDerivAt (fun s : ℝ => (1 + s • f x) * S.toFun (A + s • a) x i -
      S.toFun A x i * (1 + s • f x)) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound (K * S.bound)
      (Eventually.of_forall fun s => ?_)).trans_isLittleO
        (Asymptotics.isLittleO_pow_id one_lt_two |>.congr_right fun s => (sub_zero s).symm)
    simpa [mul_comm (s ^ 2)] using h1 s
  have h3 : HasDerivAt (fun s : ℝ => 1 + s • f x) (f x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f x)).const_add 1
  have h4 := (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_line hA ha x)
  have h5 := ((h3.mul h4).sub (h3.const_mul (S.toFun A x i))).unique h2
  simp only [Function.comp_apply, zero_smul, add_zero, one_mul, PiLp.proj_apply] at h5
  rw [Ring.lie_def, ← sub_eq_zero, ← h5]
  abel

end SliceTerm

end FurtherProofs.Orbifold
