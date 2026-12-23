/-
Functions on spaces of connections as differential forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.LocalMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceGradient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CurvatureFamily
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Functions on spaces of connections

A function on a space of sections is a form of degree zero.  Its product with a form has the
derivative given by the Leibniz rule.  The function of a smooth slice term is smooth, and its
derivative is a basic form of degree one.

## Main definitions

* `FurtherProofs.InstantonKnot.SectionForm.ofFunction f`: functions as forms.
* `FurtherProofs.InstantonKnot.SliceTerm.differential S`: the derivative of the function of `S`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.smul`: the derivative of the product of a
  function and a form.
* `FurtherProofs.InstantonKnot.SliceTerm.isExtDeriv_function`: the derivative of the function of a
  smooth slice term.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Line

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A function with continuous derivatives along all lines is differentiable. -/
theorem hasFDerivAt_of_hasDerivAt_line {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : P → W} {g : P → P →L[ℝ] W} (hg : Continuous g)
    (h : ∀ p v, HasDerivAt (fun t : ℝ => f (p + t • v)) (g p v) 0) (p : P) :
    HasFDerivAt f (g p) p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, h1⟩ := Metric.continuous_iff.1 hg p c hc
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  have h2 (t : ℝ) : HasDerivAt (fun t : ℝ => f (p + t • (q - p)) - t • g p (q - p))
      (g (p + t • (q - p)) (q - p) - g p (q - p)) t := by
    have h3 := h (p + t • (q - p)) (q - p)
    rw [← sub_self t] at h3
    have h4 := h3.comp_sub_const t t
    refine (h4.congr_of_eventuallyEq (.of_forall fun s => ?_)).sub
      (((hasDerivAt_id t).smul_const _).congr_deriv (one_smul ℝ _))
    show f _ = f _
    rw [add_assoc, ← add_smul, add_sub_cancel]
  have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (h2 t).hasDerivWithinAt) (C := c * ‖q - p‖) fun t ht => by
      rw [← sub_apply]
      refine ((g _ - g p).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (h1 _ ?_).le.trans_eq' (dist_eq_norm _ _)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans_lt (mem_ball_iff_norm.1 hq)
  simpa [sub_right_comm] using h3

end Line

section Function

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A function on the sections as a form of degree zero. -/
def SectionForm.ofFunction (f : (M → V) → ℝ) : SectionForm M V 0 :=
  fun A => .constOfIsEmpty ℝ (M → V) (Fin 0) (f A)

theorem SectionForm.pullback_function_smul {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (f : (M → V) → ℝ) (Ω : SectionForm M V k) (B : P → M → V) :
    (f • Ω).pullback B = fun p => f (B p) • Ω.pullback B p := by
  ext p v
  rfl

theorem SectionForm.SeesOnly.smul {f : (M → V) → ℝ} {Ω : SectionForm M V k} {K : Set M}
    (hf : (ofFunction f).SeesOnly K) (h : Ω.SeesOnly K) : (f • Ω).SeesOnly K :=
  fun _ _ _ _ hA ha => congrArg₂ (· * ·) (hf (a := 0) (a' := 0) hA fun i => i.elim0) (h hA ha)

end Function

namespace MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {𝒟 : Set (M → V)} {k : ℕ} {f : (M → V) → ℝ}
  {f' : SectionForm M V 1} {Ω : SectionForm M V k} {Ω' : SectionForm M V (k + 1)}

/-- The derivative of a function is known if it is known for families with parameters in a vector
space. -/
theorem isExtDeriv_ofFunction (h : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {B : P → M → V}, F.IsSmoothFamily univ B → (∀ p, B p ∈ 𝒟) →
      ∃ g : P → P →L[ℝ] ℝ, ContDiff ℝ ∞ g ∧ ∀ p, HasFDerivAt (fun q => f (B q)) (g p) p ∧
        ∀ v, g p v = f' (B p) fun _ => variation B p v) :
    F.IsExtDeriv 𝒟 (.ofFunction f) f' := by
  refine isExtDeriv_of_apply fun {P _ _ _ U B} hU hB hB' => ?_
  have h1 (p : P) (hp : p ∈ U) : ContDiffAt ℝ ∞ (fun q => f (B q)) p ∧
      ∀ v, fderiv ℝ (fun q => f (B q)) p v = f' (B p) fun _ => variation B p v := by
    obtain ⟨ψ, hψ, hψU, hψp⟩ := exists_contDiff_eventuallyEq_id hU hp
    obtain ⟨g, hg, h1⟩ := h (B := fun q => B (ψ q))
      (hB.comp_param (W := univ) hψ.contDiffOn fun q _ => hψU q) fun q => hB' (hψU q)
    have h2 : (fun q => f (B (ψ q))) =ᶠ[𝓝 p] fun q => f (B q) :=
      hψp.mono fun q hq => congrArg (fun q => f (B q)) hq
    have h3 : ContDiff ℝ ∞ fun q => f (B (ψ q)) := by
      refine contDiff_infty_iff_fderiv.2 ⟨fun q => (h1 q).1.differentiableAt, ?_⟩
      rwa [show fderiv ℝ (fun q => f (B (ψ q))) = g from funext fun q => (h1 q).1.fderiv]
    refine ⟨h3.contDiffAt.congr_of_eventuallyEq h2.symm, fun v => ?_⟩
    rw [← h2.fderiv_eq, (h1 p).1.fderiv, (h1 p).2]
    have h4 : variation (fun q => B (ψ q)) p v = variation B p v := funext fun x => by
      have h4 : (fun q => B (ψ q) x) =ᶠ[𝓝 p] fun q => B q x :=
        hψp.mono fun q (hq : ψ q = q) => congrArg (fun q => B q x) hq
      exact DFunLike.congr_fun (h4.fderiv_eq (𝕜 := ℝ)) v
    rw [h4, show ψ p = p from hψp.self_of_nhds]
  refine ⟨fun v p hp => (h1 p hp).1.contDiffWithinAt, fun p hp v => ?_⟩
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  refine ((h1 p hp).2 (v 0)).trans ?_
  exact congrArg (f' (B p)) (funext fun i => by rw [Subsingleton.elim i 0])

/-- The product of a form with a number. -/
private theorem wedgeAt_constOfIsEmpty {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (a : P [⋀^Fin k]→L[ℝ] ℝ) (c : ℝ) :
    wedgeAt a (ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) c) = c • a := by
  ext v
  have h1 (σ : Equiv.Perm (Fin k)) : ((Equiv.Perm.sign σ : ℤ) : ℝ) * (a (v ∘ σ) * c) = a v * c := by
    have h2 : a (v ∘ σ) = Equiv.Perm.sign σ • a v := a.toAlternatingMap.map_perm v σ
    rw [h2, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, WedgeAlgebra.sign_mul_sign,
      one_mul]
  refine (WedgeAlgebra.wedgeAt_apply _ _ v).trans ?_
  have h2 : WedgeAlgebra.altSum (fun v : Fin (k + 0) → P => a (v ∘ Fin.castAdd 0) *
      ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) c (v ∘ Fin.natAdd k)) v =
      k.factorial * (a v * c) := by
    refine (Finset.sum_congr rfl fun σ _ => h1 σ).trans ?_
    simp [Fintype.card_perm]
  rw [h2, Nat.factorial_zero, Nat.cast_one, mul_one, smul_eq_mul, inv_mul_cancel_left₀
    (by positivity), mul_comm]
  rfl

/-- **The derivative of the product of a function and a form.** -/
theorem IsExtDeriv.smul (hf : F.IsExtDeriv 𝒟 (.ofFunction f) f') (h : F.IsExtDeriv 𝒟 Ω Ω') :
    F.IsExtDeriv 𝒟 (f • Ω) (f • Ω' + (-1 : ℝ) ^ k • Ω.wedge f') := by
  have h1 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
      {B : P → M → V} (hU : IsOpen U) (hB : F.IsSmoothFamily U B) (hB' : MapsTo B U 𝒟) :
      ContDiffOn ℝ ∞ (fun p => f (B p)) U :=
    (ContinuousAlternatingMap.apply ℝ P ℝ (0 : Fin 0 → P)).contDiff.comp_contDiffOn
      (hf.contDiffOn hU hB hB')
  refine ⟨fun hU hB hB' => ?_, fun {P _ _ _ U B} hU hB hB' p hp => ?_⟩
  · rw [SectionForm.pullback_function_smul]
    exact (h1 hU hB hB').smul (h.contDiffOn hU hB hB')
  have h2 := ((h1 hU hB hB').contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h3 := h.differentiableAt hU hB hB' hp
  have h4 := hf.extDeriv_eq hU hB hB' p hp
  rw [show (SectionForm.ofFunction f).pullback B = fun p =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) (f (B p)) from rfl, extDeriv_constOfIsEmpty,
    ← ContinuousAlternatingMap.alternatizeUncurryFin_constOfIsEmptyLIE_comp] at h4
  ext v
  have h5 := WedgeAlgebra.alternatizeUncurryFin_wedgeAt_right (A := ℝ) (p := k) (q := 0)
    (a := Ω.pullback B p) (D := ContinuousAlternatingMap.constOfIsEmptyLIE ℝ P ℝ (Fin 0) ∘L
      fderiv ℝ (fun p => f (B p)) p)
    (L := (fderiv ℝ (fun p => f (B p)) p).smulRight (Ω.pullback B p))
    (fun w => (wedgeAt_constOfIsEmpty _ (fderiv ℝ (fun p => f (B p)) p w)).symm) v
  have h6 : _root_.extDeriv (fun p => f (B p) • Ω.pullback B p) p = f (B p) •
      _root_.extDeriv (Ω.pullback B) p + ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (fun p => f (B p)) p).smulRight (Ω.pullback B p)) := by
    rw [_root_.extDeriv, fderiv_fun_smul h2 h3, ContinuousAlternatingMap.alternatizeUncurryFin_add,
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    rfl
  rw [SectionForm.pullback_function_smul, h6, ContinuousAlternatingMap.add_apply]
  refine (congrArg₂ (· + ·) ?_ (h5.trans ?_)).trans
    (ContinuousAlternatingMap.add_apply (f := (f • Ω').pullback B p)
      (g := ((-1 : ℝ) ^ k • Ω.wedge f').pullback B p) v).symm
  · rw [SectionForm.pullback_function_smul, h.extDeriv_eq hU hB hB' p hp]
  · rw [SectionForm.pullback_smul, h4]
    exact congrArg ((-1 : ℝ) ^ k • · v) (SectionForm.pullback_wedge Ω f' B p).symm

end MetricBundle

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- The derivative of the function of a slice term. -/
def differential : SectionForm N (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) 1 :=
  .ofLinear fun A => linearIntegral T.volume ∘ₗ
    LinearMap.pi fun x => innerₗ (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (S.toFun A x) ∘ₗ LinearMap.proj x

variable {S} [BoundarylessManifold I N] [T2Space N] [CompactSpace N]
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

theorem differential_apply (hA : F.IsConnection A) {a : Fin 1 → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth (a 0)) :
    S.differential A a = ∫ x, ⟪S.toFun A x, a 0 x⟫ ∂T.volume :=
  linearIntegral_apply ((S.isConnection hA).1.integrable_inner (.of_compactSpace _) ha)

/-- **The derivative of the function** of a smooth slice term. -/
theorem isExtDeriv_function (hS : S.IsSmoothTerm) :
    F.forms.IsExtDeriv {A | F.IsConnection A} (.ofFunction S.function) S.differential := by
  refine MetricBundle.isExtDeriv_ofFunction fun {P _ _ _ B} hB hB' => ?_
  let e : P ≃L[ℝ] (Fin (Module.finrank ℝ P) → ℝ) := (Module.finBasis ℝ P).equivFunL
  have h1 : F.forms.IsSmoothFamily univ fun p => S.toFun (B p) := by
    have h := (hS.isSmoothFamily (hB.comp_param (W := univ) e.symm.contDiff.contDiffOn
      fun _ _ => mem_univ _) fun c => hB' _).comp_param (W := univ) e.contDiff.contDiffOn
        fun _ _ => mem_univ _
    simpa using h
  have h2 (v : P) : ContDiff ℝ ∞ fun p => ∫ x, ⟪S.toFun (B p) x, variation B p v x⟫ ∂T.volume :=
    contDiffOn_univ.1 (contDiffOn_integral_of_compact isOpen_univ
      (MetricBundle.isSmoothFamily_trivial.1 (F.forms.isParallelPairing_inner.isSmoothFamily h1
        (hB.fderiv isOpen_univ v))) isCompact_univ fun _ x hx => (hx (mem_univ x)).elim)
  let g (p : P) : P →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((linearIntegral T.volume ∘ₗ LinearMap.pi fun x =>
      innerₗ (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (S.toFun (B p) x) ∘ₗ LinearMap.proj x) ∘ₗ variation B p)
  have h3 (p v : P) : g p v = ∫ x, ⟪S.toFun (B p) x, variation B p v x⟫ ∂T.volume :=
    differential_apply (hB' p) (a := fun _ => variation B p v)
      ((hB.fderiv isOpen_univ v).isSmooth (mem_univ p))
  have h4 : ContDiff ℝ ∞ g := contDiff_clm_apply_iff.2 fun v => by
    simpa only [h3] using h2 v
  refine ⟨g, h4, fun p => ⟨hasFDerivAt_of_hasDerivAt_line (f := fun q => S.function (B q))
    h4.continuous (fun p v => ?_) p, fun v => rfl⟩⟩
  have h5 : F.IsConnectionPath fun t : ℝ => B (p + t • v) :=
    ⟨MetricBundle.isSmoothFamily_univ_iff.1 (hB.comp_param (W := univ)
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun _ _ => mem_univ _),
        fun t => (hB' _).2⟩
  refine (S.hasDerivAt_function 0 h5).congr_deriv ?_
  rw [h3]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h6 := ((((hB.contDiffOn x).contDiffAt univ_mem).differentiableAt (by simp) :
    DifferentiableAt ℝ (fun q => B q x) p).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p) (by simp)).deriv
  simp only [zero_smul, add_zero]
  refine congrArg (fun b => ⟪S.toFun (B p) x, b⟫) (h6.trans ?_)
  rw [one_smul]
  rfl

omit [BoundarylessManifold I N] [T2Space N] [CompactSpace N] in
/-- The function is basic. -/
theorem isBasic_function : F.IsBasic {A | F.IsConnection A} (.ofFunction S.function) where
  apply_gaugeTransform hA _ hu _ := S.function_gaugeTransform hA hu
  apply_eq_zero {_ _ _ i} := i.elim0

/-- The derivative of the function is a basic form. -/
theorem isBasic_differential : F.IsBasic {A | F.IsConnection A} S.differential where
  apply_gaugeTransform {A u a} hA _ hu ha := by
    rw [differential_apply hA (ha 0).1, differential_apply (hA.gaugeTransform hu)
      (a := fun i => QuaternionBundle.conjForm u (a i)) ((ha 0).conjForm hu).1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [PiLp.inner_apply, S.toFun_gaugeTransform hA hu]
    exact Finset.sum_congr rfl fun i _ => PropertyP.inner_conj (hu.2 x) _ _
  apply_eq_zero {A ξ a i} hA _ hξ _ ha := by
    obtain rfl := Subsingleton.elim i 0
    rw [differential_apply hA (by rw [ha]; exact QuaternionBundle.isSmooth_covForm hA.1 hξ), ha]
    exact S.integral_inner_covForm hA hξ

end SliceTerm

end FurtherProofs.InstantonKnot
