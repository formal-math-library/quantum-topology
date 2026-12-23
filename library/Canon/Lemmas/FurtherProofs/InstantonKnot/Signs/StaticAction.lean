/-
Gauge transformations of a slice act on the forms over its cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PairConjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.JetValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceLabels

/-!
# Gauge transformations of a slice

The gauge transformations of a slice are those of its cylinder which do not depend on the time.
They act on the forms over the cylinder, and they carry the operators `d/dt + D + b` along.  If such
a transformation fixes a critical connection without parallel sections, then it is `1` or `-1` at
each point and acts trivially.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.conjugateJets`,
  `FurtherProofs.InstantonKnot.SliceDatum.conjugateLp`: the actions on the forms over the
  cylinder.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.carriesTerm_limitTerm`: the linearised equations on the
  slice are carried along.
* `FurtherProofs.InstantonKnot.SliceDatum.line_conjugateJets`: so are the operators over the
  cylinder.
* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.eq_one_or_of_gaugeTransform_eq`: stabilisers.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction Quaternion NNReal
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]}

namespace QuaternionBundle

theorem conjugatePairs_apply (g : F.gaugeGroup) (p : SmoothSection F.imaginaryPairs) (x : N) :
    conjugatePairs F g p x = conjugateFibre g.1 x (p x) := conjPair_inv_apply g p x

end QuaternionBundle

private theorem SliceTerm.limitTerm_add (S : SliceTerm F) (hX : F.IsConnection X)
    (p : SmoothSection F.imaginaryPairs) : S.limitTerm hX p +
      (F.isParallelSymbol_imaginaryPairs.operator p : Completion (SmoothSection F.imaginaryPairs))
        = (S.hessian hX p : Completion (SmoothSection F.imaginaryPairs)) := by
  rw [SliceTerm.limitTerm_coe, ← Completion.coe_add, sub_add_cancel]

/-- **The linearised equations** on the slice are carried along. -/
theorem SliceTerm.carriesTerm_limitTerm (S : SliceTerm F) (hX : F.IsConnection X)
    (g : F.gaugeGroup) (hX' : F.IsConnection (F.gaugeTransform (g⁻¹).1 X)) :
    CarriesTerm F.isParallelSymbol_imaginaryPairs.operator (F.conjugatePairs g) (S.limitTerm hX)
      (S.limitTerm hX') := fun p => by
  have h1 : S.hessian hX' (F.conjugatePairs g p) = F.conjugatePairs g (S.hessian hX p) :=
    S.hessian_gaugeTransform hX (QuaternionBundle.inv_mem_gaugeGroup g.2) p
  rw [S.limitTerm_add, S.limitTerm_add, completionCongr_coe, h1]

open QuaternionBundle

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] in
private theorem deriv_eq_of_gaugeTransform_eq (hu : u ∈ F.gaugeGroup) (h : F.gaugeTransform u X = X)
    (i : Fin 3) (x : N) : F.deriv i u x = u x * X x i - X x i * u x := by
  have h1 := congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => u x * a i) (congrFun h x)
  simp only [gaugeTransform_apply, mul_add, mul_assoc,
    mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup hu x)] at h1
  exact eq_sub_of_add_eq' h1

/-- **Gauge transformations which fix a critical connection** are `1` or `-1` at each point. -/
theorem SliceTerm.IsRegular.eq_one_or_of_gaugeTransform_eq (hS : S.IsRegular) (hX : S.IsCritical X)
    (hu : u ∈ F.gaugeGroup) (h : F.gaugeTransform u X = X) (x : N) : u x = 1 ∨ u x = -1 := by
  have h1 : F.IsSmooth fun x => star (u x) := isSmooth_star hu.1
  have h2 : (fun x => u x - star (u x)) = 0 := by
    refine hS.eq_zero_of_covForm hX ⟨hu.1.sub h1, .of_compactSpace _, fun x => by simp⟩
      (funext fun x => PiLp.ext fun i => ?_)
    have h2 : F.deriv i (fun x => u x - star (u x)) x = F.deriv i u x - star (F.deriv i u x) := by
      rw [MetricBundle.deriv_sub (hu.1.isDiffAt x) (h1.isDiffAt x), deriv_star (hu.1.isDiffAt x)]
    rw [covForm_apply, h2, deriv_eq_of_gaugeTransform_eq hu h, Ring.lie_def, star_sub, star_mul,
      star_mul, Quaternion.star_eq_neg.2 (hX.1.2 x i)]
    change _ = 0
    noncomm_ring
  refine mul_self_eq_one_iff.1 ?_
  have h3 : u x * star (u x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.2, one_mul,
      Quaternion.coe_one]
  rwa [← sub_eq_zero.1 (congrFun h2 x)] at h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] in
/-- Such gauge transformations act trivially. -/
theorem QuaternionBundle.gaugeTransform_eq_self (hu : u ∈ F.gaugeGroup)
    (h : F.gaugeTransform u X = X) (h' : ∀ x, u x = 1 ∨ u x = -1)
    (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : F.gaugeTransform u A = A := by
  refine funext fun x => PiLp.ext fun i => ?_
  have h1 : F.deriv i u x = 0 := by
    rw [deriv_eq_of_gaugeTransform_eq hu h]
    rcases h' x with h | h <;> simp [h]
  rw [gaugeTransform_apply, h1, mul_zero, add_zero]
  rcases h' x with h | h <;> simp [h]

end Slice

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} (N : SliceDatum I)

private theorem exists_norm_deriv_le (g : N.bundle.gaugeGroup) :
    ∃ C : ℝ≥0, ∀ x i, ‖N.bundle.cylinder.deriv i (fun p => g.1 p.2) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (MetricBundle.isBounded_of_forall_eq (R := 0)
    (fun c => N.bundle.toMetricBundle.isIdentification_translate c)
      (QuaternionBundle.static_mem_gaugeGroup g.2).1 fun _ _ _ _ => rfl).1.exists_bound
  exact ⟨C.toNNReal, fun x i => ((PiLp.norm_apply_le _ i).trans (hC x).2).trans
    (Real.le_coe_toNNReal _)⟩

/-- **Gauge transformations of the slice** as gauge transformations of the cylinder. -/
def constantGauge : N.bundle.gaugeGroup →* N.bundle.cylinder.boundedGaugeGroup where
  toFun g := ⟨⟨fun p => g.1 p.2, QuaternionBundle.static_mem_gaugeGroup g.2⟩,
    N.exists_norm_deriv_le g⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem coeFn_conjugate (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    QuaternionBundle.conjugateLp (N.constantGauge g).1 f =ᵐ[N.frame.cylinder.volume]
      fun p => conjugate g.1 p.2 (f p) :=
  QuaternionBundle.coeFn_conjugateLp (N.constantGauge g).1 f

/-- The action on the square integrable forms over the cylinder. -/
def conjugateLp : N.bundle.gaugeGroup →* Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume where
  toFun g := (QuaternionBundle.conjugateLp (N.constantGauge g).1).toContinuousLinearEquiv
  map_one' := ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [N.coeFn_conjugate 1 f] with p hp
    exact hp.trans (conjugate_eq_self_of_eq_one_or (.inl rfl) _)
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [N.coeFn_conjugate (g * h) f, N.coeFn_conjugate g
      (QuaternionBundle.conjugateLp (N.constantGauge h).1 f), N.coeFn_conjugate h f] with p h1 h2 h3
    exact h1.trans ((conjugate_mul _).trans ((congrArg _ h3.symm).trans h2.symm))

variable {N}

theorem coeFn_conjugateLp (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.conjugateLp g f =ᵐ[N.frame.cylinder.volume] fun p => conjugate g.1 p.2 (f p) :=
  N.coeFn_conjugate g f

variable [I.Boundaryless]

variable (N) in
/-- **The action on the forms over the cylinder.** -/
def conjugateJets : N.bundle.gaugeGroup →*
    N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets where
  toFun g := QuaternionBundle.conjugateJets (N.constantGauge g)
  map_one' := ContinuousLinearEquiv.ext <| funext fun K =>
    N.bundle.cylinder.imaginaryForms.injective_jetValue <|
      (QuaternionBundle.jetValue_conjugateJets (N.constantGauge 1) K).trans
        (DFunLike.congr_fun N.conjugateLp.map_one _)
  map_mul' g h := ContinuousLinearEquiv.ext <| funext fun K =>
    N.bundle.cylinder.imaginaryForms.injective_jetValue <|
      (QuaternionBundle.jetValue_conjugateJets (N.constantGauge (g * h)) K).trans <|
        (DFunLike.congr_fun (N.conjugateLp.map_mul g h) _).trans <|
          ((QuaternionBundle.jetValue_conjugateJets (N.constantGauge g) _).trans
            (congrArg _ (QuaternionBundle.jetValue_conjugateJets (N.constantGauge h) K))).symm

theorem jetValue_conjugateJets (g : N.bundle.gaugeGroup)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (N.conjugateJets g K) =
      N.conjugateLp g (N.bundle.cylinder.imaginaryForms.jetValue K) :=
  QuaternionBundle.jetValue_conjugateJets (N.constantGauge g) K

theorem coeFn_jetValue_conjugateJets (g : N.bundle.gaugeGroup)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.bundle.cylinder.imaginaryForms.jetValue (N.conjugateJets g K) =ᵐ[N.frame.cylinder.volume]
      fun p => conjugate g.1 p.2 (N.bundle.cylinder.imaginaryForms.jetValue K p) := by
  rw [jetValue_conjugateJets]
  exact coeFn_conjugateLp g _

/-- **The operators over the cylinder are carried along.** -/
theorem line_conjugateJets (g : N.bundle.gaugeGroup) {c c' : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs g) (c t) (c' t)) (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line c' (N.conjugateJets g K) = N.conjugateLp g (N.line c K) :=
  N.bundle.isParallelSymbol_imaginaryPairs.lineOperator_eq
    (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) (F' := N.bundle.cylinder.imaginaryForms)
    (γ := imaginarySymbol) (ρ := imaginaryPair.toContinuousLinearEquiv)
    (σ := imaginaryPair.toContinuousLinearEquiv)
    N.bundle.isParallel_imaginaryPair (IsParallel.symm N.bundle.isParallel_imaginaryPair)
    (fun i p => Fin.cases (congrArg imaginaryPair (imaginarySymbol_zero p))
      (fun i => imaginaryPair_imaginarySymbol i p) i)
    (U := N.bundle.conjugatePairs g) (Z := conjugateFibre g.1)
    (QuaternionBundle.conjugatePairs_apply g) (A := conjugate g.1)
    (fun _ => conjugateFibre_imaginaryPair) (B := conjugate g.1)
    (fun _ => conjugateFibre_imaginaryPair) (a := (N.conjugateJets g).toContinuousLinearMap)
    (fun _ _ => QuaternionBundle.isJet_conjugateJets (N.constantGauge g))
    (b := (N.conjugateLp g).toContinuousLinearMap) (coeFn_conjugateLp g) hc K

theorem line_eq_conjugate (g : N.bundle.gaugeGroup) {c c' : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs g) (c t) (c' t)) :
    N.line c' = (N.conjugateLp g).toContinuousLinearMap ∘L N.line c ∘L
      (N.conjugateJets g).symm.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun K => (congrArg _ ((N.conjugateJets g).apply_symm_apply K).symm).trans
    (line_conjugateJets g hc _)

variable {g : N.bundle.gaugeGroup} (h : ∀ y, g.1 y = 1 ∨ g.1 y = -1)
include h

theorem conjugatePairs_eq_one : N.bundle.conjugatePairs g = 1 :=
  LinearIsometryEquiv.ext fun p => DFunLike.ext _ _ fun y =>
    (QuaternionBundle.conjugatePairs_apply g p y).trans
      (conjugateFibre_eq_self_of_eq_one_or (h y) (p y))

omit [I.Boundaryless] in
theorem conjugateLp_eq_one : N.conjugateLp g = 1 :=
  ContinuousLinearEquiv.ext <| funext fun f => Lp.ext <| by
    filter_upwards [coeFn_conjugateLp g f] with p hp
    exact hp.trans (conjugate_eq_self_of_eq_one_or (h p.2) _)

theorem conjugateJets_eq_one : N.conjugateJets g = 1 :=
  ContinuousLinearEquiv.ext <| funext fun K =>
    N.bundle.cylinder.imaginaryForms.injective_jetValue <|
      (jetValue_conjugateJets g K).trans (DFunLike.congr_fun (conjugateLp_eq_one h) _)

end SliceDatum

end FurtherProofs.InstantonKnot
