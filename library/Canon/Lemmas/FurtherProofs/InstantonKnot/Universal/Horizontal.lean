/-
Horizontal tangent vectors at the irreducible connections of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Laplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.MixedCurvature

/-!
# Horizontal tangent vectors

Let `A` be an irreducible connection over a closed manifold.  A tangent vector at `A` is the sum of
a covariant derivative and of a form with covariant divergence zero, its horizontal part.  The
horizontal vectors are a connection for the gauge group, and its curvature is the solution of an
equation of second order.  Over a smooth family of connections both depend smoothly on the
parameters, and the curvature is that of a one-form on the parameters.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugePart`: the vertical part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.horizontalPart`: the horizontal part.
* `FurtherProofs.InstantonKnot.QuaternionBundle.verticalCurvature`: the curvature.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeForm`: the connection over a family.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.mixedCurvature_gaugeForm`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.localCurvature_gaugeForm`: the horizontal part and
  the curvature over a family.
-/

open scoped Manifold ContDiff Quaternion
open Set Module Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

section Definitions

variable (F : QuaternionBundle T) (A b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])

/-- The section whose covariant derivative is the vertical part of the tangent vector `b`. -/
def gaugePart : M → ℍ[ℝ] := F.green A (F.covDivergence A b)

/-- The horizontal part of the tangent vector `b`. -/
def horizontalPart (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] := b x - F.covForm A (F.gaugePart A b) x

/-- The curvature of the horizontal vectors on the horizontal vectors `b` and `c`. -/
def verticalCurvature : M → ℍ[ℝ] := F.green A fun x => (2 : ℝ) • ∑ i, ⁅b x i, c x i⁆

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The one-form on the parameters of a family with the vertical parts of its derivatives. -/
def gaugeForm (B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (p : P) (x : M) : P →L[ℝ] ℍ[ℝ] :=
  ∑ i, ((finBasis ℝ P).coord i).toContinuousLinearMap.smulRight
    (F.gaugePart (B p) (fun y => fderiv ℝ (fun q => B q y) p (finBasis ℝ P i)) x)

end Definitions

variable [T.HasGreen] {F : QuaternionBundle T} {A b c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

section Connection

variable (hA : F.forms.IsSmooth A) (hirr : F.IsIrreducible A) (hb : F.IsConnection b)
  (hc : F.IsConnection c)
include hA hirr hb

omit [T.HasGreen] hirr in
/-- The horizontal part is a tangent vector. -/
theorem isConnection_horizontalPart : F.IsConnection (F.horizontalPart A b) := by
  have h := isSmooth_green (F := F) (A := A) (F.covDivergence A b)
  refine ⟨hb.1.sub (isSmooth_covForm hA h), fun x i => (Quaternion.re_sub _ _).trans ?_⟩
  exact sub_eq_zero.2 ((hb.2 x i).trans (re_covForm A (h.isDiffAt x) (re_green _) i).symm)

/-- The horizontal part has covariant divergence zero. -/
theorem covDivergence_horizontalPart (x : M) :
    F.covDivergence A (F.horizontalPart A b) x = 0 := by
  refine (covDivergence_sub (hb.1.isDiffAt x)
    ((isSmooth_covForm hA (isSmooth_green _)).isDiffAt x)).trans (sub_eq_zero.2 ?_)
  exact (covDivergence_covForm_green hA hirr (isSmooth_covDivergence hA hb.1)
    (fun x => re_covDivergence (hb.1.isDiffAt x) hb.2) x).symm

/-- The vertical part of a sum. -/
theorem gaugePart_add (hc : F.IsConnection c) :
    F.gaugePart A (b + c) = F.gaugePart A b + F.gaugePart A c := by
  have h : F.covDivergence A (b + c) = F.covDivergence A b + F.covDivergence A c :=
    funext fun x => covDivergence_add (hb.1.isDiffAt x) (hc.1.isDiffAt x)
  rw [gaugePart, h]
  exact green_add hA hirr (isSmooth_covDivergence hA hb.1)
    (fun x => re_covDivergence (hb.1.isDiffAt x) hb.2) (isSmooth_covDivergence hA hc.1)
      fun x => re_covDivergence (hc.1.isDiffAt x) hc.2

/-- The vertical part of a multiple. -/
theorem gaugePart_smul (r : ℝ) : F.gaugePart A (r • b) = r • F.gaugePart A b := by
  have h : F.covDivergence A (r • b) = r • F.covDivergence A b :=
    funext fun x => covDivergence_smul (hb.1.isDiffAt x) r
  rw [gaugePart, h]
  exact green_smul hA hirr (isSmooth_covDivergence hA hb.1)
    (fun x => re_covDivergence (hb.1.isDiffAt x) hb.2) r

omit [T.HasGreen] hA hirr in
/-- The contraction of the brackets of two tangent vectors is an imaginary section. -/
private theorem isSmooth_sum_lie (hc : F.IsConnection c) :
    F.IsSmooth (fun x => (2 : ℝ) • ∑ i, ⁅b x i, c x i⁆) ∧
      ∀ x, ((2 : ℝ) • ∑ i, ⁅b x i, c x i⁆).re = 0 := by
  have hm := F.isParallelPairing_mul.forms.flip.forms.flip
  refine ⟨MetricBundle.IsSmooth.const_smul ?_ 2, fun x => imaginary.smul_mem _
    (sum_mem (S := imaginary) fun i _ => ?_)⟩
  · refine (congrArg F.IsSmooth (funext fun x => ?_)).mp
      ((F.isParallel_traceForm.isSmooth (hm.isSmooth hb.1 hc.1)).sub
        (F.isParallel_traceForm.isSmooth (hm.isSmooth hc.1 hb.1)))
    simp only [Ring.lie_def, Finset.sum_sub_distrib]
    rfl
  · show (b x i * c x i - c x i * b x i).re = 0
    rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring

/-- **The equation of the curvature of the horizontal vectors.** -/
theorem covDivergence_covForm_verticalCurvature (hc : F.IsConnection c) (x : M) :
    F.covDivergence A (F.covForm A (F.verticalCurvature A b c)) x =
      (2 : ℝ) • ∑ i, ⁅b x i, c x i⁆ :=
  covDivergence_covForm_green hA hirr (isSmooth_sum_lie hb hc).1 (isSmooth_sum_lie hb hc).2 x

end Connection

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
  {p : P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [FiniteDimensional ℝ P] in
/-- The derivatives of an imaginary function are imaginary. -/
private theorem re_fderiv {f : P → ℍ[ℝ]} (hf : DifferentiableAt ℝ f p)
    (h0 : ∀ᶠ q in nhds p, (f q).re = 0) (v : P) : (fderiv ℝ f p v).re = 0 :=
  congrArg (· v) ((PropertyP.realPart.hasFDerivAt.comp p hf.hasFDerivAt).unique
    ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq h0))

omit [T.HasGreen] [FiniteDimensional ℝ P] in
/-- The derivatives of a smooth family of connections are imaginary forms. -/
theorem isConnection_fderiv (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hB0 : ∀ p ∈ U, ∀ x i, (B p x i).re = 0) (hp : p ∈ U) (v : P) :
    F.IsConnection fun x => fderiv ℝ (fun q => B q x) p v := by
  refine ⟨(hB.fderiv hU v).isSmooth hp, fun x i => ?_⟩
  have h := ((hB.contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have h1 := (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i).hasFDerivAt.comp p h.hasFDerivAt
  refine (congrArg (fun L : P →L[ℝ] ℍ[ℝ] => (L v).re) h1.fderiv).symm.trans ?_
  exact re_fderiv h1.differentiableAt
    (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => hB0 q hq x i) v

omit [T.HasGreen] in
theorem re_gaugeForm (p : P) (x : M) (v : P) : (F.gaugeForm B p x v).re = 0 := by
  refine (congrArg (fun q : ℍ[ℝ] => q.re) (_root_.sum_apply _ _ v)).trans ?_
  exact sum_mem (S := imaginary) fun i _ => imaginary.smul_mem _ (re_green _ x)

variable (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
  (hB0 : ∀ p ∈ U, ∀ x i, (B p x i).re = 0) (hirr : ∀ p ∈ U, F.IsIrreducible (B p))
include hU hB hB0 hirr

/-- **The values of the one-form on the parameters.** -/
theorem gaugeForm_apply (hp : p ∈ U) (x : M) (v : P) :
    F.gaugeForm B p x v = F.gaugePart (B p) (fun y => fderiv ℝ (fun q => B q y) p v) x := by
  have hc := isConnection_fderiv hU hB hB0 hp
  have hA := hB.isSmooth hp
  let L : P →ₗ[ℝ] M → ℍ[ℝ] :=
    { toFun v := F.gaugePart (B p) fun y => fderiv ℝ (fun q => B q y) p v
      map_add' v w := by
        simp only [map_add]
        exact gaugePart_add hA (hirr p hp) (hc v) (hc w)
      map_smul' r v := by
        simp only [map_smul]
        exact gaugePart_smul hA (hirr p hp) (hc v) r }
  show _ = L v x
  conv_rhs => rw [← (finBasis ℝ P).sum_repr v]
  simp only [gaugeForm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, _root_.sum_apply]
  rfl

/-- The one-form on the parameters is smooth. -/
theorem isSmoothFamily_gaugeForm (v : P) : F.IsSmoothFamily U fun p x => F.gaugeForm B p x v := by
  refine MetricBundle.IsSmoothFamily.congr ?_ fun p hp x => gaugeForm_apply hU hB hB0 hirr hp x v
  have hc (p) (hp : p ∈ U) := isConnection_fderiv hU hB hB0 hp v
  exact isSmoothFamily_green hU hB hirr (isSmoothFamily_covDivergence hU hB (hB.fderiv hU v))
    fun p hp x => re_covDivergence ((hc p hp).1.isDiffAt x) (hc p hp).2

/-- **The curvature in the mixed directions** is the horizontal part. -/
theorem mixedCurvature_gaugeForm (hp : p ∈ U) (v : P) : F.mixedCurvature B (F.gaugeForm B) p v =
    F.horizontalPart (B p) fun x => fderiv ℝ (fun q => B q x) p v := by
  have h : (fun y => F.gaugeForm B p y v) = _ :=
    funext fun y => gaugeForm_apply hU hB hB0 hirr hp y v
  funext x
  rw [mixedCurvature, h]
  rfl

/-- **The curvature on two directions of the parameters** is that of the horizontal vectors. -/
theorem localCurvature_gaugeForm [I.Boundaryless] (hp : p ∈ U) (v w : P) :
    (fun x => localCurvature (fun q => F.gaugeForm B q x) univ p v w) =
      F.verticalCurvature (B p) (F.horizontalPart (B p) fun x => fderiv ℝ (fun q => B q x) p v)
        (F.horizontalPart (B p) fun x => fderiv ℝ (fun q => B q x) p w) := by
  have hΘ := isSmoothFamily_gaugeForm hU hB hB0 hirr
  have hm (p) (hp : p ∈ U) := mixedCurvature_gaugeForm hU hB hB0 hirr hp
  refine eq_green (hB.isSmooth hp) (hirr p hp)
    ((isSmoothFamily_localCurvature hU hΘ v w).isSmooth hp) (fun x => ?_) fun x => ?_
  · have h (v w : P) : (fderiv ℝ (fun q => F.gaugeForm B q x v) p w).re = 0 :=
      re_fderiv ((((hΘ v).contDiffOn x).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
        (Filter.Eventually.of_forall fun q => re_gaugeForm q x v) w
    rw [localCurvature_eq hU hΘ hp, Quaternion.re_add, Quaternion.re_sub, h, h, Ring.lie_def,
      Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  · rw [covDivergence_covForm_localCurvature hU hB hΘ (fun q hq v x => ?_) hp, hm p hp, hm p hp]
    rw [hm q hq]
    exact covDivergence_horizontalPart (hB.isSmooth hq) (hirr q hq)
      (isConnection_fderiv hU hB hB0 hq v) x

end FurtherProofs.InstantonKnot.QuaternionBundle
