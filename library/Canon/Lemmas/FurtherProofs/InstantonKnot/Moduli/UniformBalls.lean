/-
One bound for the volumes of balls in the spaces of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.ExistsRegularLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniformSliceBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.TranslateDistance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.UniformInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LipschitzImage
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallBalls
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Inequality

/-!
# One bound for the volumes of balls

Near a solution the others are, up to gauge equivalence, its sums with the small zeros of the
equation with gauge fixing.  These zeros have coordinates in the kernel of the linearised equation.
The constants are the same for all solutions of one small dimension.  So one bound holds for the
volumes of balls with one radius in the spaces of these solutions.

## Main definitions

* `FurtherProofs.InstantonKnot.ballRadius C`, `FurtherProofs.InstantonKnot.ballVolume C k`: the
  radius and the bound for the volume, for given constants in the estimates.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsSliceBound.measure_le`: the volume near a solution.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_volume_ball_le`: the
  volumes of balls.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace formBracket selfDualForm)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Zeros near zero** have coordinates in the kernel of the derivative, if this has a bounded
right inverse. -/
private theorem exists_coordinates {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {f' : X → X →L[ℝ] Y}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (h0 : f 0 = 0) {B : ℝ≥0}
    (hB : ∀ x, ‖f' x - f' 0‖ ≤ B * ‖x‖) {R : Y →L[ℝ] X} (hR : ∀ y, f' 0 (R y) = y) {c η : ℝ}
    (hRc : ‖R‖ ≤ c) (hη : c * (B * η) ≤ 1 / 2) [FiniteDimensional ℝ (f' 0).ker] {k : ℕ}
    (hk : finrank ℝ (f' 0).ker = k) : ∃ φ : X → EuclideanSpace ℝ (Fin k),
      (∀ x, ‖x‖ ≤ η → f x = 0 → ‖φ x‖ ≤ 2 * ‖x‖) ∧ ∀ x x', ‖x‖ ≤ η → ‖x'‖ ≤ η → f x = 0 →
        f x' = 0 → ‖x - x'‖ ≤ 2 * ‖φ x - φ x'‖ := by
  let e : (f' 0).ker ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((stdOrthonormalBasis ℝ (f' 0).ker).reindex (finCongr hk)).repr
  let φ (x : X) : (f' 0).ker := ⟨x - R (f' 0 x), by simp [hR]⟩
  have key {x x' : X} (hx : ‖x‖ ≤ η) (hx' : ‖x'‖ ≤ η) (h : f x = f x') :
      ‖(φ x - φ x' : X) - (x - x')‖ ≤ 1 / 2 * ‖x - x'‖ := by
    have h1 := (convex_closedBall (0 : X) η).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := f' 0) (C := B * η) (fun y _ => (hf y).hasFDerivWithinAt)
      (fun y hy => (hB y).trans (by gcongr; exact mem_closedBall_zero_iff.1 hy))
      (mem_closedBall_zero_iff.2 hx') (mem_closedBall_zero_iff.2 hx)
    rw [h, sub_self, zero_sub, norm_neg] at h1
    have h2 : (φ x - φ x' : X) - (x - x') = -R (f' 0 (x - x')) := by
      simp only [φ, map_sub]
      abel
    rw [h2, norm_neg]
    calc ‖R (f' 0 (x - x'))‖ ≤ c * (B * η * ‖x - x'‖) := R.le_of_opNorm_le_of_le hRc h1
      _ = c * (B * η) * ‖x - x'‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * ‖x - x'‖ := by gcongr
  refine ⟨fun x => e (φ x), fun x hx hx0 => ?_, fun x x' hx hx' hx0 hx0' => ?_⟩
  · have h1 := key hx (x' := 0) (by simpa using (norm_nonneg x).trans hx) (hx0.trans h0.symm)
    have h2 : φ 0 = 0 := by simp [φ]
    have h3 : ‖φ x‖ ≤ ‖x‖ + ‖(φ x : X) - x‖ := norm_le_insert' (φ x : X) x
    rw [h2, Submodule.coe_zero, sub_zero, sub_zero] at h1
    rw [e.norm_map]
    linarith [norm_nonneg x]
  · have h1 := key hx hx' (hx0.trans hx0'.symm)
    have h2 : ‖x - x'‖ ≤ ‖φ x - φ x'‖ + ‖(φ x - φ x' : X) - (x - x')‖ := norm_le_insert _ _
    rw [← map_sub, e.norm_map]
    linarith

/-- The bound of the right inverses of the linearised equation, for constants at most `C`. -/
private def inverseBound (C : ℝ≥0) : ℝ≥0 :=
  1 + (1 + 16 * C + (‖imaginaryBracket ∘L imaginaryPart‖₊ * C + C)) * C

/-- The norm up to which zeros have coordinates, for constants at most `C`. -/
private def kernelRadius (C : ℝ≥0) : ℝ≥0 :=
  1 / (2 * (inverseBound C * (32 * C ^ 2 + (C + (C * C) ^ 2))) + 1)

private theorem kernelRadius_pos (C : ℝ≥0) : 0 < kernelRadius C := by
  unfold kernelRadius
  positivity

private theorem inverseBound_mul_le (C : ℝ≥0) : (inverseBound C : ℝ) *
    ((32 * C ^ 2 + (C + (C * C) ^ 2) : ℝ≥0) * kernelRadius C) ≤ 1 / 2 := by
  have h1 : inverseBound C * (32 * C ^ 2 + (C + (C * C) ^ 2)) * kernelRadius C ≤ 1 / 2 := by
    rw [kernelRadius, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) two_pos, one_mul,
      mul_comm]
    exact le_add_of_nonneg_right zero_le
  rw [← mul_assoc]
  exact_mod_cast h1

/-- The radius of balls around solutions, for constants at most `C`. -/
def ballRadius (C : ℝ≥0) : ℝ≥0 := sliceRadius C (kernelRadius C)

theorem ballRadius_pos (C : ℝ≥0) : 0 < ballRadius C := sliceRadius_pos C (kernelRadius_pos C)

/-- A bound for the volume of these balls in a space of dimension `k`. -/
def ballVolume (C : ℝ≥0) (k : ℕ) : ℝ≥0∞ :=
  ballFactor k * ((2 * (2 : ℕ) + 1) * (((2 * max 1 C : ℝ≥0) + 1) * (k + 1))) ^ k

theorem ballVolume_lt_top (C : ℝ≥0) (k : ℕ) : ballVolume C k < ⊤ :=
  ENNReal.mul_lt_top (ballFactor_lt_top k) (by finiteness)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F}

namespace Perturbation

variable [BoundarylessManifold I M] {A a : M → FormSpace}

omit [T2Space M] [SigmaCompactSpace M] in
/-- The equation for the sum of a connection and a form in its slice. -/
private theorem equation_add (hA : F.IsConnection A) (ha : F.IsConnection a) {x : M}
    (h0 : F.deformation A a x 0 = 0) : P.equation (A + a) x = P.equation A x +
      (F.deformation A a x + (1 / 2 : ℝ) • formBracket (a x) (a x) +
        (P.toFun (A + a) x - P.toFun A x)) := by
  have h1 : selfDualForm (F.selfDualCurvature (A + a)) x = selfDualForm (F.selfDualCurvature A) x +
      (F.deformation A a x + (1 / 2 : ℝ) • formBracket (a x) (a x)) := by
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [h0, selfDualForm, PropertyP.formBracket_apply_zero, Ring.lie_def]
    · exact (F.selfDualCurvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) i).trans (add_assoc _ _ _)
  show selfDualForm (F.selfDualCurvature (A + a)) x + P.toFun (A + a) x =
    selfDualForm (F.selfDualCurvature A) x + P.toFun A x + _
  rw [h1]
  abel

/-- Solutions in the slice of a solution are zeros of the equation on forms of class `L²_1`. -/
private theorem sliceMap_eq_zero (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) (hA0 : P.equation A = 0) {J : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w)
    (h0 : P.equation (A + fun x => toForm (w x)) = 0) (hc : F.IsCoclosed A fun x => toForm (w x)) :
    P.sliceMap hA hb hC J = 0 := by
  have ha := QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth
  refine Lp.ext ?_
  filter_upwards [toForm_sliceMap (P := P) hA hb hC hw, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume]
    with x h1 h2
  have h3 := equation_add (P := P) hA ha ((F.isCoclosed_iff hA ha).1 hc x)
  rw [h0, hA0, Pi.zero_apply, zero_add] at h3
  rw [h2]
  exact toForm.injective ((h1.trans h3.symm).trans (map_zero _).symm)

variable {K : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant K]
  (hs : ∀ z : P.problem.SolutionSpace K, F.IsSolution P.toFun z.field)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε) (hE : finrank ℝ E = 4) {S : ℝ≥0}
  (hS : F.imaginaryForms.IsEmbedded S)
include hs W hE

/-- **Solutions near a solution** are equivalent to its sums with small zeros. -/
private theorem exists_isTranslate {z y : P.problem.SolutionSpace K} {C : ℝ≥0}
    (hz : P.IsSliceBound z.field C) {η : ℝ≥0} (hη : 0 < η) (h : edist y z < sliceRadius C η) :
    ∃ (x : F.imaginaryForms.jets) (y' : P.problem.SolutionSpace K), ‖x‖ ≤ η ∧
      P.sliceMap z.isSolution.isField.1 z.isSolution.isField.2 hS x = 0 ∧
      (OrbitSpace.mk y' : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K)) =
        OrbitSpace.mk y ∧
      F.theory.IsTranslate (z.parameter, z.field) ((), x) (y'.parameter, y'.field) := by
  have hτ := W.isEndSystem
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  have hA := z.isSolution.isField
  have h0 (y : P.problem.SolutionSpace K) : P.equation y.field = 0 := (isSolution_iff.1 (hs y)).2
  rw [Problem.SolutionSpace.edist_eq, max_lt_iff, max_lt_iff] at h
  obtain ⟨x, w, hx, hw, he, hc⟩ := hz.exists_isGaugeEquivalent hE hχ hτ.isExhaustion hA.1
    y.isSolution.isField.1 hη (by simp [h0]) (by simp [h0]) h.2.1.le h.2.2.le
  have ha := QuaternionBundle.isConnection_toForm (F := F) hw.isSmooth
  have h1 : P.equation (z.field + fun x => toForm (w x)) = 0 := by
    obtain ⟨u, hu, hwu⟩ := he
    rw [← hwu]
    refine funext fun x => norm_eq_zero.1 ?_
    rw [P.norm_equation_gaugeTransform y.isSolution.isField.1 hu]
    exact norm_eq_zero.2 (congrFun (h0 y) x)
  -- the transform is bounded
  have h2 : MemLp (fun x => toForm (w x)) 4 T.volume :=
    toForm.toContinuousLinearMap.comp_memLp' (.ae_eq hw.fst_ae_eq ⟨Lp.aestronglyMeasurable _,
      (hS x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩)
  have h3 := P.tendsto_cocompact hτ (F' := fun k => (W.toEnd k).bundle.toMetricBundle)
    (fun k => (W.toEnd k).isIdentification) hA.1 hA.2 ⟨0, fun x _ => congrFun (h0 z) x⟩ ha h2 h1 hc
  obtain ⟨b, hb⟩ := (ha.1.continuous_norm.isBounded_range_iff_isBigO.2
    (h3.norm.isBigO_one ℝ)).exists_norm_le
  obtain ⟨b', hb'⟩ := hA.2
  have h4 : F.theory.IsField (z.field + fun x => toForm (w x)) :=
    ⟨hA.1.add ha, b' + b, fun x => norm_add_le_of_le (hb' x)
      (by simpa using hb _ (mem_range_self x))⟩
  let y' : P.problem.SolutionSpace K := ⟨((), z.field + fun x => toForm (w x)),
    Problem.IsInvariant.mem_solutions y.2 h4 he⟩
  exact ⟨x, y', hx, sliceMap_eq_zero hA.1 hA.2 hS (h0 z) hw h1 hc, OrbitSpace.mk_eq_iff.2
    (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, F.theory.equivalence.symm he⟩), w, hw, rfl⟩

variable {k : ℕ} {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K))}
  (hμ : ∀ q, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ d ≤ δ, μ {p | edist p q < d} ≤ ballFactor k * d ^ k)
include hμ

/-- **The volume near a solution** is bounded in terms of the constants in the estimates. -/
theorem IsSliceBound.measure_le {z : P.problem.SolutionSpace K} {C : ℝ≥0}
    (hz : P.IsSliceBound z.field C) (hd : P.HasDualBound z.field univ C)
    (hreg : P.IsRegularPoint k z.field) :
    μ {q | ∃ y, OrbitSpace.mk y = q ∧ edist y z < ballRadius C} ≤ ballVolume C k := by
  have hS := hz.isEmbedded
  set η := kernelRadius C
  have hη1 : (η : ℝ) ≤ 1 := by
    exact_mod_cast div_le_one_of_le₀ (le_add_of_nonneg_left zero_le) zero_le
  have hA := z.isSolution.isField
  have hz0 := (isSolution_iff.1 (hs z)).2
  obtain ⟨R, hR, hRc, -⟩ := exists_rightInverse W.isEndSystem.isExhaustion hz.isCurvatureBound hS
    hA.1 hz.norm_le hd
  replace hRc : ‖R‖ ≤ inverseBound C := by
    refine hRc.trans ?_
    simp only [inverseBound]
    push_cast
    gcongr
    exact hz.bound_le
  have hB : P.sliceBound C ≤ 32 * C ^ 2 + (C + (C * C) ^ 2) := by
    unfold sliceBound jetBound
    gcongr <;> exact hz.bound_le
  obtain ⟨hF, -, hk⟩ := hreg.isFredholm_sliceDeriv hA.1 hA.2 hS
  have := hF.finite_ker
  have h0 : P.sliceMap hA.1 hA.2 hS 0 = 0 := by
    have h1 : (z.field + fun x => toForm ((0 : M → ImaginaryForm 4) x)) = z.field :=
      funext fun x => by simp
    exact sliceMap_eq_zero hA.1 hA.2 hS hz0 (w := 0) .zero (h1.symm ▸ hz0) fun φ _ => by simp
  have hD (x : F.imaginaryForms.jets) := norm_sliceDeriv_sub_le (P := P) hA.1 hA.2 hS x 0
  simp only [sub_zero] at hD
  obtain ⟨φ, hφ, hφ'⟩ := exists_coordinates (hasFDerivAt_sliceMap hA.1 hA.2 hS) h0
    (fun x => (hD x).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hB) (norm_nonneg x)))
    hR hRc (inverseBound_mul_le C) hk
  let Z : Set (F.imaginaryForms.jets × P.problem.SolutionSpace K) := {p | ‖p.1‖ ≤ η ∧
    P.sliceMap hA.1 hA.2 hS p.1 = 0 ∧
      F.theory.IsTranslate (z.parameter, z.field) ((), p.1) (p.2.parameter, p.2.field)}
  have h1 (p) (hp : p ∈ Z) : ‖φ p.1‖ ≤ (2 : ℕ) :=
    (hφ _ hp.1 hp.2.1).trans (by push_cast; linarith [hp.1])
  have h2 (p) (hp : p ∈ Z) (p') (hp' : p' ∈ Z) :
      edist (OrbitSpace.mk p.2 : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace K))
        (OrbitSpace.mk p'.2) ≤ (2 * max 1 C : ℝ≥0) * edist (φ p.1) (φ p'.1) := by
    have h3 := hφ' _ _ hp.1 hp'.1 hp.2.1 hp'.2.1
    have h4 : edist ((() : Unit), p.1) ((), p'.1) = edist p.1 p'.1 := by
      rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
    have h5 : edist p.2 p'.2 ≤ (max 1 C : ℝ≥0) * edist p.1 p'.1 :=
      (Problem.SolutionSpace.edist_le_of_isTranslate (𝒯 := F.theory) hS hp.2.2 hp'.2.2).trans_eq
        (congrArg _ h4)
    have h6 : nndist p.1 p'.1 ≤ 2 * nndist (φ p.1) (φ p'.1) := by
      rw [nndist_eq_nnnorm, nndist_eq_nnnorm]
      exact_mod_cast h3
    refine (OrbitSpace.edist_mk_le _ _).trans (h5.trans ?_)
    rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
      mul_comm 2, mul_assoc]
    gcongr
  refine (measure_mono ?_).trans (measure_image_le_of_edist_le hμ h1 h2)
  rintro _ ⟨y, rfl, hy⟩
  obtain ⟨x, y', hx, hx0, hy', h⟩ := exists_isTranslate hs W hE hS hz (kernelRadius_pos C) hy
  exact ⟨(x, y'), ⟨hx, hx0, h⟩, hy'⟩

end Perturbation

namespace QuaternionBundle.Ends.IsRegularUpTo

/-- **The volumes of balls** in a space of regular solutions, if all of these have transforms with
constants at most `C` in the estimates. -/
theorem volume_ball_le [BoundarylessManifold I M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {d : ℤ} {k : ℕ} (hW : W.IsRegularUpTo P d)
    (hk : k ≤ d) (hE : finrank ℝ E = 4) {x : ∀ k, (N k).CriticalClass} {C : ℝ≥0}
    (hC : ∀ z : P.problem.SolutionSpace (W.ofDimension P.problem x k), ∃ g ∈ F.gaugeGroup,
      P.IsSliceBound (F.gaugeTransform g z.field) C ∧
        P.HasDualBound (F.gaugeTransform g z.field) univ C)
    (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x k))) :
    P.problem.volume (W.ofDimension P.problem x k) k {p | edist p q < ballRadius C} ≤
      ballVolume C k := by
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  have hreg (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) :
      P.IsRegularPoint k z.field := hW.isRegularPoint hk z
  obtain ⟨D, hD⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨S, hS, hs⟩ := hW.exists_hasSlices
  have hμ := Perturbation.exists_forall_measure_ball_le hreg (F.imaginaryForms.isEmbedded hD) hS
    (hs x k hk) (hW.isVolume_volume hk).2
  exact Problem.SolutionSpace.measure_ball_le
    (p := fun A => P.IsSliceBound A C ∧ P.HasDualBound A univ C) (fun A hA => ⟨C, hA.1.norm_le⟩)
    (fun z hz => hz.1.measure_le (fun z =>
      Perturbation.isSolution_of_problem z.isSolution) W hE hμ hz.2 (hreg z)) z (hC z)

/-- **One bound for the volumes of balls** in the spaces of solutions of one small dimension. -/
theorem exists_volume_ball_le [I.Boundaryless] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ]
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {d : ℤ} {k : ℕ} (hW : W.IsRegularUpTo P d)
    (hk : k ≤ d) (hk' : k ≤ 7) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ V < ⊤, ∀ (x : ∀ k, (N k).CriticalClass)
      (q : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace (W.ofDimension P.problem x k))),
        P.problem.volume (W.ofDimension P.problem x k) k {p | edist p q < ρ} ≤ V := by
  have hK := (hW.mono hk).hasRegularLimits hE hE' hM (by exact_mod_cast hk')
  obtain ⟨R, hR⟩ := hW.isCylindrical.isAdapted
  obtain ⟨C, hC⟩ := hK.exists_isSliceBound hR (fun k => (hW.isMorse k).isRegular)
    fun k => (hW.isMorse k).connectedSpace
  exact ⟨ballRadius C, ballRadius_pos C, ballVolume C k, ballVolume_lt_top C k, fun x q =>
    hW.volume_ball_le hk hE (fun z => hC _ ⟨x, z.2⟩) q⟩

end QuaternionBundle.Ends.IsRegularUpTo

end FurtherProofs.InstantonKnot
