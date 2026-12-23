/-
The linearised equation of anti-self-duality without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Solutions
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.TestForms

/-!
# The linearised equation without finitely many points

The equation of anti-self-duality only depends on the conformal class of the metric.  Its left side
on a four-orbifold without finitely many points is that with the points up to a field of linear
maps.  So the self-dual parts of the linearised equations correspond for smooth one-forms which
vanish near the points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.equation_eq`: **the equation**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.linearization_eq`: **the
  linearised equation**.
-/

open scoped Manifold Quaternion Topology Matrix
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace valueTurn selfDual selfDualTurn rotated)
open FurtherProofs.InstantonKnot (ImaginaryForm formMap formMap_apply_eq formMap_formMap
  formMap_one_id toForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

/-- The self-dual part of a value. -/
private theorem formMap_valueTurn_succ (R : Matrix (Fin 4) (Fin 4) ℝ) (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : FormSpace) (i : Fin 3) : formMap (valueTurn R) (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b i.succ =
      U (∑ k, selfDualTurn R i k • b k.succ) := by
  refine (formMap_apply_eq _ _ b _).trans (congrArg U ?_)
  rw [Fin.sum_univ_succ]
  exact (congrArg (· + _) (zero_smul ℝ (b 0))).trans (zero_add _)

private theorem formMap_valueTurn_zero (R : Matrix (Fin 4) (Fin 4) ℝ) (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (b : FormSpace) : formMap (valueTurn R) (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b 0 = U (b 0) := by
  simp [formMap_apply_eq, valueTurn, Pi.single_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type*}
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

omit [I.Boundaryless] in
/-- The derivative of the self-dual part of a value. -/
private theorem hasDerivAt_value (y : M') {e : ℝ → FormSpace} {a : FormSpace}
    (h : ∀ i : Fin 3, HasDerivAt (fun s => e s i.succ) (a i.succ) 0) (i : Fin 3) :
    HasDerivAt (fun s => p.value y (e s) i.succ) (p.value y a i.succ) 0 := by
  have h1 (b : FormSpace) : p.value y b i.succ = p.factor y ^ 2 • (p.turn y).symm
      (∑ k, selfDualTurn ((p.factor y)⁻¹ • p.matrix y) i k • b k.succ) :=
    congrArg (p.factor y ^ 2 • ·) (formMap_valueTurn_succ _ (p.turn y).symm b i)
  simp only [h1]
  have h2 : HasDerivAt (fun s => ∑ k, selfDualTurn ((p.factor y)⁻¹ • p.matrix y) i k •
      e s k.succ) _ 0 := HasDerivAt.fun_sum fun k _ => (h k).fun_const_smul _
  exact (((p.turn y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0 h2).fun_const_smul _

/-- The self-dual parts of the values correspond. -/
theorem value_succ_eq_zero_iff (y : M') (b : FormSpace) :
    (∀ i : Fin 3, p.value y b i.succ = 0) ↔ ∀ i : Fin 3, b i.succ = 0 := by
  have h0 (R : Matrix (Fin 4) (Fin 4) ℝ) (U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) {b : FormSpace}
      (hb : ∀ i : Fin 3, b i.succ = 0) (i : Fin 3) :
      formMap (valueTurn R) (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) b i.succ = 0 := by
    simp [formMap_valueTurn_succ, hb]
  set R := (p.factor y)⁻¹ • p.matrix y
  have hR : valueTurn R⁻¹ * valueTurn R = 1 :=
    mul_eq_one_comm.1 (valueTurn_mul_valueTurn_inv (p.smul_matrix_mem y))
  refine ⟨fun h => ?_, fun h i => ?_⟩
  · have h1 := h0 R⁻¹ (p.turn y) (b := formMap (valueTurn R) (p.turn y).symm b) fun i =>
      (smul_eq_zero.1 (h i)).resolve_left (pow_pos (p.factor_pos y) 2).ne'
    rw [formMap_formMap, hR] at h1
    refine fun i => (congrArg (fun a : FormSpace => a i.succ) ?_).trans (h1 i)
    refine (DFunLike.congr_fun formMap_one_id b).symm.trans (congrArg (fun L => formMap 1 L b) ?_)
    ext1 a
    simp
  · exact (congrArg (p.factor y ^ 2 • ·) (h0 _ (p.turn y).symm h i)).trans (smul_zero _)

/-- **The self-dual curvature without the points.** -/
theorem selfDualCurvature_pull {A : M → FormSpace} (hA : F.IsConnection A) (i : Fin 3) (y : M') :
    F'.selfDualCurvature (p.pull A) i y = p.factor y ^ 2 • (p.turn y).symm
      (∑ k, selfDualTurn ((p.factor y)⁻¹ • p.matrix y) i k • F.selfDualCurvature A k (j y)) := by
  set R := (p.factor y)⁻¹ • p.matrix y
  have h1 (a b k l : Fin 4) :
      p.matrix y a k * p.matrix y b l = p.factor y ^ 2 * (R a k * R b l) := by
    have h1 := (p.factor_pos y).ne'
    simp only [R, Matrix.smul_apply, smul_eq_mul]
    field_simp
  have h2 (a b : Fin 4) : F'.curvature (p.pull A) a b y = p.factor y ^ 2 •
      (p.turn y).symm (rotated R (fun a b => F.curvature A a b (j y)) a b) := by
    rw [p.curvature_pull hA, ← map_smul, rotated]
    simp only [h1, Finset.smul_sum, smul_smul]
  refine (congrArg₂ (· + ·) (h2 _ _) (h2 _ _)).trans ?_
  rw [← smul_add, ← map_add]
  exact congrArg (fun v => p.factor y ^ 2 • (p.turn y).symm v) (PropertyP.selfDual_rotated_eq
    (p.smul_matrix_mem y) (fun a b => F.curvature_swap A a b (j y)) i)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  {P' : Family F' Λ} {p}

/-- **The equation without the points.** -/
theorem IsPulled.equation_eq (hP : p.IsPulled P' P) {C : Λ → (M → FormSpace) → Φ}
    {C' : Λ → (M' → FormSpace) → Φ} (l : Λ) {A : M → FormSpace} (hA : F.IsConnection A) (y : M') :
    (P'.problem C').equation (l, p.pull A) y =
      p.value y ((P.problem C).equation (l, A) (j y)) := by
  have hA' := p.isConnection_pull hA
  have ht : P'.term l (p.pull A) y = P.term l A (j y) :=
    hP.term_eq l hA hA' (fun _ => p.pull_eq) y
  by_cases hy : j y ∈ K
  · have h1 : (P'.problem C').equation (l, p.pull A) y =
        WithLp.toLp 2 (Fin.cons 0 fun i => F'.selfDualCurvature (p.pull A) i y) := by
      refine (congrArg₂ (· + ·) ?_ (ht.trans (hP.term_eq_zero l A hy))).trans (add_zero _)
      refine congrArg (fun v : Fin 3 → ℍ[ℝ] => (WithLp.toLp 2 (Fin.cons 0 v) : FormSpace))
        (funext fun i => ?_)
      exact QuaternionBundle.selfDualCurvature_components (hA'.1.isSmoothAt y)
        ((hP.metric_eq l y).trans (hP.metric_eq_one l hy)) i
    have h2 : (P.problem C).equation (l, A) (j y) =
        WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i (j y)) := by
      refine (congrArg₂ (· + ·) ?_ (hP.term_eq_zero l A hy)).trans (add_zero _)
      refine congrArg (fun v : Fin 3 → ℍ[ℝ] => (WithLp.toLp 2 (Fin.cons 0 v) : FormSpace))
        (funext fun i => ?_)
      exact QuaternionBundle.selfDualCurvature_components (hA.1.isSmoothAt _)
        (hP.metric_eq_one l hy) i
    rw [h1, h2]
    refine PiLp.ext (Fin.cases ?_ fun i => ?_)
    · exact ((congrArg (p.factor y ^ 2 • ·) (formMap_valueTurn_zero _ (p.turn y).symm
        (WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i (j y))))).trans
          ((congrArg (p.factor y ^ 2 • ·) (p.turn y).symm.map_zero).trans (smul_zero _))).symm
    · exact (p.selfDualCurvature_pull hA i y).trans (congrArg (p.factor y ^ 2 • ·)
        (formMap_valueTurn_succ ((p.factor y)⁻¹ • p.matrix y) (p.turn y).symm
          (WithLp.toLp 2 (Fin.cons 0 fun i => F.selfDualCurvature A i (j y))) i).symm)
  · obtain ⟨h1, h2, -⟩ := p.eq_of_notMem hy
    have h3 : p.factor y = 1 := by
      have h4 := p.matrix_mul_transpose y
      rw [h2, Matrix.transpose_one, mul_one] at h4
      have h5 := congrFun (congrFun h4 0) 0
      simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h5
      exact (pow_eq_one_iff_of_nonneg (p.factor_pos y).le two_ne_zero).1 h5.symm
    have h4 (v : FormSpace) : p.value y v = v := by
      change p.factor y ^ 2 •
        formMap (valueTurn ((p.factor y)⁻¹ • p.matrix y)) (p.turn y).symm v = v
      rw [h1, h2, h3, inv_one, one_smul ℝ (1 : Matrix (Fin 4) (Fin 4) ℝ), one_pow, one_smul,
        InstantonKnot.valueTurn_one]
      exact DFunLike.congr_fun formMap_one_id v
    have h5 (a b : Fin 4) : F'.curvature (p.pull A) a b y = F.curvature A a b (j y) := by
      rw [p.curvature_pull hA, h1, h2]
      exact congrFun (congrFun (PropertyP.rotated_one fun a b => F.curvature A a b (j y)) a) b
    have h6 (a b : Fin 4) : (F'.stretch (P'.metric l)).curvature
        ((P'.metric l).components (p.pull A)) a b y =
          (F.stretch (P.metric l)).curvature ((P.metric l).components A) a b (j y) := by
      rw [F'.curvature_stretch _ (hA'.1.isSmoothAt y), F.curvature_stretch _ (hA.1.isSmoothAt _),
        hP.metric_eq]
      simp only [h5]
    rw [h4]
    refine congrArg₂ (· + ·) (congrArg (fun v : Fin 3 → ℍ[ℝ] =>
      (WithLp.toLp 2 (Fin.cons 0 v) : FormSpace)) (funext fun i => ?_)) ht
    exact congrArg₂ (· + ·) (h6 _ _) (h6 _ _)

variable [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The derivative of the self-dual part of the equation. -/
private theorem hasDerivAt_equation {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {P : Family F Λ} {C : Λ → (M → FormSpace) → Φ} {z : Λ × (M → FormSpace)}
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem C).IsLinearization z L) (l : Λ) {G : F.imaginaryForms.jets}
    {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet G.1 w) :
    ∀ᵐ x ∂T.volume, ∀ i : Fin 3, HasDerivAt (fun s : ℝ =>
      (P.problem C).equation (z.1 + s • l, fun x => z.2 x + s • toForm (w x)) x i.succ)
        (toForm ((L (l, G)).1 x) i.succ) 0 := by
  filter_upwards [(hL l G w hw).1] with x hx i
  exact ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ : FormSpace →L[ℝ] ℍ[ℝ]).hasFDerivAt
    |>.comp_hasDerivAt 0 hx).congr_of_eventuallyEq (.of_forall fun s => (add_zero _).symm)

/-- **The linearised equation without the points.** -/
theorem IsPulled.linearization_eq [T2Space M] [Finite ι] (hP : p.IsPulled P' P) {f : Λ → Φ} {l : Λ}
    {A : M → FormSpace} (hA : F.IsConnection A)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    {L' : Λ × F'.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T'.volume × Φ}
    (hL : (P.problem fun l _ => f l).IsLinearization (l, A) L)
    (hL' : (P'.problem fun l _ => f l).IsLinearization (l, p.pull A) L')
    {G' : F'.imaginaryForms.jets} {G : F.imaginaryForms.jets} (h : p.IsSameJet G' G) (m : Λ) :
    (L' (m, G')).2 = (L (m, G)).2 ∧ ∀ᵐ y ∂T'.volume, ∀ i : Fin 3,
      toForm ((L' (m, G')).1 y) i.succ = p.value y (toForm ((L (m, G)).1 (j y))) i.succ := by
  obtain ⟨w', w, hw', hw, h1⟩ := h
  refine ⟨(hL' m G' w' hw').2.unique (hL m G w hw).2, ?_⟩
  filter_upwards [hasDerivAt_equation hL' m hw', (p.ae_iff fun x => _).2
    (hasDerivAt_equation hL m hw)] with y h2 h3 i
  refine (h2 i).unique ?_
  have h4 (s : ℝ) : (fun y => p.pull A y + s • toForm (w' y)) =
      p.pull fun x => A x + s • toForm (w x) := funext fun y => by
    rw [h1, pull, pull, map_add, map_smul, add_right_comm]
  have h5 (s : ℝ) : F.IsConnection fun x => A x + s • toForm (w x) :=
    ⟨hA.1.add ((isConnection_toForm hw.isSmooth).1.const_smul s), fun x i => by simp [hA.2]⟩
  simp only [h4, hP.equation_eq (C := fun l _ => f l) _ (h5 _)]
  exact p.hasDerivAt_value y h3 i

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
