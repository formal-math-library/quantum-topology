/-
Flows modulo eight of pairs of forms acting on matrices.
-/
import Canon.Lemmas.Gauge.SeifertFlow.MatrixPair
import Canon.Lemmas.Gauge.TwistedSignature.Family

/-!
# The flow of a connection through the right factor

For a left coefficient `a` the defect of a right coefficient `b` is the flow from `(0, b)` to
`(a, b)`. It changes along a segment of `b` by the difference of two flows and does not change
under gauge transformations of `b`, so it can be carried along chains of segments joined by gauge
transformations. For `a` with values in the quaternions the flow from zero to `(a, a)` is the
defect of `a` modulo eight; near the two ends only the trivial and the adjoint part remain.

## Main results

* `Gauge.matrixDefect_sub`, `Gauge.matrixDefect_eq_of_isMatrixGauge`: the chain rule.
* `Gauge.eight_dvd_flow_sub_matrixDefect`: the defect computes the flow modulo eight.
* `Gauge.eight_dvd_matrixDefect_sub_ends`: the contributions of the two ends.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {o : Manifold.Orientation I M} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The values of the form are imaginary multiples of the identity. -/
def IsScalarForm (b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ x v, ∃ z : ℝ, b x v = ((z : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- The values of the form are fixed by the conjugation of the quaternions. -/
def IsQuaternionicForm (a : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    Prop :=
  ∀ x v, quaternionConj (a x v) = a x v

omit [FiniteDimensional ℝ E] in
/-- Multiplication by a matrix from the left commutes with the coefficient if the matrix commutes
with the left factor. -/
theorem matrixPairForm_mulLeft (a b : skewHermitianForms I M) {c : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x v, a.1 x v * c = c * a.1 x v) (x : M) (v : Fin 1 → TangentSpace I x)
    (w : MatrixValues) :
    (matrixPair I M (a, b)).1 x v (matrixMulLeft c w) =
      matrixMulLeft c ((matrixPair I M (a, b)).1 x v w) :=
  valueMatrix.injective <| by
    change valueMatrix (matrixPairForm a.1 b.1 x v _) =
      valueMatrix (matrixMulLeft c (matrixPairForm a.1 b.1 x v w))
    simp only [valueMatrix_matrixPairForm, valueMatrix_mulLeft, mul_sub, mul_assoc]
    rw [← mul_assoc (a.1 x v), h, mul_assoc]

omit [FiniteDimensional ℝ E] in
/-- Multiplication by a matrix from the right commutes with the coefficient if the matrix commutes
with the right factor. -/
theorem matrixPairForm_mulRight (a b : skewHermitianForms I M) {c : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x v, b.1 x v * c = c * b.1 x v) (x : M) (v : Fin 1 → TangentSpace I x)
    (w : MatrixValues) :
    (matrixPair I M (a, b)).1 x v (matrixMulRight c w) =
      matrixMulRight c ((matrixPair I M (a, b)).1 x v w) :=
  valueMatrix.injective <| by
    change valueMatrix (matrixPairForm a.1 b.1 x v _) =
      valueMatrix (matrixMulRight c (matrixPairForm a.1 b.1 x v w))
    simp only [valueMatrix_matrixPairForm, valueMatrix_mulRight, sub_mul, mul_assoc]
    rw [h]

omit [FiniteDimensional ℝ E] in
/-- The conjugation commutes with coefficients of quaternionic forms. -/
theorem matrixPairForm_conjValues {a b : skewHermitianForms I M} (ha : IsQuaternionicForm a.1)
    (hb : IsQuaternionicForm b.1) (x : M) (v : Fin 1 → TangentSpace I x) (w : MatrixValues) :
    (matrixPair I M (a, b)).1 x v (conjValues w) =
      conjValues ((matrixPair I M (a, b)).1 x v w) :=
  valueMatrix.injective <| by
    change valueMatrix (matrixPairForm a.1 b.1 x v _) =
      valueMatrix (conjValues (matrixPairForm a.1 b.1 x v w))
    simp only [valueMatrix_matrixPairForm, valueMatrix_conjValues]
    conv_lhs => rw [← ha x v, ← hb x v]
    simp only [← quaternionConj_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj] <;> ring

/-- The two quaternion units used below. -/
theorem exists_quaternion_matrix_units :
    ∃ j k : Matrix (Fin 2) (Fin 2) ℂ, j * j = -1 ∧ k * k = -1 ∧ j * k = -(k * j) ∧
      quaternionConj j = j ∧ quaternionConj k = k := by
  refine ⟨!![Complex.I, 0; 0, -Complex.I], !![0, 1; -1, 0], ?_, ?_, ?_, ?_, ?_⟩ <;> ext i l <;>
    fin_cases i <;> fin_cases l <;> simp [quaternionConj]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A scalar form commutes with every matrix. -/
theorem IsScalarForm.commute
    {b : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hb : IsScalarForm b) (c : Matrix (Fin 2) (Fin 2) ℂ) (x : M)
    (v : Fin 1 → TangentSpace I x) : b x v * c = c * b x v := by
  obtain ⟨z, hz⟩ := hb x v
  simp [hz]

variable (R : RegularRealisation MatrixValues g o S)

/-- The defect of the right factor: the flow from `(0, b)` to `(a, b)`. -/
def matrixDefect (a b : skewHermitianForms I M) : ℤ :=
  R.family.flow (matrixPair I M (0, b)) (matrixPair I M (a, b))

/-- The defect changes along a segment by the difference of the flows with and without `a`. -/
theorem matrixDefect_sub (a b b' : skewHermitianForms I M) :
    matrixDefect R a b' - matrixDefect R a b =
      R.family.flow (matrixPair I M (a, b)) (matrixPair I M (a, b')) -
        R.family.flow (matrixPair I M (0, b)) (matrixPair I M (0, b')) := by
  have h1 := R.family.flow_add_flow (matrixPair I M (0, b)) (matrixPair I M (0, b'))
    (matrixPair I M (a, b'))
  have h2 := R.family.flow_add_flow (matrixPair I M (0, b)) (matrixPair I M (a, b))
    (matrixPair I M (a, b'))
  simp only [matrixDefect]
  linarith

/-- Gauge transformations of the right factor keep the flows. -/
theorem flow_matrixPair_gauge_right {u w : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ w)
    (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1) {a b b' c d d' : skewHermitianForms I M}
    (hb : IsMatrixGauge u w b.1 b'.1) (hd : IsMatrixGauge u w d.1 d'.1) :
    R.family.flow (matrixPair I M (a, b')) (matrixPair I M (c, d')) =
      R.family.flow (matrixPair I M (a, b)) (matrixPair I M (c, d)) :=
  R.flow_eq_of_turns (fun x => matrixMulRight (w x)) (fun x => matrixMulRight (u x))
    (matrixMulRight.contMDiff.comp hw) (matrixMulRight.contMDiff.comp hu)
    (fun x q => valueMatrix.injective <| by simp [mul_assoc, hwu])
    (fun x q => valueMatrix.injective <| by simp [mul_assoc, huw]) _ _ _ _
    (by rw [coe_matrixPair, coe_matrixPair]; exact turns_matrixMul_right hw hwu hb)
    (by rw [coe_matrixPair, coe_matrixPair]; exact turns_matrixMul_right hw hwu hd)

/-- The defect does not see gauge transformations of the right factor. -/
theorem matrixDefect_eq_of_isMatrixGauge {u w : M → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ u)
    (hw : ContMDiff I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ w)
    (huw : ∀ x, u x * w x = 1) (hwu : ∀ x, w x * u x = 1) (a : skewHermitianForms I M)
    {b b' : skewHermitianForms I M} (hb : IsMatrixGauge u w b.1 b'.1) :
    matrixDefect R a b' = matrixDefect R a b :=
  flow_matrixPair_gauge_right R hu hw huw hwu hb hb

/-- The adjoint exchanges the two factors. -/
theorem flow_matrixPair_swap (a b c d : skewHermitianForms I M) :
    R.family.flow (matrixPair I M (b, a)) (matrixPair I M (d, c)) =
      R.family.flow (matrixPair I M (a, b)) (matrixPair I M (c, d)) :=
  R.flow_eq_of_turns (fun _ => adjointValues) (fun _ => adjointValues)
    contMDiff_const contMDiff_const (fun _ q => valueMatrix.injective <| by simp)
    (fun _ q => valueMatrix.injective <| by simp) _ _ _ _
    (by rw [coe_matrixPair, coe_matrixPair]; exact turns_adjointValues a.2.2 b.2.2)
    (by rw [coe_matrixPair, coe_matrixPair]; exact turns_adjointValues c.2.2 d.2.2)

/-- The conjugation fixes quaternionic left factors and negates scalar right factors. -/
theorem flow_matrixPair_neg_right {a c b d : skewHermitianForms I M} (ha : IsQuaternionicForm a.1)
    (hc : IsQuaternionicForm c.1) (hb : IsScalarForm b.1) (hd : IsScalarForm d.1) :
    R.family.flow (matrixPair I M (a, -b)) (matrixPair I M (c, -d)) =
      R.family.flow (matrixPair I M (a, b)) (matrixPair I M (c, d)) := by
  have hneg : ∀ {f : skewHermitianForms I M}, IsScalarForm f.1 → ∀ x v,
      (-f).1 x v = quaternionConj (f.1 x v) := fun {f} hf x v => by
    obtain ⟨z, hz⟩ := hf x v
    change -(f.1 x v) = _
    rw [hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj]
  exact R.flow_eq_of_turns (fun _ => conjValues) (fun _ => conjValues)
    contMDiff_const contMDiff_const (fun _ => conjValues_conjValues)
    (fun _ => conjValues_conjValues) _ _ _ _
    (by rw [coe_matrixPair, coe_matrixPair];
        exact turns_conjValues (fun x v => (ha x v).symm) (hneg hb))
    (by rw [coe_matrixPair, coe_matrixPair];
        exact turns_conjValues (fun x v => (hc x v).symm) (hneg hd))

/-- With scalar right factors four divides the flow. -/
theorem four_dvd_flow_of_isScalarForm {a b c d : skewHermitianForms I M} (hb : IsScalarForm b.1)
    (hd : IsScalarForm d.1) :
    (4 : ℤ) ∣ R.family.flow (matrixPair I M (a, b)) (matrixPair I M (c, d)) := by
  obtain ⟨j, k, hj, hk, hjk, -, -⟩ := exists_quaternion_matrix_units
  refine (R.flow_eq_iff.mp rfl).four_dvd (matrixMulRight j) (matrixMulRight k) ?_ ?_ ?_
    (matrixPairForm_mulRight a b fun x v => hb.commute j x v)
    (matrixPairForm_mulRight c d fun x v => hd.commute j x v)
    (matrixPairForm_mulRight a b fun x v => hb.commute k x v)
    (matrixPairForm_mulRight c d fun x v => hd.commute k x v) <;>
    intro w <;> apply valueMatrix.injective <;> simp [mul_assoc, hj, hk, hjk]

/-- Between scalar right factors alone eight divides the flow. -/
theorem eight_dvd_flow_of_isScalarForm {b d : skewHermitianForms I M} (hb : IsScalarForm b.1)
    (hd : IsScalarForm d.1) :
    (8 : ℤ) ∣ R.family.flow (matrixPair I M (0, b)) (matrixPair I M (0, d)) := by
  obtain ⟨j, k, hj, hk, hjk, -, -⟩ := exists_quaternion_matrix_units
  obtain ⟨p, q, hp, hq, hqp⟩ : ∃ p q : Matrix (Fin 2) (Fin 2) ℂ,
      p * p = 1 ∧ q * q = -1 ∧ q * p = -(p * q) := by
    refine ⟨!![1, 0; 0, -1], !![0, 1; -1, 0], ?_, ?_, ?_⟩ <;> ext i l <;> fin_cases i <;>
      fin_cases l <;> simp
  have hcomm : ∀ f : skewHermitianForms I M, IsScalarForm f.1 → ∀ T ∈
      [matrixMulRight j, matrixMulRight k, matrixMulLeft p, matrixMulLeft q], ∀ x v w,
      (matrixPair I M (0, f)).1 x v (T w) = T ((matrixPair I M (0, f)).1 x v w) := by
    intro f hf T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [matrixPairForm_mulRight 0 f fun x v => hf.commute j x v,
      matrixPairForm_mulRight 0 f fun x v => hf.commute k x v,
      matrixPairForm_mulLeft 0 f fun x v => by simp, matrixPairForm_mulLeft 0 f fun x v => by simp]
  refine (R.flow_eq_iff.mp rfl).eight_dvd (matrixMulRight j) (matrixMulRight k) (matrixMulLeft p)
    (matrixMulLeft q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hcomm b hb) (hcomm d hd) <;>
    intro w <;> apply valueMatrix.injective <;>
    simp [← mul_assoc, hp, hq, hqp] <;> simp [mul_assoc, hj, hk, hjk]

/-- Between quaternionic right factors alone eight divides the flow. -/
theorem eight_dvd_flow_of_isQuaternionicForm {b d : skewHermitianForms I M}
    (hb : IsQuaternionicForm b.1) (hd : IsQuaternionicForm d.1) :
    (8 : ℤ) ∣ R.family.flow (matrixPair I M (0, b)) (matrixPair I M (0, d)) := by
  obtain ⟨j, k, hj, hk, hjk, hjc, hkc⟩ := exists_quaternion_matrix_units
  set i : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • 1 with hi
  have hic : ∀ f : skewHermitianForms I M, ∀ T ∈
      [matrixMulLeft j, matrixMulLeft k, matrixMulLeft i], ∀ x v w,
      (matrixPair I M (0, f)).1 x v (T w) = T ((matrixPair I M (0, f)).1 x v w) := by
    intro f T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl <;> exact matrixPairForm_mulLeft 0 f fun x v => by simp
  have hcomm : ∀ f : skewHermitianForms I M, IsQuaternionicForm f.1 → ∀ T ∈
      [matrixMulLeft j, matrixMulLeft k, conjValues, matrixMulLeft i], ∀ x v w,
      (matrixPair I M (0, f)).1 x v (T w) = T ((matrixPair I M (0, f)).1 x v w) := by
    intro f hf T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    exacts [hic f _ (by simp), hic f _ (by simp),
      matrixPairForm_conjValues (fun x v => by ext a b; fin_cases a <;> fin_cases b <;>
        simp [quaternionConj]) hf, hic f _ (by simp)]
  refine (R.flow_eq_iff.mp rfl).eight_dvd (matrixMulLeft j) (matrixMulLeft k) conjValues
    (matrixMulLeft i) ?_ ?_ ?_ conjValues_conjValues ?_ ?_ ?_ ?_ (hcomm b hb) (hcomm d hd) <;>
    intro w <;> apply valueMatrix.injective <;>
    simp only [valueMatrix_mulLeft, valueMatrix_conjValues, map_neg, quaternionConj_mul, hjc, hkc]
  · rw [← mul_assoc, hj, neg_one_mul]
  · rw [← mul_assoc, hk, neg_one_mul]
  · rw [← mul_assoc, ← mul_assoc, show k * j = -(j * k) by rw [hjk, neg_neg], neg_mul]
  · rw [← mul_assoc, hi]
    simp [smul_smul]
  · rw [hi]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [quaternionConj]

/-- **The defect computes the flow.** For a quaternionic form the flow from zero to `(a, a)` is
the defect of `a` modulo eight. -/
theorem eight_dvd_flow_sub_matrixDefect {a : skewHermitianForms I M}
    (ha : IsQuaternionicForm a.1) :
    (8 : ℤ) ∣ R.family.flow (matrixPair I M (0, 0)) (matrixPair I M (a, a)) -
      matrixDefect R a a := by
  have h0 : IsQuaternionicForm ((0 : skewHermitianForms I M).1) := fun x v => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj]
  have h := R.family.flow_add_flow (matrixPair I M (0, 0)) (matrixPair I M (0, a))
    (matrixPair I M (a, a))
  rw [matrixDefect, ← h, add_sub_cancel_right]
  exact eight_dvd_flow_of_isQuaternionicForm R h0 ha

/-- **The two ends.** Modulo eight the defect of a quaternionic form `a` is the change of the
defect between scalar `s` and `a + s'` plus the flow of the adjoint end and those of two short
segments in the scalar direction. -/
theorem eight_dvd_matrixDefect_sub_ends {a s s' : skewHermitianForms I M}
    (ha : IsQuaternionicForm a.1) (hs : IsScalarForm s.1) (hs' : IsScalarForm s'.1) :
    (8 : ℤ) ∣ matrixDefect R a a -
      (R.family.flow (matrixPair I M (a, a + s')) (matrixPair I M (a, a)) +
        (matrixDefect R a (a + s') - matrixDefect R a s) +
        R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s)) +
        R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s'))) := by
  have h0q : IsQuaternionicForm ((0 : skewHermitianForms I M).1) := fun x v => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionConj]
  have h0s : IsScalarForm ((0 : skewHermitianForms I M).1) := fun x v => ⟨0, by simp⟩
  have e1 := matrixDefect_sub R a 0 s
  have e2 := matrixDefect_sub R a (a + s') a
  have e3 : R.family.flow (matrixPair I M (0, a + s')) (matrixPair I M (0, a)) =
      -R.family.flow (matrixPair I M (a, 0)) (matrixPair I M (a, s')) := by
    have e : matrixPair I M (a + s', 0) = matrixPair I M (a, -s') := Subtype.ext <| by
      funext x
      ext1 v
      refine ContinuousLinearMap.ext fun w => valueMatrix.injective ?_
      change valueMatrix (matrixPairForm _ _ x v w) = valueMatrix (matrixPairForm _ _ x v w)
      simp only [valueMatrix_matrixPairForm]
      change (a.1 x v + s'.1 x v) * valueMatrix w - valueMatrix w * 0 =
        a.1 x v * valueMatrix w - valueMatrix w * (-(s'.1 x v))
      rw [add_mul, mul_zero, sub_zero, mul_neg, sub_neg_eq_add, hs'.commute]
    rw [← flow_matrixPair_swap, e,
      ← R.family.flow_symm (matrixPair I M (a, 0)) (matrixPair I M (a, s')),
      ← flow_matrixPair_neg_right R ha ha hs' h0s, neg_zero]
  have e4 : (8 : ℤ) ∣ matrixDefect R a 0 := by
    rw [matrixDefect, ← flow_matrixPair_swap]
    exact eight_dvd_flow_of_isQuaternionicForm R h0q ha
  have e5 := eight_dvd_flow_of_isScalarForm R h0s hs
  omega

/-- With equal scalar forms at both ends their short segments cancel modulo eight. -/
theorem eight_dvd_matrixDefect_sub_ends_self {a s : skewHermitianForms I M}
    (ha : IsQuaternionicForm a.1) (hs : IsScalarForm s.1) :
    (8 : ℤ) ∣ matrixDefect R a a -
      (R.family.flow (matrixPair I M (a, a + s)) (matrixPair I M (a, a)) +
        (matrixDefect R a (a + s) - matrixDefect R a s)) := by
  have h := eight_dvd_matrixDefect_sub_ends R ha hs hs
  have h4 := four_dvd_flow_of_isScalarForm R (a := a) (c := a)
    (b := (0 : skewHermitianForms I M)) (d := s) (fun x v => ⟨0, by simp⟩) hs
  omega

end Gauge

end
