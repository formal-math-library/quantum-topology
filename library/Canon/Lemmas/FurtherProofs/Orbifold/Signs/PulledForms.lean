/-
Two-forms on four-orbifolds which are pulled back.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingForms

/-!
# Pull-backs of orienting two-forms

The pull-back of an orienting two-form along a map which keeps the orientation is an orienting
two-form.  It does not depend on the lifts of the map, and its self-dual part has no zeros.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsOrientingFormAt T a x`: orienting two-forms near `x`.

## Main results

* `FurtherProofs.Orbifold.selfDual_ne_zero`: the self-dual part in another frame.
* `FurtherProofs.Orbifold.exists_isSmoothAt_pullBack`: the pull-back of a tensor.
* `FurtherProofs.Orbifold.IsPulledBackAt.exists_eq_smul`: pull-backs are unique up to positive
  factors.
* `FurtherProofs.Orbifold.IsPulledBackAt.trans`: pull-backs along composites.
* `FurtherProofs.Orbifold.MetricFrame.IsPositive.exists_isPulledBackAt`,
  `FurtherProofs.Orbifold.MetricFrame.IsPositive.exists_isOrientingFormAt`: **the pull-back** of
  an orienting two-form, and of one over an open part.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (trivial)
open MetricFrame (read_tensor tensor)

section Matrices

variable {A B : Matrix (Fin 4) (Fin 4) ℝ}

/-- The square of a two-form in another frame. -/
theorem pfaffian_mul_mul_transpose (hA : Aᵀ = -A) : let C := B * A * Bᵀ
    C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2 =
      B.det * (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) := by
  have h (i j) : A i j = -A j i := by simpa using congrFun (congrFun hA j) i
  have h0 (i) : A i i = 0 := by linarith [h i i]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, h0, h 1 0, h 2 0, h 3 0,
    h 2 1, h 3 1, h 3 2, Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three,
    Matrix.submatrix_apply]
  simp [Fin.succAbove]
  ring

/-- **The self-dual part** of a two-form whose square is not negative, in another frame. -/
theorem selfDual_ne_zero (hA : Aᵀ = -A) (h : 0 ≤ A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2)
    (h0 : A ≠ 0) (hB : 0 < B.det) : selfDual (B * A * Bᵀ) ≠ 0 := fun h1 => h0 <| by
  have h2 := pfaffian_mul_mul_transpose (B := B) hA
  have hC : (B * A * Bᵀ)ᵀ = -(B * A * Bᵀ) := by
    simp [Matrix.transpose_mul, hA, Matrix.mul_assoc]
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 hB.ne'.isUnit
  rw [← hu.mul_right_eq_zero, ← ((Matrix.isUnit_transpose B).2 hu).mul_left_eq_zero]
  simp only at h2
  generalize B * A * Bᵀ = C at *
  have h3 (i j) : C i j = -C j i := by simpa using congrFun (congrFun hC j) i
  have e0 : C 0 1 + C 2 3 = 0 := congrFun h1 0
  have e1 : C 0 2 + C 3 1 = 0 := congrFun h1 1
  have e2 : C 0 3 + C 1 2 = 0 := congrFun h1 2
  have h4 : 0 ≤ C 0 1 * C 2 3 - C 0 2 * C 1 3 + C 0 3 * C 1 2 := h2 ▸ mul_nonneg hB.le h
  rw [eq_neg_of_add_eq_zero_right e0, eq_neg_of_add_eq_zero_right e2, h3 1 3,
    eq_neg_of_add_eq_zero_right e1] at h4
  have f1 : C 0 1 = 0 := by nlinarith [sq_nonneg (C 0 1), sq_nonneg (C 0 2), sq_nonneg (C 0 3)]
  have f2 : C 0 2 = 0 := by nlinarith [sq_nonneg (C 0 1), sq_nonneg (C 0 2), sq_nonneg (C 0 3)]
  have f3 : C 0 3 = 0 := by nlinarith [sq_nonneg (C 0 1), sq_nonneg (C 0 2), sq_nonneg (C 0 3)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith [h3 0 0, h3 1 1, h3 2 2, h3 3 3, h3 1 0,
    h3 2 0, h3 3 0, h3 2 1, h3 3 1, h3 3 2]

end Matrices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X'']

section Pull

variable {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {j : OpenPartialHomeomorph X' X} {x : X'} {a : X → Matrix (Fin n) (Fin n) ℝ}
  {e e' : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {y : Cover I' X'}

/-- Smooth fields of matrices in a gauge. -/
private theorem isSmoothAt_tensor_iff {k : T.cover.Index} {y : Cover I X}
    (hk : y ∈ T.cover.source k) {Q : Cover I X → Matrix (Fin n) (Fin n) ℝ} :
    (trivial T ℝ).forms.forms.cover.IsSmoothAt (fun y => tensor (Q y)) y ↔
      ∀ i l, ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y => (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) i l) y := by
  rw [InstantonKnot.MetricBundle.isSmoothAt_iff hk]
  have h1 : (trivial T ℝ).forms.forms.cover.read k (fun y => tensor (Q y)) =
      fun y => tensor (T.cover.turn k y * Q y * (T.cover.turn k y)ᵀ) := funext (read_tensor k Q)
  rw [h1]
  refine ⟨fun h i l => ?_, fun h => ?_⟩
  · exact (PiLp.proj 2 (fun _ : Fin n => ℝ) l : _ →L[ℝ] ℝ).contMDiff.contMDiffAt.comp y
      ((PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i : _ →L[ℝ] _).contMDiff
        |>.contMDiffAt.comp y h)
  · exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y (contMDiffAt_pi_space.2
      fun i => (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp y
        (contMDiffAt_pi_space.2 (h i)))

/-- The components of the pull-back of a tensor along a lift. -/
def pullMatrix (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (a : X → Matrix (Fin n) (Fin n) ℝ) (e : OpenPartialHomeomorph (Cover I' X') (Cover I X))
    (y : Cover I' X') : Matrix (Fin n) (Fin n) ℝ :=
  T'.cover.derivMatrix T.cover e y * a (proj (e y)) * (T'.cover.derivMatrix T.cover e y)ᵀ

/-- The pull-back of a tensor in gauges. -/
theorem turn_mul_pullMatrix_mul (a : X → Matrix (Fin n) (Fin n) ℝ)
    {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {k : T.cover.Index} (l : T'.cover.Index)
    (hy : y ∈ e.source) (hk : e y ∈ T.cover.source k) :
    T'.cover.turn l y * pullMatrix T' T a e y * (T'.cover.turn l y)ᵀ =
      T'.cover.pushMatrix T.cover e k l (e y) *
        (T.cover.turn k (e y) * a (proj (e y)) * (T.cover.turn k (e y))ᵀ) *
          (T'.cover.pushMatrix T.cover e k l (e y))ᵀ := by
  have h1 := InstantonKnot.MetricFrame.pushMatrix_eq (T' := T'.cover) l hk fun i =>
    (InstantonKnot.push_apply (T'.cover.frame i) hy).trans
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y i)
  rw [e.left_inv hy] at h1
  rw [h1, pullMatrix]
  have h2 := InstantonKnot.transpose_mul_of_mem (T.cover.turn_mem k (e y))
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.cover.turn k (e y))ᵀ (T.cover.turn k (e y)), h2, one_mul,
    ← Matrix.mul_assoc (T.cover.turn k (e y))ᵀ (T.cover.turn k (e y)), h2, one_mul]

/-- The pull-back of a smooth tensor is smooth. -/
private theorem isSmoothAt_pullMatrix (he : IsLift j x e) (hy : y ∈ e.source)
    (ha : (trivial T ℝ).forms.forms.cover.IsSmoothAt (fun z => tensor (a (proj z))) (e y)) :
    (trivial T' ℝ).forms.forms.cover.IsSmoothAt (fun z => tensor (pullMatrix T' T a e z)) y := by
  have hl := T'.cover.mem_source_index y
  have hk := T.cover.mem_source_index (e y)
  set l := T'.cover.index y
  set k := T.cover.index (e y)
  refine (isSmoothAt_tensor_iff hl).2 fun i m => ?_
  have h1 (p q) : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞
      (fun z => (T.cover.turn k (e z) * a (proj (e z)) * (T.cover.turn k (e z))ᵀ) p q) y :=
    ((isSmoothAt_tensor_iff hk).1 ha p q).comp y (he.contMDiffAt hy)
  have h2 (p q) := he.contMDiffAt_pushMatrix (T := T) (T' := T') hy hk hl p q
  have h3 : (fun z => (T'.cover.turn l z * pullMatrix T' T a e z * (T'.cover.turn l z)ᵀ) i m)
      =ᶠ[𝓝 y] fun z => ∑ q, (∑ p, T'.cover.pushMatrix T.cover e k l (e z) i p *
        (T.cover.turn k (e z) * a (proj (e z)) * (T.cover.turn k (e z))ᵀ) p q) *
          T'.cover.pushMatrix T.cover e k l (e z) m q := by
    filter_upwards [(e.isOpen_inter_preimage (T.cover.isOpen_source k)).mem_nhds ⟨hy, hk⟩]
      with z ⟨hz, hzk⟩
    rw [turn_mul_pullMatrix_mul a l hz hzk, Matrix.mul_apply]
    simp only [Matrix.mul_apply (M := T'.cover.pushMatrix T.cover e k l (e z)),
      Matrix.transpose_apply (T'.cover.pushMatrix T.cover e k l (e z))]
  exact (contMDiffAt_finsetSum fun q _ => (contMDiffAt_finsetSum fun p _ =>
    (h2 i p).mul (h1 p q)).mul (h2 m q)).congr_of_eventuallyEq h3

/-- At regular points and at chosen points all lifts give the same pull-back. -/
theorem pullMatrix_eq (he : IsLift j x e) (hy : y ∈ e.source) (hr : y ∈ regular)
    (he' : IsLift j (proj y) e') :
    pullMatrix T' T a e y = pullMatrix T' T a e' (lift (proj y)) := by
  rw [pullMatrix, pullMatrix, he.derivMatrix_eq T' T hy hr he', he.proj_apply hy, he'.apply_lift,
    proj_lift]

/-- At the chosen points all lifts give the same pull-back. -/
private theorem pullMatrix_lift_eq [I'.Boundaryless] (hj : T'.IsPositive T j) (he : IsLift j x e)
    (he' : IsLift j x e') (ha : (trivial T ℝ).forms.forms.IsSmooth fun x => tensor (a x)) :
    pullMatrix T' T a e (lift x) = pullMatrix T' T a e' (lift x) := by
  have hl := T'.cover.mem_source_index (lift x)
  set l := T'.cover.index (lift x)
  set G := (trivial T' ℝ).forms.forms.cover
  have h1 : G.read l (fun z => tensor (pullMatrix T' T a e z)) =ᶠ[𝓝 (lift x)]
      G.read l fun z => tensor (pullMatrix T' T a e' z) := by
    refine eventuallyEq_of_contMDiffAt ((InstantonKnot.MetricBundle.isSmoothAt_iff hl).1
      (isSmoothAt_pullMatrix he he.lift_mem_source
        (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt ha _)))
      ((InstantonKnot.MetricBundle.isSmoothAt_iff hl).1
        (isSmoothAt_pullMatrix he' he'.lift_mem_source
          (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt ha _))) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (e.open_source.mem_nhds he.lift_mem_source),
      mem_nhdsWithin_of_mem_nhds (e'.open_source.mem_nhds he'.lift_mem_source)] with z hr hz hz'
    obtain ⟨d, hd, -⟩ := hj (proj z) (he.proj_mem_source hz)
    exact congrArg (fun Q => G.turn l z (tensor Q))
      ((pullMatrix_eq he hz hr hd).trans (pullMatrix_eq he' hz' hr hd).symm)
  have h2 := (G.turn l (lift x)).injective h1.self_of_nhds
  funext i m
  exact congrArg (fun v : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ => v i m) h2

/-- **The pull-back of a tensor** is smooth where the tensor is smooth. -/
theorem exists_isSmoothAt_pullBack [I'.Boundaryless]
    (hj : ∀ x ∈ j.source, ∃ e : OpenPartialHomeomorph (Cover I' X') (Cover I X), IsLift j x e)
    {U : Set X} (hU : IsOpen U)
    (ha : ∀ x ∈ U, (trivial T ℝ).forms.forms.IsSmoothAt (fun x => tensor (a x)) x) :
    ∃ b : X' → Matrix (Fin n) (Fin n) ℝ, ∀ x ∈ j.source,
      (j x ∈ U → (trivial T' ℝ).forms.forms.IsSmoothAt (fun x => tensor (b x)) x) ∧
        ∃ e, IsLift j x e ∧ let B := T'.cover.derivMatrix T.cover e (lift x)
          b x = B * a (j x) * Bᵀ := by
  classical
  choose e he using fun x : j.source => hj x x.2
  let b (x : X') := if h : x ∈ j.source then pullMatrix T' T a (e ⟨x, h⟩) (lift x) else 0
  have h0 {x : X'} (hx : x ∈ j.source) : b x = pullMatrix T' T a (e ⟨x, hx⟩) (lift x) := dif_pos hx
  have h1 {x : X'} (hx : x ∈ j.source) : (fun x => tensor (b x)) ∘ proj
      =ᶠ[𝓝[insert (lift x) regular] lift x] fun z => tensor (pullMatrix T' T a (e ⟨x, hx⟩) z) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((e ⟨x, hx⟩).open_source.mem_nhds (he _).lift_mem_source)] with z hz hze
    refine congrArg tensor ((h0 ((he _).proj_mem_source hze)).trans ?_)
    obtain rfl | hz := hz
    · simp only [proj_lift]
    · exact (pullMatrix_eq (he ⟨x, hx⟩) hze hz (he ⟨proj z, _⟩)).symm
  have h2 {x : X'} (hx : x ∈ j.source) (hxU : j x ∈ U) :
      (trivial T' ℝ).forms.forms.cover.IsSmoothAt
        (fun z => tensor (pullMatrix T' T a (e ⟨x, hx⟩) z)) (lift x) :=
    isSmoothAt_pullMatrix (he _) (he _).lift_mem_source ((he ⟨x, hx⟩).apply_lift ▸ ha _ hxU)
  refine ⟨b, fun x hx => ⟨fun hxU => ?_, e ⟨x, hx⟩, he ⟨x, hx⟩, (h0 hx).trans ?_⟩⟩
  · refine InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq (h2 hx hxU)
      (MetricBundle.eventuallyEq_of_exists ?_ (h2 hx hxU)
        ((h1 hx).filter_mono (nhdsWithin_mono _ (subset_insert _ _))))
    filter_upwards [(j.isOpen_inter_preimage hU).mem_nhds ⟨hx, hxU⟩] with y hy
    exact ⟨_, h2 hy.1 hy.2, h1 hy.1⟩
  · rw [pullMatrix, (he ⟨x, hx⟩).apply_lift, proj_lift]

end Pull

variable {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4} {T'' : MetricFrame I'' X'' 4}
  {j : OpenPartialHomeomorph X' X} {i : OpenPartialHomeomorph X'' X'}
  {a : X → Matrix (Fin 4) (Fin 4) ℝ}

/-- Near the point `x` the two-form with the components `a` is smooth; at `x` it is not zero, and
its square is not negative. -/
structure MetricFrame.IsOrientingFormAt (T : MetricFrame I X 4) (a : X → Matrix (Fin 4) (Fin 4) ℝ)
    (x : X) : Prop where
  isSmoothAt : (trivial T ℝ).forms.forms.IsSmoothAt
    (fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 (a x i)) x
  transpose_eq : (a x)ᵀ = -a x
  nonneg : 0 ≤ a x 0 1 * a x 2 3 - a x 0 2 * a x 1 3 + a x 0 3 * a x 1 2
  ne_zero : a x ≠ 0

theorem MetricFrame.IsOrientingForm.isOrientingFormAt (ha : T.IsOrientingForm a) (x : X) :
    T.IsOrientingFormAt a x :=
  ⟨ha.isSmooth.isSmoothAt x, ha.transpose_eq x, ha.nonneg x, ha.ne_zero x⟩

theorem MetricFrame.isOrientingForm_iff [I.Boundaryless] :
    T.IsOrientingForm a ↔ ∀ x, T.IsOrientingFormAt a x :=
  ⟨fun h => h.isOrientingFormAt, fun h => ⟨MetricBundle.isSmooth_iff.2 fun x => (h x).isSmoothAt,
    fun x => (h x).transpose_eq, fun x => (h x).nonneg, fun x => (h x).ne_zero⟩⟩

/-- **Orienting two-forms have self-dual parts** without zeros. -/
theorem MetricFrame.IsOrientingForm.selfDual_ne_zero (ha : T.IsOrientingForm a) (x : X) :
    selfDual (a x) ≠ 0 := by
  simpa using Orbifold.selfDual_ne_zero (B := 1) (ha.transpose_eq x) (ha.nonneg x) (ha.ne_zero x)
    (by simp)

namespace IsPulledBackAt

variable {x : X'} {b b' : Matrix (Fin 4) (Fin 4) ℝ}

/-- **Pull-backs are unique** up to positive factors. -/
theorem exists_eq_smul [I'.Boundaryless] (hb : IsPulledBackAt T' T j a x b)
    (hb' : IsPulledBackAt T' T j a x b') (hj : T'.IsPositive T j) (ha : T.IsOrientingForm a) :
    ∃ c > (0 : ℝ), b' = c • b := by
  obtain ⟨e, he, c, hc, h⟩ := hb
  obtain ⟨e', he', c', hc', h'⟩ := hb'
  have h1 := pullMatrix_lift_eq hj he he' ha.isSmooth
  rw [pullMatrix, pullMatrix, he.apply_lift, he'.apply_lift, proj_lift] at h1
  refine ⟨c'⁻¹ * c, mul_pos (inv_pos.2 hc') hc, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ hc'.ne']
  exact h'.trans (h1.symm.trans h.symm)

/-- Self-dual parts of length one are unique. -/
theorem eq_of_norm_eq_one [I'.Boundaryless] (hb : IsPulledBackAt T' T j a x b)
    (hb' : IsPulledBackAt T' T j a x b') (hj : T'.IsPositive T j) (ha : T.IsOrientingForm a)
    {w w' : PiLp 2 fun _ : Fin 3 => ℝ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (h : ∀ i, selfDual b i = w i) (h' : ∀ i, selfDual b' i = w' i) : w = w' := by
  obtain ⟨c, hc, rfl⟩ := hb.exists_eq_smul hb' hj ha
  have h1 : w' = c • w := PiLp.ext fun i => by
    simp [← h, ← h', selfDual, mul_add]
  have h2 := congrArg norm h1
  rw [norm_smul, hw, hw', mul_one, Real.norm_of_nonneg hc.le] at h2
  rw [h1, ← h2, one_smul]

/-- Of the map only the values near the point matter. -/
theorem congr {j' : OpenPartialHomeomorph X' X} (hb : IsPulledBackAt T' T j a x b)
    (hx : x ∈ j'.source) (h : j' =ᶠ[𝓝 x] j) : IsPulledBackAt T' T j' a x b := by
  obtain ⟨e, he, c, hc, h1⟩ := hb
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((j'.open_source.eventually_mem hx).and h)
  refine ⟨_, (he.restr (hUo.preimage continuous_proj) (by rwa [mem_preimage, proj_lift])).congr
    fun y hy => hU _ hy.2, c, hc, ?_⟩
  rw [h.self_of_nhds]
  exact h1

/-- **Pull-backs along composites.** -/
theorem trans {x : X''} {b : X' → Matrix (Fin 4) (Fin 4) ℝ} (hb : IsPulledBackAt T'' T' i b x b')
    (h : IsPulledBackAt T' T j a (i x) (b (i x))) : IsPulledBackAt T'' T (i.trans j) a x b' := by
  obtain ⟨e, he, c, hc, h1⟩ := hb
  obtain ⟨d, hd, c', hc', h2⟩ := h
  refine ⟨_, he.trans hd, c' * c, mul_pos hc' hc, ?_⟩
  have h3 : T''.cover.derivMatrix T.cover (e.trans d) (lift x) =
      T''.cover.derivMatrix T'.cover e (lift x) *
        T'.cover.derivMatrix T.cover d (lift (i x)) := by
    have h4 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T.cover) (T' := T'.cover)
      (T'' := T''.cover) (f := e) (g := d) (x := lift x)
      ((hd.contMDiffAt (he.apply_lift ▸ hd.lift_mem_source)).mdifferentiableAt (by simp))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp))
    rw [he.apply_lift] at h4
    exact h4
  simp only [h3, Matrix.transpose_mul] at h1 h2 ⊢
  rw [mul_smul, h1, ← Matrix.smul_mul, ← Matrix.mul_smul, h2]
  simp only [Matrix.mul_assoc]
  rfl

/-- **Cancelling**: a pull-back along a composite is one along the first map. -/
theorem of_trans [I''.Boundaryless] {x : X''} {b : X' → Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsPulledBackAt T'' T (i.trans j) a x b')
    (hb : IsPulledBackAt T' T j a (i x) (b (i x))) (hx : x ∈ i.source) (hi : T''.IsPositive T' i)
    (hj : T'.IsPositive T j) (ha : T.IsOrientingForm a) : IsPulledBackAt T'' T' i b x b' := by
  obtain ⟨e, he, -⟩ := hi x hx
  obtain ⟨c, hc, rfl⟩ := (IsPulledBackAt.trans ⟨e, he, 1, one_pos, one_smul _ _⟩ hb).exists_eq_smul
    h (hi.trans hj) ha
  exact ⟨e, he, c⁻¹, inv_pos.2 hc, inv_smul_smul₀ hc.ne' _⟩

end IsPulledBackAt

/-- Where frames are carried to frames, the components are the same. -/
theorem MetricFrame.IsIdentification.isPulledBackAt (h : T'.IsIdentification T j) {x : X'}
    (hx : x ∈ j.source) : IsPulledBackAt T' T j a x (a (j x)) := by
  obtain ⟨e, he⟩ := h x hx
  have h1 : T'.cover.derivMatrix T.cover e (lift x) = 1 :=
    T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ i).symm.trans
        ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
          (by simp [Matrix.one_apply]))
  exact ⟨e, he.toIsLift, 1, one_pos, by simp [h1]⟩

/-- **The pull-back** of an orienting two-form over an open part. -/
theorem MetricFrame.IsPositive.exists_isOrientingFormAt [I'.Boundaryless] (hj : T'.IsPositive T j)
    {U : Set X} (hU : IsOpen U) (ha : ∀ x ∈ U, T.IsOrientingFormAt a x) :
    ∃ b, ∀ x ∈ j.source, j x ∈ U →
      T'.IsOrientingFormAt b x ∧ IsPulledBackAt T' T j a x (b x) := by
  obtain ⟨b, hb⟩ := exists_isSmoothAt_pullBack (T' := T')
    (fun x hx => (hj x hx).imp fun _ h => h.1) hU fun x hx => (ha x hx).isSmoothAt
  refine ⟨b, fun x hx hxU => ?_⟩
  obtain ⟨hs, e, he, h1⟩ := hb x hx
  have h2 := hj.det_pos he he.lift_mem_source
  have h3 := ha _ hxU
  refine ⟨⟨hs hxU, ?_, ?_, fun h => ?_⟩, e, he, 1, one_pos, (one_smul _ _).trans h1⟩
  · simp [h1, Matrix.transpose_mul, h3.transpose_eq, Matrix.mul_assoc]
  · rw [h1]
    exact (mul_nonneg h2.le h3.nonneg).trans_eq (pfaffian_mul_mul_transpose h3.transpose_eq).symm
  · refine selfDual_ne_zero h3.transpose_eq h3.nonneg h3.ne_zero h2 ?_
    rw [← h1, h]
    exact funext fun _ => add_zero _

/-- **The pull-back** of an orienting two-form is one. -/
theorem MetricFrame.IsPositive.exists_isPulledBackAt [I'.Boundaryless] (hj : T'.IsPositive T j)
    (hs : j.source = univ) (ha : T.IsOrientingForm a) :
    ∃ b, T'.IsOrientingForm b ∧ ∀ x, IsPulledBackAt T' T j a x (b x) := by
  obtain ⟨b, hb⟩ := hj.exists_isOrientingFormAt isOpen_univ fun x _ => ha.isOrientingFormAt x
  have h (x : X') := hb x (hs ▸ mem_univ x) (mem_univ _)
  exact ⟨b, isOrientingForm_iff.2 fun x => (h x).1, fun x => (h x).2⟩

end FurtherProofs.Orbifold
