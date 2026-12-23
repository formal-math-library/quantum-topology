/-
The derivative of a partial homeomorphism of orbifolds in the frames.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Lift

/-!
# The derivative in the frames

The derivative of a partial homeomorphism of orbifolds is given by matrices, in the frames of the
two orbifolds.  At a regular point they do not depend on the lift.  At a singular point they do, up
to the isotropy, but each lift keeps the orientation, or is an isometry, if one does so.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsLift.derivMatrix_eq`: at regular points all lifts have
  the same derivative.
* `FurtherProofs.Orbifold.MetricFrame.IsPositive.det_pos`,
  `FurtherProofs.Orbifold.MetricFrame.IsIsometry.derivMatrix_mem`: all lifts keep the orientation,
  or are isometries.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X} {x : X'}
  {e e₁ : OpenPartialHomeomorph (Cover I' X') (Cover I X)} {y : Cover I' X'}

/-- Lifts which differ by the moves from the chosen points have the same derivative in the
frames. -/
theorem OrbifoldSpace.IsLift.derivMatrix_eq_of_eventuallyEq (T' : MetricFrame I' X' n)
    (T : MetricFrame I X n) (h : OrbifoldSpace.IsLift j x e) (hy : y ∈ e.source)
    (h₁ : OrbifoldSpace.IsLift j (proj y) e₁)
    (h2 : e ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] move (base (e y)) ∘ e₁) :
    T'.cover.derivMatrix T.cover e y = T'.cover.derivMatrix T.cover e₁ (lift (proj y)) := by
  have hm := isMatched_base y
  have hm' : IsMatched (base (e y)) (e₁ (lift (proj y))) := by
    rw [h₁.apply_lift, ← h.proj_apply hy]
    exact isMatched_base (e y)
  have hy' := hy
  rw [← move_base y] at hy'
  suffices h3 : T'.cover.derivMatrix T.cover e (move (base y) (lift (proj y))) =
      T'.cover.derivMatrix T.cover e₁ (lift (proj y)) by rwa [move_base] at h3
  set c := lift (I := I') (proj y)
  set m := move (base y)
  set m' := move (base (e y))
  have hd {a : Move I' X'} {z : Cover I' X'} (hz : z ∈ (move a).source) :
      MDifferentiableAt I' I' (move a) z :=
    ((contMDiffOn_move a).contMDiffAt ((move a).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hd' {a : Move I X} {z : Cover I X} (hz : z ∈ (move a).source) :
      MDifferentiableAt I I (move a) z :=
    ((contMDiffOn_move a).contMDiffAt ((move a).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  refine T.cover.eq_of_sum_smul_frame_eq (x := e (m c)) fun i => ?_
  refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e (m c) i).symm.trans ?_
  have h3 := mfderiv_comp c ((h.contMDiffAt hy').mdifferentiableAt (by simp)) (hd hm.1)
  have h4 := mfderiv_comp c (hd' hm'.1)
    ((h₁.contMDiffAt h₁.lift_mem_source).mdifferentiableAt (by simp))
  rw [← T'.mfderiv_frame i hm]
  refine (congrArg (fun L : E' →L[ℝ] E => L (T'.cover.frame i c))
    (h3.symm.trans (h2.mfderiv_eq.trans h4))).trans ?_
  refine (congrArg (mfderiv I I m' (e₁ c))
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ c i)).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg (_ • ·) ?_)
  refine (T.mfderiv_frame l hm').trans ?_
  exact congrArg (fun z => (T.cover.frame l z : E)) h2.eq_of_nhds.symm

/-- **At regular points all lifts have the same derivative** in the frames. -/
theorem OrbifoldSpace.IsLift.derivMatrix_eq (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (h : OrbifoldSpace.IsLift j x e) (hy : y ∈ e.source) (hr : y ∈ regular)
    (h₁ : OrbifoldSpace.IsLift j (proj y) e₁) :
    T'.cover.derivMatrix T.cover e y = T'.cover.derivMatrix T.cover e₁ (lift (proj y)) :=
  h.derivMatrix_eq_of_eventuallyEq T' T hy h₁ (h.comp_move_eventuallyEq hy hr h₁)

/-- The derivative of a lift is invertible. -/
theorem OrbifoldSpace.IsLift.det_derivMatrix_ne_zero (T' : MetricFrame I' X' n)
    (T : MetricFrame I X n) (h : OrbifoldSpace.IsLift j x e) (hy : y ∈ e.source) :
    (T'.cover.derivMatrix T.cover e y).det ≠ 0 := by
  have hd : e.MDifferentiable I' I := ⟨h.contMDiffOn.mdifferentiableOn (by simp),
    h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have h1 : T'.cover.derivMatrix T.cover e y * T.cover.derivMatrix T'.cover e.symm (e y) = 1 := by
    refine T'.cover.eq_of_sum_smul_frame_eq (x := y) fun i => ?_
    have h2 (m : Fin n) : ∑ l, T.cover.derivMatrix T'.cover e.symm (e y) m l •
        T'.cover.frame l y = mfderiv I I' e.symm (e y) (T.cover.frame m (e y)) := by
      rw [InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T'.cover, e.left_inv hy]
    rw [InstantonKnot.sum_mul_smul]
    simp only [h2]
    refine Eq.trans ?_ ((congrArg (fun L : TangentSpace I' y →L[ℝ] TangentSpace I' y =>
      L (T'.cover.frame i y)) (hd.symm_comp_deriv hy)).trans (by simp [Matrix.one_apply]))
    refine Eq.trans ?_ (congrArg (mfderiv I I' e.symm (e y))
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e y i)).symm
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => map_smul _ _ _)).symm
  refine fun h2 => one_ne_zero (α := ℝ) ?_
  rw [← Matrix.det_one (n := Fin n), ← h1, Matrix.det_mul, h2, zero_mul]

variable [I'.Boundaryless]

/-- A closed condition on the derivative which does not depend on the frames holds at all points if
it holds at the regular ones. -/
private theorem derivMatrix_mem (h : OrbifoldSpace.IsLift j x e)
    {K : Set (Matrix (Fin n) (Fin n) ℝ)} (hK : IsClosed K)
    (hR : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ R' ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ B ∈ K, R * B * R' ∈ K)
    (h1 : ∀ y ∈ e.source, y ∈ regular → T'.cover.derivMatrix T.cover e y ∈ K) (hy : y ∈ e.source) :
    T'.cover.derivMatrix T.cover e y ∈ K := by
  have ht {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
      Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    have h1 := Matrix.mem_specialOrthogonalGroup_iff.1 hR
    Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨Unitary.star_mem h1.1, (Matrix.det_transpose _).trans h1.2⟩
  set k := T.cover.index (e y)
  set l := T'.cover.index y
  have hk : e y ∈ T.cover.source k := T.cover.mem_source_index _
  have h2 {z : Cover I' X'} (hz : z ∈ e.source) (hzk : e z ∈ T.cover.source k) :
      T'.cover.pushMatrix T.cover e k l (e z) = T'.cover.turn l z *
        T'.cover.derivMatrix T.cover e z * (T.cover.turn k (e z))ᵀ := by
    rw [InstantonKnot.MetricFrame.pushMatrix_eq l hzk fun i =>
      (InstantonKnot.push_apply (T'.cover.frame i) hz).trans
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e z i), e.left_inv hz]
  have h3 : ContinuousAt (fun z => T'.cover.pushMatrix T.cover e k l (e z)) y :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun m =>
      (h.contMDiffAt_pushMatrix hy hk (T'.cover.mem_source_index _) i m).continuousAt
  have h4 := hK.mem_of_tendsto (h3.continuousWithinAt (s := regular)).tendsto (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((e.isOpen_inter_preimage
      (T.cover.isOpen_source k)).mem_nhds ⟨hy, hk⟩)] with z hz hz'
    rw [h2 hz'.1 hz'.2]
    exact hR _ (T'.cover.turn_mem _ _) _ (ht (T.cover.turn_mem _ _)) _ (h1 z hz'.1 hz))
  have h5 := hR _ (ht (T'.cover.turn_mem l y)) _ (T.cover.turn_mem k (e y)) _ h4
  rwa [h2 hy hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    InstantonKnot.transpose_mul_of_mem (T'.cover.turn_mem _ _), one_mul, Matrix.mul_assoc,
    InstantonKnot.transpose_mul_of_mem (T.cover.turn_mem _ _), mul_one] at h5

/-- **All lifts keep the orientation** if one does so near each point. -/
theorem MetricFrame.IsPositive.det_pos (h : T'.IsPositive T j) (he : OrbifoldSpace.IsLift j x e)
    (hy : y ∈ e.source) : 0 < (T'.cover.derivMatrix T.cover e y).det := by
  refine (derivMatrix_mem he (K := {B | 0 ≤ B.det}) (isClosed_le continuous_const
    (Continuous.matrix_det continuous_id)) (fun R hR R' hR' B hB => ?_) (fun y hy hr => ?_)
      hy).lt_of_ne (he.det_derivMatrix_ne_zero T' T hy).symm
  · show 0 ≤ (R * B * R').det
    rwa [Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 hR').2, one_mul, mul_one]
  · obtain ⟨e₁, h₁, h2⟩ := h (proj y) (he.proj_mem_source hy)
    obtain ⟨B, hB, h3⟩ := h2.exists_matrix _ h₁.lift_mem_source
    have h4 : T'.cover.derivMatrix T.cover e₁ (lift (proj y)) = B :=
      T.cover.eq_of_sum_smul_frame_eq fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ _ i).symm.trans (h3 i)
    show 0 ≤ (T'.cover.derivMatrix T.cover e y).det
    rw [he.derivMatrix_eq T' T hy hr h₁, h4]
    exact hB.le

/-- The lifts are partial diffeomorphisms which keep the orientation. -/
theorem MetricFrame.IsPositive.cover (h : T'.IsPositive T j) (he : OrbifoldSpace.IsLift j x e) :
    T'.cover.IsPositive T.cover e :=
  ⟨he.contMDiffOn, he.contMDiffOn_symm, fun _ hy => ⟨_, h.det_pos he hy,
    InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e _⟩⟩

/-- A lift is an isometry if it is one at the regular points. -/
theorem OrbifoldSpace.IsLift.derivMatrix_mem (he : OrbifoldSpace.IsLift j x e)
    (h : ∀ y ∈ e.source, y ∈ regular →
      T'.cover.derivMatrix T.cover e y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hy : y ∈ e.source) :
    T'.cover.derivMatrix T.cover e y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine Orbifold.derivMatrix_mem he
    (K := (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) ?_
    (fun R hR R' hR' B hB => mul_mem (mul_mem hR hB) hR') h hy
  have h1 : (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      {B | B * Bᵀ = 1} ∩ {B | B.det = 1} := by
    ext B
    rw [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    rfl
  rw [h1]
  exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
    continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)

/-- **All lifts are isometries** if one is so near each point. -/
theorem MetricFrame.IsIsometry.derivMatrix_mem (h : T'.IsIsometry T j)
    (he : OrbifoldSpace.IsLift j x e) (hy : y ∈ e.source) :
    T'.cover.derivMatrix T.cover e y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine he.derivMatrix_mem (fun y hy hr => ?_) hy
  obtain ⟨e₁, h₁, h2⟩ := h (proj y) (he.proj_mem_source hy)
  obtain ⟨B, hB, h3⟩ := h2.exists_turn _ h₁.lift_mem_source
  have h4 : T'.cover.derivMatrix T.cover e₁ (lift (proj y)) = B :=
    T.cover.eq_of_sum_smul_frame_eq fun i =>
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover T.cover e₁ _ i).symm.trans (h3 i)
  rw [he.derivMatrix_eq T' T hy hr h₁, h4]
  exact hB

end FurtherProofs.Orbifold
