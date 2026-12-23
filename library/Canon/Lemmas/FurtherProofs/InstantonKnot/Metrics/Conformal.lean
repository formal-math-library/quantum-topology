/-
Maps between Riemannian manifolds which are nearly conformal.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy

/-!
# Nearly conformal maps

The condition number of the derivative of a map tells how far it is from a multiple of a rotation.
It is bounded on compact sets for smooth families of diffeomorphisms, and it bounds the distance of
the metrics which are carried by the map.

## Main definition

* `FurtherProofs.InstantonKnot.condition`: the square of the condition number of a matrix.

## Main results

* `FurtherProofs.InstantonKnot.condition_mul_le`: products.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_condition_derivMatrix_le`: smooth families.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.distortion_le_condition`: the distance of two
  metrics.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_distortion_le`: lines of metrics.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

section Matrix

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- The square of the condition number of a matrix, for the Frobenius norm. -/
def condition (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, A i j ^ 2) * ∑ i, ∑ j, A⁻¹ i j ^ 2

theorem condition_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ condition A := by
  unfold condition
  positivity

private theorem sum_sq_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (A * B) i j ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ i, ∑ j, B i j ^ 2 := by
  have h (i j : Fin n) : (A * B) i j ^ 2 ≤ (∑ k, A i k ^ 2) * ∑ k, B k j ^ 2 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => B i j ^ 2)]

/-- **Products.** -/
theorem condition_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) :
    condition (A * B) ≤ condition A * condition B := by
  have h1 := sum_sq_mul_le A B
  have h2 := sum_sq_mul_le B⁻¹ A⁻¹
  rw [← Matrix.mul_inv_rev] at h2
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq ?_
  simp only [condition]
  ring

theorem condition_inv (hA : A.det ≠ 0) : condition A⁻¹ = condition A := by
  rw [condition, condition, Matrix.nonsing_inv_nonsing_inv _ hA.isUnit, mul_comm]

theorem condition_smul {c : ℝ} (hc : c ≠ 0) (hA : A.det ≠ 0) :
    condition (c • A) = condition A := by
  have h : (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA.isUnit])
  simp only [condition, h, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  field_simp

theorem condition_one : condition (1 : Matrix (Fin n) (Fin n) ℝ) = n ^ 2 := by
  simp [condition, Matrix.one_apply, sq]

/-- A rotation does not change the condition number. -/
theorem condition_mul_of_mem {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    condition (R * A) = condition A := by
  have h1 (B : Matrix (Fin n) (Fin n) ℝ) : ∑ i, ∑ j, B i j ^ 2 = (Bᵀ * B).trace := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have h2 (B : Matrix (Fin n) (Fin n) ℝ) : ∑ i, ∑ j, B i j ^ 2 = (B * Bᵀ).trace := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  have h3 := transpose_mul_of_mem hR
  have h4 : (R * A)⁻¹ = A⁻¹ * Rᵀ := by rw [Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h3]
  have h5 : (R * A)ᵀ * (R * A) = Aᵀ * (Rᵀ * R) * A := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have h6 : A⁻¹ * Rᵀ * (A⁻¹ * Rᵀ)ᵀ = A⁻¹ * (Rᵀ * R) * A⁻¹ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [condition, condition, h4, h1, h2 (A⁻¹ * Rᵀ), h5, h6, h3, mul_one, mul_one, ← h1, ← h2]

theorem condition_transpose (A : Matrix (Fin n) (Fin n) ℝ) : condition Aᵀ = condition A := by
  rw [condition, condition, ← Matrix.transpose_nonsing_inv, Finset.sum_comm,
    Finset.sum_comm (f := fun i j => A⁻¹ᵀ i j ^ 2)]
  rfl

theorem condition_mul_transpose_of_mem {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    condition (A * Rᵀ) = condition A := by
  rw [← condition_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    condition_mul_of_mem hR, condition_transpose]

theorem continuousAt_condition (hA : A.det ≠ 0) : ContinuousAt condition A := by
  have h1 (i j : Fin n) : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℝ => B⁻¹ i j) A := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact (continuous_id.matrix_det.continuousAt.inv₀ hA).mul
      (continuous_id.matrix_adjugate.matrix_elem i j).continuousAt
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2).continuousAt.mul
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h1 i j).pow 2)

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}

namespace MetricFrame

/-- A field of matrices which is continuous up to rotations has bounded condition numbers on compact
sets. -/
theorem exists_condition_le {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin n) (Fin n) ℝ} {s : Set X} (hs : IsCompact s)
    (h : ∀ x ∈ s, (A x).det ≠ 0 ∧ ∃ R R' : X → Matrix (Fin n) (Fin n) ℝ,
      (∀ y, R y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        R' y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      ∀ i j, ContinuousAt (fun y => (R y * A y * (R' y)ᵀ) i j) x) :
    ∃ b, ∀ x ∈ s, condition (A x) ≤ b := by
  refine hs.induction_on (p := fun s => ∃ b, ∀ x ∈ s, condition (A x) ≤ b)
    ⟨0, fun _ h => h.elim⟩ (fun s t hst ⟨b, hb⟩ => ⟨b, fun x hx => hb x (hst hx)⟩) ?_
    fun x hx => ?_
  · rintro s t ⟨b, hb⟩ ⟨c, hc⟩
    exact ⟨max b c, fun x hx => hx.elim (fun h => (hb x h).trans (le_max_left _ _))
      fun h => (hc x h).trans (le_max_right _ _)⟩
  obtain ⟨h0, R, R', hR, hc⟩ := h x hx
  have h1 (y) : (R y * A y * (R' y)ᵀ).det = (A y).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y).1).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hR y).2).2, one_mul, mul_one]
  have h2 : ContinuousAt (fun y => condition (A y)) x := by
    refine ((continuousAt_condition (by rwa [h1])).comp (f := fun y => R y * A y * (R' y)ᵀ)
      (continuousAt_pi.2 fun i => continuousAt_pi.2 (hc i))).congr (.of_forall fun y => ?_)
    exact (condition_mul_transpose_of_mem (hR y).2 _).trans (condition_mul_of_mem (hR y).1 _)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (h2.eventually_le_const (lt_add_one _)),
    condition (A x) + 1, fun _ => id⟩

/-- A metric has bounded condition numbers on compact sets. -/
theorem Stretch.exists_condition_le (G : T.Stretch) {s : Set M} (hs : IsCompact s) :
    ∃ b, ∀ x ∈ s, condition (G.toFun x) ≤ b :=
  MetricFrame.exists_condition_le hs fun x _ => ⟨(G.det_pos x).ne', T.turn (T.index x),
    T.turn (T.index x), fun y => ⟨T.turn_mem _ y, T.turn_mem _ y⟩, fun i j =>
      (G.contMDiffOn_turned (T.index x) i j).continuousOn.continuousAt
        ((T.isOpen_source _).mem_nhds (T.mem_source_index x))⟩

/-- **The derivatives of a smooth family of maps** have bounded condition numbers on compact
sets. -/
theorem exists_condition_derivMatrix_le [FiniteDimensional ℝ E] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {r : P → N → M}
    (hr : ContMDiff (𝓘(ℝ, P).prod I') I ∞ fun q : P × N => r q.1 q.2)
    (h0 : ∀ p x, (T'.derivMatrix T (r p) x).det ≠ 0) {s : Set (P × N)} (hs : IsCompact s) :
    ∃ b, ∀ q ∈ s, condition (T'.derivMatrix T (r q.1) q.2) ≤ b :=
  MetricFrame.exists_condition_le hs fun q _ => ⟨h0 _ _,
    fun z => T'.turn (T'.index q.2) z.2, fun z => T.turn (T.index (r q.1 q.2)) (r z.1 z.2),
    fun _ => ⟨T'.turn_mem _ _, T.turn_mem _ _⟩, fun i j =>
      (contMDiffAt_derivMatrix hr (T.mem_source_index _) (T'.mem_source_index _) i j).continuousAt⟩

/-- The condition numbers of two metrics which are carried to each other. -/
theorem IsIsometry.condition_le {G : T.Stretch} {G' : T'.Stretch} {j : OpenPartialHomeomorph N M}
    (h : (T'.stretch G').IsIsometry (T.stretch G) j) {x : N} (hx : x ∈ j.source) :
    condition (G'.toFun x) ≤ condition (G.toFun (j x)) * condition (T'.derivMatrix T j x) := by
  obtain ⟨R, hR, h1⟩ := h.exists_mul_derivMatrix_eq hx
  have h2 : (T'.derivMatrix T j x).det ≠ 0 := by
    have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2,
      one_mul] at h3
    exact right_ne_zero_of_mul (h3.trans_ne (G.det_pos _).ne')
  have h3 : G'.toFun x = R * (G.toFun (j x) * (T'.derivMatrix T j x)⁻¹) := by
    rw [← Matrix.mul_assoc, ← h1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2.isUnit, mul_one]
  rw [h3, condition_mul_of_mem hR, ← condition_inv h2]
  exact condition_mul_le _ _

end MetricFrame

/-- **The distance of two metrics** is bounded by the condition number. -/
theorem MetricFrame.Stretch.distortion_le_condition [FiniteDimensional ℝ E]
    {T : MetricFrame I M 4} (G : T.Stretch) (x : M) :
    G.distortion x ≤ 24 * condition (G.toFun x) ^ 2 := by
  set A := G.toFun x with hA
  set r := √(∑ i, ∑ j, A i j ^ 2) with hr
  have h1 : r ^ 2 = ∑ i, ∑ j, A i j ^ 2 := Real.sq_sqrt (by positivity)
  have h2 (i j : Fin 4) : |A i j| ≤ r := Real.abs_le_sqrt
    ((Finset.single_le_sum (f := fun j => A i j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, A i j ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i)))
  have h3 := Matrix.det_le (abv := AbsoluteValue.abs) h2
  have h4 : A.det ≤ 24 * r ^ 4 := by
    refine (le_abs_self _).trans (h3.trans_eq ?_)
    simp [Nat.factorial]
  rw [distortion, condition, ← h1, ← hA]
  calc _ ≤ (∑ i, ∑ j, A⁻¹ i j ^ 2) ^ 2 * (24 * r ^ 4) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = _ := by ring

/-- **The metrics on the line** from the given metric to `G` have bounded distances from it on compact
sets. -/
theorem MetricFrame.Stretch.exists_distortion_le [FiniteDimensional ℝ E] {T : MetricFrame I M 4}
    (G : T.Stretch) {s : Set M} (hs : IsCompact s)
    (hG : ∀ x ∈ s, ∀ a ∈ Icc (0 : ℝ) 1, ((1 - a) • 1 + a • G.toFun x).det ≠ 0) :
    ∃ b, ∀ x ∈ s, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G' : T.Stretch,
      G'.toFun x = (1 - a) • 1 + a • G.toFun x → G'.distortion x ≤ b := by
  obtain ⟨b, hb⟩ := MetricFrame.exists_condition_le (X := ℝ × M) (isCompact_Icc.prod hs)
    (A := fun p => (1 - p.1) • 1 + p.1 • G.toFun p.2) fun p hp => ⟨hG _ hp.2 _ hp.1,
      fun q => T.turn (T.index p.2) q.2, fun q => T.turn (T.index p.2) q.2,
      fun q => ⟨T.turn_mem _ _, T.turn_mem _ _⟩, fun i j => by
        have h1 : ContinuousAt (fun q : ℝ × M => (1 - q.1) * (1 : Matrix (Fin 4) (Fin 4) ℝ) i j +
            q.1 * G.turned (T.index p.2) q.2 i j) p :=
          ((continuousAt_const.sub continuousAt_fst).mul continuousAt_const).add
            (continuousAt_fst.mul (ContinuousAt.comp (f := Prod.snd)
              ((G.contMDiffOn_turned _ i j).continuousOn.continuousAt
                ((T.isOpen_source _).mem_nhds (T.mem_source_index _))) continuousAt_snd))
        refine h1.congr (.of_forall fun q => (congrFun (congrFun (?_ : T.turn (T.index p.2) q.2 *
          ((1 - q.1) • 1 + q.1 • G.toFun q.2) * (T.turn (T.index p.2) q.2)ᵀ =
            (1 - q.1) • 1 + q.1 • G.turned (T.index p.2) q.2) i) j).symm)
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_one, (Matrix.mem_orthogonalGroup_iff _ _).1
            (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem (T.index p.2) q.2)).1]
        rfl⟩
  refine ⟨24 * b ^ 2, fun x hx a ha G' h => (G'.distortion_le_condition x).trans ?_⟩
  have h1 := hb (a, x) ⟨ha, hx⟩
  rw [← h] at h1
  gcongr
  exact condition_nonneg _

end FurtherProofs.InstantonKnot
