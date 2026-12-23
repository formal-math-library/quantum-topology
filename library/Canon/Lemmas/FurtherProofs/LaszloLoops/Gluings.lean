/-
The values of the vacua at the orbit vectors of two gluings of one bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Expansions
import Canon.Lemmas.FurtherProofs.LaszloLoops.FuchsianQuotient
import Canon.Lemmas.FurtherProofs.LaszloLoops.Invariance
import Canon.Lemmas.FurtherProofs.LaszloRoute.Basic

/-!
# Two gluings of one bundle

Two words of loops that glue one bundle differ by a matrix of functions regular off the marked
point on the left, and by a holomorphic matrix on the right.  So the values of the vacua of the
level `K` at their orbit vectors differ by the power `K` of one number, and their values at loops
applied to the orbit vectors correspond by conjugation with the matrix of functions.

## Main results

* `LaszloLoops.exists_forall_apply_eq`: words that differ by a matrix of functions.
* `LaszloLoops.exists_isGluingData`: the matrices of a gluing.
* `LaszloLoops.exists_forall_apply_eq_of_isGluingData`: gluings of one bundle.
-/

noncomputable section

open Filter Topology
open scoped MatrixGroups
open CFT CFT.Propagation FlatConnection LaszloRoute QuantumRep.SUn UpperHalfPlane

namespace LaszloLoops

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The loop of a word has determinant one. -/
theorem det_loopMatrix (w : List (RootFactor N)) (s : ℂ) : (loopMatrix w s).det = 1 := by
  induction w with
  | nil => exact Matrix.det_one
  | cons f w ih =>
    change ((1 + Matrix.single f.1.1.1 f.1.1.2 (f.2.2 * s ^ f.2.1)) * loopMatrix w s).det = 1
    rw [Matrix.det_mul, ih, mul_one]
    exact Matrix.det_transvection_of_ne _ _ f.1.2 _

/-- **Words that differ by a matrix of functions on the left** and a holomorphic one on the
right. -/
theorem exists_forall_apply_eq [NeZero N] (hN : 2 ≤ N) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {w w' : List (RootFactor N)} {G C : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hG : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => G z i j)
    (hdet : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (mirrorMarking h) → (G z).det = 1)
    (hC : ∀ i j, AnalyticAt ℂ (fun s => C s i j) 0)
    (hGC : ∀ᶠ s in 𝓝[≠] (0 : ℂ), G (Complex.I + s) * loopMatrix w' s = loopMatrix w s * C s) :
    ∃ M : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ),
      (IsMatrixExpansion M.1 fun s => G (Complex.I + s)) ∧ ∃ χ : ℂ, χ ≠ 0 ∧
        ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
          φ (loopOrbitVector hN K w') = χ ^ K * φ (loopOrbitVector hN K w) ∧
          ∀ X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), X.trace = 0 →
            φ (matrixAction (vacuumRep hN K) X (loopOrbitVector hN K w')) =
              χ ^ K * (φ (matrixAction (vacuumRep hN K) (M.1 * X * (M⁻¹).1)
                (loopOrbitVector hN K w)) +
                  K * conjugationResidue M X * φ (loopOrbitVector hN K w)) := by
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨Q, hpt, hco⟩ := hP.exists_insertionData Unit
  choose c hc hc0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt (hC i j)
  have hexp : IsMatrixExpansion (Matrix.of c) C := hc
  have hcdet : (Matrix.of c).det = 1 := by
    refine hexp.det.eq_series (LaurentSeries.IsExpansionAtZero.of_eventuallyEq
      expansionPairs.one_mem ?_)
    filter_upwards [hGC, hP.eventually_notMem_markedOrbit] with s hs hs'
    have h1 := congrArg Matrix.det hs
    rw [Matrix.det_mul, Matrix.det_mul, det_loopMatrix, det_loopMatrix, one_mul, mul_one] at h1
    exact (hdet ⟨_, hs'.1⟩ hs'.2).symm.trans h1
  set W := seriesMatrix (w.map monomialFactor)
  set W' := seriesMatrix (w'.map monomialFactor)
  obtain ⟨D, hD⟩ : ∃ D : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ), D.1 = Matrix.of c :=
    ⟨⟨_, hcdet⟩, rfl⟩
  rw [← hD] at hexp
  set M := W * D * W'⁻¹
  have hM : IsMatrixExpansion M.1 fun s => G (Complex.I + s) := fun i j => by
    refine ((((isMatrixExpansion_loopMatrix w).mul hexp).mul
      (isMatrixExpansion_loopMatrix w').adjugate) i j).of_eventuallyEq ?_
    filter_upwards [hGC] with s hs
    rw [← hs, mul_assoc, Matrix.mul_adjugate, det_loopMatrix, one_smul, mul_one]
  obtain ⟨T, hT, χ, hχ, hφ⟩ := exists_forall_apply_seriesOperator hN Q fun i j =>
    (hP.mem_expansions_iff (mirrorMarking_centre hh) hpt (.of_forall hco) _).2 ⟨_, hG i j, hM i j⟩
  obtain ⟨χ', hχ', hv⟩ := exists_forall_seriesOperator_eq hN (w := w.map monomialFactor)
    (w' := T ++ w'.map monomialFactor) (by
      rw [seriesMatrix_append, hT, inv_mul_cancel_right, inv_mul_cancel_left,
        mem_regularLoops_iff, hD]
      exact hc0)
  simp only [seriesOperator_append, ← loopOrbitVector_eq] at hv
  refine ⟨M, hM, χ * χ', mul_ne_zero hχ hχ', fun K φ hφK => ?_⟩
  have key := hφ K φ ((hP.mem_vacuaFibre_iff (mirrorMarking_centre hh) hpt (.of_forall hco) hN K
    φ).1 hφK)
  refine ⟨by rw [key, hv, map_smul, smul_eq_mul, mul_pow, mul_assoc], fun X hX => ?_⟩
  have hTM := isLoopOperator_seriesOperator hN K T
  rw [hT] at hTM
  rw [key, hTM.apply_eq hX, hv]
  simp only [map_add, map_smul, smul_eq_mul, mul_pow]
  ring

/-- The adjugates of holomorphic matrices are holomorphic. -/
theorem differentiableOn_adjugate {S : Set ℂ} {A : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) S) (i j : Fin N) :
    DifferentiableOn ℂ (fun z => (A z).adjugate i j) S := by
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  refine DifferentiableOn.fun_sum fun σ _ =>
    (DifferentiableOn.fun_finsetProd fun k _ => ?_).const_smul _
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableOn_const _
  · exact hA _ _

/-- The quotients of holomorphic matrices of determinant one are holomorphic. -/
theorem differentiableOn_inv_mul {S : Set ℂ} {A A' : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) S) (hdet : ∀ z ∈ S, (A z).det = 1)
    (hA' : ∀ i j, DifferentiableOn ℂ (fun z => A' z i j) S) (i j : Fin N) :
    DifferentiableOn ℂ (fun z => ((A z)⁻¹ * A' z) i j) S := by
  refine DifferentiableOn.congr (f := fun z => ((A z).adjugate * A' z) i j) ?_ fun z hz => ?_
  · simp only [Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (differentiableOn_adjugate hA i k).fun_mul (hA' k j)
  · rw [Matrix.inv_def, hdet z hz, Ring.inverse_one, one_smul]

/-- A word that glues a bundle has matrices on the half-plane and on a disc. -/
theorem exists_isGluingData (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}
    (hw : IsGluingOf (mirrorMarking h) R w) :
    ∃ r > 0, ∃ A B, IsGluingData (mirrorMarking h) R w r A B := by
  obtain ⟨A, B, hA, hdet, hR, hB, hB0, hAB⟩ := hw
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 (hAB.and hP.eventually_notMem_markedOrbit)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => (hB i j).eventually_analyticAt))
  refine ⟨r, hr, A, B, hA, hdet, hR, fun i j s hs =>
    ((hball s hs).2 i j).differentiableAt.differentiableWithinAt, fun s hs => ?_, fun s hs hs0 =>
      ((hball s hs).1 hs0).1⟩
  rcases eq_or_ne s 0 with rfl | hs0
  · exact hB0
  · obtain ⟨h1, h2⟩ := (hball s hs).1 hs0
    rw [h1, Matrix.det_mul, det_loopMatrix, mul_one]
    exact hdet ⟨_, h2.1⟩ h2.2

/-- **Two gluings of one bundle**: the values of the vacua differ by the powers of one number, and
those of the loops applied to the orbit vectors correspond by conjugation with `A⁻¹ A'`. -/
theorem exists_forall_apply_eq_of_isGluingData [NeZero N] (hN : 2 ≤ N) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    {w w' : List (RootFactor N)} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    {A B A' B' : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsGluingData (mirrorMarking h) R w r A B)
    (hAB' : IsGluingData (mirrorMarking h) R w' r' A' B') :
    ∃ M : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ),
      (IsMatrixExpansion M.1 fun s => (A (Complex.I + s))⁻¹ * A' (Complex.I + s)) ∧
        ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h),
          φ (loopOrbitVector hN K w') = χ ^ K * φ (loopOrbitVector hN K w) ∧
          ∀ X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), X.trace = 0 →
            φ (matrixAction (vacuumRep hN K) X (loopOrbitVector hN K w')) =
              χ ^ K * (φ (matrixAction (vacuumRep hN K) (M.1 * X * (M⁻¹).1)
                (loopOrbitVector hN K w)) +
                  K * conjugationResidue M X * φ (loopOrbitVector hN K w)) := by
  have hunit : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, A.det = 1 → IsUnit A.det := fun h =>
    h ▸ isUnit_one
  have hdet : ∀ z ∈ {z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking h), (A z).det = 1 :=
    fun z hz => hAB.det_eq_one ⟨z, hz.1⟩ hz.2
  refine exists_forall_apply_eq hN hg hh (G := fun z => (A z)⁻¹ * A' z)
    (C := fun s => (B s)⁻¹ * B' s) (fun i j => ⟨differentiableOn_inv_mul hAB.isHolomorphicOffOrbit
      hdet hAB'.isHolomorphicOffOrbit i j, fun x z hz => ?_⟩) (fun z hz => ?_) (fun i j => ?_) ?_
  · have hR := hAB.det_eq_one (markedGenerator (mirrorMarking h) x • z) fun hm =>
      hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
    rw [hAB.map_generator x z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at hR
    refine congrFun (congrFun ?_ i) j
    rw [hAB.map_generator x z hz, hAB'.map_generator x z hz, Matrix.mul_inv_rev, mul_assoc,
      ← mul_assoc _ (R x), Matrix.nonsing_inv_mul _ (hunit hR), one_mul]
  · rw [Matrix.det_mul, Matrix.det_nonsing_inv, hAB.det_eq_one z hz, hAB'.det_eq_one z hz]
    simp
  · refine (differentiableOn_inv_mul (S := Metric.ball 0 (min r r'))
      (fun i j => (hAB.differentiableOn_disc i j).mono (Metric.ball_subset_ball (min_le_left _ _)))
      (fun s hs => hAB.det_disc s (Metric.ball_subset_ball (min_le_left _ _) hs))
      (fun i j => (hAB'.differentiableOn_disc i j).mono (Metric.ball_subset_ball
        (min_le_right _ _))) i j).analyticAt (Metric.ball_mem_nhds 0 (lt_min hr hr'))
  · obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
    filter_upwards [hP.eventually_notMem_markedOrbit, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr')] with s hs hs0 hsr hsr'
    have hA := hunit (hdet _ hs)
    have hB := hunit (hAB.det_disc s hsr)
    rw [mul_assoc, ← hAB'.eq_mul s hsr' hs0, ← mul_assoc]
    refine congrArg (· * B' s) ?_
    rw [← one_mul (loopMatrix w s), ← Matrix.nonsing_inv_mul _ hA, mul_assoc (_)⁻¹,
      ← hAB.eq_mul s hsr hs0, Matrix.mul_nonsing_inv_cancel_right _ _ hB]

end LaszloLoops
