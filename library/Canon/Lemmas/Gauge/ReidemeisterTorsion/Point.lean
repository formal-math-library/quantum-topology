/-
Systems of frames of the trivial `SU(2)`-connection, and the torsion of a point.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SuTwoFrame

/-!
# Systems of frames of the trivial connection

The trivial `SU(2)`-connection has systems of frames on every triangulated manifold: constant
frames, orthonormal for `-Re tr (X Y)`.  On the one-point manifold its torsion in bases of the
cohomology of degree zero is the inverse of the volume of the basis.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- If `-tr (X Y)` is the real number `c`, the form `-Re tr (X Y)` has the value `c`. -/
theorem IsReidemeisterTorsion.traceForm_eq_of_neg_trace_eq {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} (h : -(X * Y).trace = (c : ℂ)) :
    traceForm n X Y = c := by
  rw [traceForm_apply, ← Complex.neg_re, h, Complex.ofReal_re]

/-- Matrices that are orthonormal for `-tr (X Y)` are orthonormal for the form
`-Re tr (X Y)`. -/
theorem IsReidemeisterTorsion.traceForm_eq_ite_of_neg_trace_eq {n : ℕ} {ι : Type*}
    [DecidableEq ι] {u : ι → Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ i j, -(u i * u j).trace = if i = j then 1 else 0) (i j : ι) :
    traceForm n (u i) (u j) = if i = j then 1 else 0 := by
  refine traceForm_eq_of_neg_trace_eq ?_
  rw [h]
  split_ifs <;> simp

section Point

/-- For the triangulation of the one-point manifold by one vertex, the open star of every set of
vertices is the whole manifold. -/
theorem openStar_pointTriangulation (s : Finset (Fin 1)) :
    openStarB pointTriangulation s = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  refine ⟨pointVertex, ?_, Subsingleton.elim _ _⟩
  intro v _
  change (1 : ℝ) ≠ 0
  exact one_ne_zero


/-- **A system of frames for `n = 2`.**  On the one-point manifold the trivial
`SU(2)`-connection has a system of frames on the triangulation by one vertex: the constant
sections with the values `suTwoFrame`, with the identity transition matrix.  (The constant
sections are cocycles of degree zero, and the torsion is read in bases of three elements of the
cohomology of degree zero.) -/
theorem isFrameSystem_pointTriangulation :
    IsFrameSystem (Connection.trivial 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) pointTriangulation
      (fun _ i _ => suTwoFrame i) (fun _ _ => 1) := by
  refine ⟨fun s _ => ⟨?_, ?_, fun x _ i j => traceForm_eq_ite_of_neg_trace_eq suTwoFrame_orthonormal i j⟩, ?_⟩
  · exact LinearIndependent.of_comp (LinearMap.proj (default : Fin 0 → ℝ))
      linearIndependent_suTwoFrame
  · rw [openStar_pointTriangulation s]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩ x
      refine ⟨fun hx => absurd (Set.mem_univ x) hx,
        fun _ => ⟨Submodule.subset_span (suTwoFrame_mem_lieAlgebra i), mdifferentiableAt_const,
          fun v => ?_⟩⟩
      rw [mfderiv_const]
      have : (Connection.trivial 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)) x = 0 := rfl
      simp [this]
    · intro f hf
      obtain ⟨h1, -, -⟩ := (hf default).2 (Set.mem_univ _)
      have h2 : (f default)ᴴ = -f default ∧ (f default).trace = 0 := by
        refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y ∧ Y.trace = 0) ?_ ?_ ?_ ?_ h1
        · intro Y hY
          exact (mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY
        · simp
        · rintro Y Z - - ⟨hY1, hY2⟩ ⟨hZ1, hZ2⟩
          refine ⟨?_, ?_⟩
          · rw [Matrix.conjTranspose_add, hY1, hZ1]; abel
          · rw [Matrix.trace_add, hY2, hZ2, add_zero]
        · rintro a Y - ⟨hY1, hY2⟩
          refine ⟨?_, ?_⟩
          · simp [Matrix.conjTranspose_smul, hY1]
          · simp [Matrix.trace_smul, hY2]
      obtain ⟨a, ha⟩ := exists_coordinates_suTwoFrame h2.1 h2.2
      have hf' : f = ∑ i, a i • (fun _ : Fin 0 → ℝ => suTwoFrame i) := by
        funext x
        rw [Subsingleton.elim x default, ha]
        simp
      rw [hf']
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro s _ s' _ _ x _ j
    simp [Matrix.one_apply]

end Point

section Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Systems of frames of the trivial connection.**  On every triangulated manifold the trivial
`SU(2)`-connection has systems of frames: over the open star of a face `s`, the constant sections
whose values are the orthonormal basis `rotatedFrame (P s)` of the Lie algebra, for any
orthogonal matrices `P s`, cut off outside the open star; the transition matrices are
`(P s')ᵀ * P s`.  For `P s = 1` the frames are `suTwoFrame` and the transition matrices are the
identity matrices. -/
theorem isFrameSystem_trivial (T : TriangulationB M)
    (P : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ) (hP : ∀ s, (P s)ᵀ * P s = 1) :
    IsFrameSystem (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) T
      (fun s j => (openStarB T s).indicator fun _ => rotatedFrame (P s) j)
      (fun s s' => (P s')ᵀ * P s) := by
  have hPP : ∀ s, P s * (P s)ᵀ = 1 := fun s => mul_eq_one_comm.1 (hP s)
  refine ⟨fun s hs => ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := openStar_nonempty T hs
    refine LinearIndependent.of_comp (LinearMap.proj x₀) ?_
    have h1 : (LinearMap.proj x₀ : (M → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] _) ∘
        (fun j => (openStarB T s).indicator fun _ => rotatedFrame (P s) j) =
        rotatedFrame (P s) := by
      funext j
      simp [Set.indicator_of_mem hx₀]
    exact h1 ▸ linearIndependent_rotatedFrame (hP s)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact indicator_mem_parallelSections _ (isOpen_openStar T s) (Set.subset_univ _)
        (const_mem_parallelSections_trivial (rotatedFrame_mem_span (P s) j))
    · intro f hf
      obtain ⟨x₀, hx₀⟩ := openStar_nonempty T hs
      have hconst : ∀ y ∈ openStarB T s, f y = f x₀ := fun y hy =>
        eq_of_mem_parallelSections_trivial (isOpen_openStar T s) (isPreconnected_openStar T hs)
          hf hy hx₀
      have hf0 := conjTranspose_eq_neg_of_mem_span_lieAlgebra ((hf x₀).2 hx₀).1
      obtain ⟨a, ha⟩ := exists_coordinates_suTwoFrame hf0.1 hf0.2
      have hfe : f = ∑ j : Fin 3, (∑ i, a i * P s i j) •
          ((openStarB T s).indicator fun _ => rotatedFrame (P s) j) := by
        funext y
        rw [Finset.sum_apply]
        by_cases hy : y ∈ openStarB T s
        · simp only [Pi.smul_apply, Set.indicator_of_mem hy, hconst y hy, ha]
          simp only [Finset.sum_smul, ← smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.smul_sum, ← suTwoFrame_eq_sum_rotatedFrame (hPP s) i]
        · simp only [Pi.smul_apply, Set.indicator_of_notMem hy, smul_zero,
            Finset.sum_const_zero]
          exact (hf y).1 hy
      rw [hfe]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro x hx i j
    simp only [Set.indicator_of_mem hx]
    exact traceForm_eq_ite_of_neg_trace_eq (rotatedFrame_orthonormal (hP s)) i j
  · intro s hs s' hs' hss' x hx j
    have hx' : x ∈ openStarB T s := openStar_anti T hss' hx
    simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    exact rotatedFrame_eq_sum (P s) (hPP s') j

/-- The trivial `SU(2)`-connection has, on every triangulated manifold, a system of frames whose
transition matrices are those of the local system of the trivial representation of the
fundamental group, for any lifts of the simplices: the constant frames `suTwoFrame`. -/
theorem isFrameSystem_trivial_twistRepresentation (T : TriangulationB M) {x₀ : M}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    IsFrameSystem (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) T
      (fun s j => (openStarB T s).indicator fun _ => suTwoFrame j)
      (twistRepresentation T
        (1 : FundamentalGroup M x₀ →* Matrix.GeneralLinearGroup (Fin 3) ℝ) γ) := by
  have h := isFrameSystem_trivial (I := I) T (fun _ => 1) (fun _ => by simp)
  rw [twistRepresentation_one]
  simpa only [rotatedFrame_one, Matrix.transpose_one, mul_one] using h

end Trivial

end Gauge
