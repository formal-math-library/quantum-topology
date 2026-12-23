/-
The local system of the parallel transport of a connection with local parallel frames.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.LocalSystem
import Canon.Lemmas.Gauge.ParallelLift

/-!
# The local system of a flat connection

A connection with local parallel frames transports the vectors of the Lie algebra along singular
edges.  In the coordinates of an orthonormal basis of the Lie algebra this is a local system with
orthogonal transports, and the transports along the segments of a convex set are read off the
parallel lifts over the set.

## Main definitions and results

* `Gauge.TorsionInvariance.parallelSystem`: the local system.
* `Gauge.TorsionInvariance.parallelSystem_segment`: its transports along segments.
* `Gauge.TorsionInvariance.abs_det_parallelSystem`: they have determinant `± 1`.
-/

noncomputable section

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion SpineCalculus.Singular SingularSubdivision

set_option maxSynthPendingDepth 3

namespace TorsionInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}

section Convex

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}

/-- Parallel lifts exist over compact convex sets. -/
theorem exists_convexLift (hA : HasLocalFrames A B r) (hs : Convex ℝ s) (hc : IsCompact s)
    (σ : C(s, M)) (p : s) {Y : 𝔸} (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    ∃ L : s → 𝔸, IsParallelLift A B r σ univ L ∧ L p = Y := by
  classical
  let γ : P → M := fun x => if h : x ∈ s then σ ⟨x, h⟩ else σ p
  have hγ : ∀ x : s, γ x = σ x := fun x => dif_pos x.2
  have hγc : ContinuousOn γ s :=
    continuousOn_iff_continuous_domRestrict.2 (σ.continuous.congr fun y => (hγ y).symm)
  obtain ⟨L, hL, hLp⟩ := exists_isParallelLift hA hc hs hγc p.2 hY
  exact ⟨L ∘ Subtype.val, (hL.comp continuous_subtype_val.continuousOn fun x _ => x.2).congr_map
    fun x _ => (hγ x).symm, hLp⟩

/-- Two parallel lifts over a convex set that agree at one point are equal. -/
theorem convexLift_eq (hs : Convex ℝ s) {σ : C(s, M)} {L L' : s → 𝔸}
    (h : IsParallelLift A B r σ univ L) (h' : IsParallelLift A B r σ univ L') {p : s}
    (hp : L p = L' p) : L = L' := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs.isPreconnected
  exact funext fun q => h.eqOn h' σ.continuous.continuousOn isPreconnected_univ (mem_univ p) hp
    (mem_univ q)

/-- The inner product of two parallel lifts over a convex set is constant. -/
theorem convexLift_bilin (hs : Convex ℝ s) {σ : C(s, M)} {L L' : s → 𝔸}
    (h : IsParallelLift A B r σ univ L) (h' : IsParallelLift A B r σ univ L') (p q : s) :
    B (L q) (L' q) = B (L p) (L' p) := by
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs.isPreconnected
  exact h.bilin_eq h' σ.continuous.continuousOn isPreconnected_univ (mem_univ p) (mem_univ q)

end Convex

variable (hA : HasLocalFrames A B r) {ε : Fin r → 𝔸}
  (hε : ∀ i, ε i ∈ Submodule.span ℝ (lieAlgebra G))
  (hεo : ∀ i j, B (ε i) (ε j) = if i = j then 1 else 0)
  (hεs : ∀ Y ∈ Submodule.span ℝ (lieAlgebra G), ∑ i, B (ε i) Y • ε i = Y)

/-- The matrix of the transport along a singular edge. -/
def transportMatrix (c : C(Splx 1, M)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => B (ε i)
    ((exists_convexLift hA (convex_splx 1) (isCompact_stdSimplex ℝ _) c (vertices 1 0)
      (hε j)).choose (vertices 1 1))

include hεs in
/-- The transport matrix takes the coordinates of a lift at the first vertex to those at the
second. -/
theorem transportMatrix_mulVec {c : C(Splx 1, M)} {L : Splx 1 → 𝔸}
    (hL : IsParallelLift A B r c univ L) :
    (transportMatrix hA hε c).mulVec (fun i => B (ε i) (L (vertices 1 0))) =
      fun i => B (ε i) (L (vertices 1 1)) := by
  have h := fun j => (exists_convexLift hA (convex_splx 1) (isCompact_stdSimplex ℝ _) c
    (vertices 1 0) (hε j)).choose_spec
  have hsum := convexLift_eq (convex_splx 1) hL
    (isParallelLift_sum_smul hA c.continuous.continuousOn Finset.univ
      (fun j => B (ε j) (L (vertices 1 0))) fun j _ => (h j).1) (p := vertices 1 0) (by
        simp only [(h _).2]
        exact (hεs _ (hL.mem_span (mem_univ _))).symm)
  funext i
  rw [congrFun hsum (vertices 1 1), map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm (B (ε _) (L _))]
  rfl

include hεo hεs in
/-- The transport matrix is orthogonal. -/
theorem transportMatrix_transpose_mul (c : C(Splx 1, M)) :
    (transportMatrix hA hε c).transpose * transportMatrix hA hε c = 1 := by
  have h := fun j => (exists_convexLift hA (convex_splx 1) (isCompact_stdSimplex ℝ _) c
    (vertices 1 0) (hε j)).choose_spec
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← hεo i j]
  have h1 := convexLift_bilin (convex_splx 1) (h i).1 (h j).1 (vertices 1 0) (vertices 1 1)
  rw [(h i).2, (h j).2] at h1
  rw [← h1, ← hεs _ ((h i).1.mem_span (mem_univ _)), ← hεs _ ((h j).1.mem_span (mem_univ _)),
    bilin_sum_smul_sum_smul hεo]
  rfl

/-- **The local system of a connection** with local parallel frames, in the coordinates of an
orthonormal basis of the Lie algebra. -/
def parallelSystem : LocalSystem ℝ (Fin r → ℝ) M where
  val c := Matrix.toLin'OfInv
    (transportMatrix_transpose_mul hA hε hεo hεs c)
    (mul_eq_one_comm.1 (transportMatrix_transpose_mul hA hε hεo hεs c))
  val_triangle σ := by
    refine LinearEquiv.ext fun u => ?_
    obtain ⟨L, hL, hL0⟩ := exists_convexLift hA (convex_splx 2) (isCompact_stdSimplex ℝ _) σ
      (vertices 2 0) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (u i) (hε i))
    have hv : ∀ i j, face 1 i (vertices 1 j) = vertices 2 (i.succAbove j) := fun i j => by
      rw [face_eq_affine]
      exact affine_vertex _ j
    have h := fun i => transportMatrix_mulVec hA hε hεs (c := σ.comp (face 1 i))
      (hL.comp (face 1 i).continuous.continuousOn fun _ _ => mem_univ _)
    simp only [Function.comp_apply, hv] at h
    have hu : (fun i => B (ε i) (L (vertices 2 0))) = u := funext fun i => by
      rw [hL0, bilin_sum_smul hεo]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      hu] at h1
    rw [show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
      hu] at h2
    rw [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      ← h2] at h0
    exact h1.trans h0.symm

/-- The transports of the local system along the segments of a convex set are read off the parallel
lifts over the set. -/
theorem parallelSystem_segment {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
    (hs : Convex ℝ s) {σ : C(s, M)} {L : s → 𝔸} (hL : IsParallelLift A B r σ univ L) (p q : s) :
    (parallelSystem hA hε hεo hεs).segment hs σ p q (fun i => B (ε i) (L p)) =
      fun i => B (ε i) (L q) := by
  have h := transportMatrix_mulVec hA hε hεs (c := σ.comp (affineIn hs ![p, q]))
    (hL.comp (affineIn hs ![p, q]).continuous.continuousOn fun _ _ => mem_univ _)
  simp only [Function.comp_apply, vertices, affineIn_vertex] at h
  exact h

/-- The transports of the local system have determinant `± 1`. -/
theorem abs_det_parallelSystem (c : C(Splx 1, M)) :
    |LinearMap.det ((parallelSystem hA hε hεo hεs).val c).toLinearMap| = 1 := by
  have h := congrArg Matrix.det (transportMatrix_transpose_mul hA hε hεo hεs c)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [show ((parallelSystem hA hε hεo hεs).val c).toLinearMap =
    Matrix.toLin' (transportMatrix hA hε c) from rfl, LinearMap.det_toLin']
  exact (abs_eq_abs.2 (mul_self_eq_one_iff.1 h)).trans abs_one

end TorsionInvariance

end Gauge

end
