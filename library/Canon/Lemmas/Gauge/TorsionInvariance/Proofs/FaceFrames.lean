/-
Frames over the closed simplices of a triangulation and the local system of a connection.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Simplicial
import Canon.Lemmas.Gauge.MilnorTorsion.StarPrimitives
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SimplexLift
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.ParallelSystem

/-!
# Frames over closed simplices

A parallel section of a connection with local parallel frames on an open star extends to a parallel
lift over each closed simplex that meets the star.  So the frames of a system on the open stars of a
triangulation extend over the closed simplices, and the transition matrices of the system relate
the extended frames.

## Main definitions

* `Gauge.TorsionInvariance.IsFaceFrame`: frames over the closed simplices that extend those of a
  system.

## Main results

* `Gauge.TorsionInvariance.exists_isFaceFrame`: they exist.
* `Gauge.TorsionInvariance.IsFaceFrame.eq_sum`: the parallel lifts over a closed simplex.
* `Gauge.TorsionInvariance.IsFaceFrame.transition`: the transition matrices.
-/

noncomputable section

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion SpineCalculus.Singular SingularSubdivision

open AbstractSimplicialComplex (closedFace)

set_option maxSynthPendingDepth 3

namespace TorsionInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- A point of a closed simplex with non-zero coordinates at a set of vertices is in its open
star. -/
theorem faceMap_mem_openStar {S : T.faces} {s : Finset (Fin T.numVertices)} {y : closedFace S.1}
    (h : ∀ v ∈ s, y.1 v ≠ 0) : faceMap T S y ∈ openStarB T s :=
  ⟨⟨y.1, AbstractSimplicialComplex.closedFace_subset_realization T.complex S.2 y.2⟩, h, rfl⟩

/-- The barycentre of a closed simplex. -/
def centre (S : T.faces) : closedFace S.1 :=
  ⟨faceCentre S.1, faceCentre_mem (T.nonempty_of_mem _ S.2)⟩

/-- **Parallel sections extend over closed simplices.** -/
theorem exists_faceExtension (hA : HasLocalFrames A B r) (S : T.faces)
    {s : Finset (Fin T.numVertices)} (hs : s ⊆ S.1) {u : M → 𝔸}
    (hu : u ∈ parallelSections A (openStarB T s)) :
    ∃ L : closedFace S.1 → 𝔸, IsParallelLift A B r (faceMap T S) univ L ∧
      ∀ y : closedFace S.1, (∀ v ∈ s, y.1 v ≠ 0) → L y = u (faceMap T S y) := by
  have hc : ∀ v ∈ s, (centre S).1 v ≠ 0 := fun v hv => faceCentre_ne_zero (hs hv)
  obtain ⟨L, hL, hLc⟩ := exists_convexLift hA (AbstractSimplicialComplex.convex_closedFace _)
    (isCompact_closedFace _) (faceMap T S) (centre S)
    ((hu _).2 (faceMap_mem_openStar hc)).1
  refine ⟨L, hL, fun y hy => ?_⟩
  let p := affineIn (AbstractSimplicialComplex.convex_closedFace S.1) ![centre S, y]
  have hp : ∀ t, ∀ v ∈ s, (p t).1 v ≠ 0 := fun t v hv => by
    have h1 : 0 < (centre S).1 v := ((centre S).2.1.1 v).lt_of_ne' (hc v hv)
    have h2 : 0 < y.1 v := (y.2.1.1 v).lt_of_ne' (hy v hv)
    have h3 : (p t).1 v = t 0 * (centre S).1 v + t 1 * y.1 v := by
      simp [p, coe_affineIn]
    rw [h3]
    have h4 := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_two] at h4
    rcases (t.2.1 0).eq_or_lt with h0 | h0
    · have h0' : t 0 = 0 := h0.symm
      rw [h0', zero_add] at h4
      rw [h0', h4, zero_mul, zero_add, one_mul]
      exact h2.ne'
    · exact (add_pos_of_pos_of_nonneg (mul_pos h0 h1) (mul_nonneg (t.2.1 1) h2.le)).ne'
  have h1 := convexLift_eq (convex_splx 1) (σ := (faceMap T S).comp p)
    (hL.comp p.continuous.continuousOn fun _ _ => mem_univ _)
    (isParallelLift_parallelSections hA ((faceMap T S).comp p).continuous.continuousOn
      (isOpen_openStar T s) hu fun t _ => faceMap_mem_openStar (hp t)) (p := vertices 1 0) (by
        simp [p, vertices, affineIn_vertex, hLc])
  have h2 := congrFun h1 (vertices 1 1)
  simpa [p, vertices, affineIn_vertex] using h2

/-- The functions `Λ S j` are the parallel lifts over the closed simplices `S` of a triangulation
of the functions `e S j` on the open stars. -/
structure IsFaceFrame (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸) (T : TriangulationB M)
    (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (Λ : ∀ S : T.faces, Fin r → closedFace S.1 → 𝔸) : Prop where
  /-- The functions are parallel. -/
  isParallelLift : ∀ S j, IsParallelLift A B r (faceMap T S) univ (Λ S j)
  /-- In the open simplices they are the given functions. -/
  eq_frame : ∀ S j y, (∀ v ∈ S.1, y.1 v ≠ 0) → Λ S j y = e S.1 j (faceMap T S y)

/-- The functions of a system of frames extend over the closed simplices. -/
theorem exists_isFaceFrame (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g) :
    ∃ Λ, IsFaceFrame A B T e Λ := by
  choose Λ h1 h2 using fun (S : T.faces) (j : Fin r) =>
    exists_faceExtension hA S subset_rfl (hFS.mem_parallelSections (mem_faces.2 S.2) j)
  exact ⟨Λ, h1, h2⟩

variable {Λ : ∀ S : T.faces, Fin r → closedFace S.1 → 𝔸} (hΛ : IsFaceFrame A B T e Λ)
include hΛ

/-- The extended functions are orthonormal. -/
theorem IsFaceFrame.orthonormal (hFS : IsFrameSystem A B T e g) (S : T.faces) (y : closedFace S.1)
    (i j : Fin r) : B (Λ S i y) (Λ S j y) = if i = j then 1 else 0 := by
  have hc : ∀ v ∈ S.1, (centre S).1 v ≠ 0 := fun v hv => faceCentre_ne_zero hv
  rw [convexLift_bilin (AbstractSimplicialComplex.convex_closedFace _) (hΛ.isParallelLift S i)
    (hΛ.isParallelLift S j) (centre S) y, hΛ.eq_frame S i _ hc, hΛ.eq_frame S j _ hc]
  exact (hFS.1 _ (mem_faces.2 S.2)).2.2 _ (faceMap_mem_openStar hc) i j

/-- A parallel lift over a closed simplex is a combination of the extended functions. -/
theorem IsFaceFrame.eq_sum (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)
    {S : T.faces} {L : closedFace S.1 → 𝔸} (hL : IsParallelLift A B r (faceMap T S) univ L)
    (x y : closedFace S.1) : L y = ∑ j, B (Λ S j x) (L x) • Λ S j y := by
  have hc : ∀ v ∈ S.1, (centre S).1 v ≠ 0 := fun v hv => faceCentre_ne_zero hv
  have hcoef : ∀ j, B (Λ S j x) (L x) = B (Λ S j (centre S)) (L (centre S)) := fun j =>
    convexLift_bilin (AbstractSimplicialComplex.convex_closedFace _) (hΛ.isParallelLift S j) hL _ _
  simp only [hcoef]
  refine congrFun (convexLift_eq (AbstractSimplicialComplex.convex_closedFace _) hL
    (isParallelLift_sum_smul hA (faceMap T S).continuous.continuousOn Finset.univ
      (fun j => B (Λ S j (centre S)) (L (centre S))) fun j _ => hΛ.isParallelLift S j)
      (p := centre S) ?_) y
  simp only [hΛ.eq_frame S _ _ hc]
  exact ((hFS.isParallelFrameOn hA (mem_faces.2 S.2)).sum_smul_eq _ (faceMap_mem_openStar hc) _
    (hL.mem_span (mem_univ _))).symm

/-- The transition matrices of the extended functions. -/
theorem IsFaceFrame.transition (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)
    {S S' : T.faces} (h : S.1 ⊆ S'.1) (j : Fin r) (y : closedFace S.1) :
    Λ S j y = ∑ l, g S.1 S'.1 l j • Λ S' l (faceIncl T h y) := by
  obtain ⟨L, hL, hLe⟩ :=
    exists_faceExtension hA S' h (hFS.mem_parallelSections (mem_faces.2 S.2) j)
  have h1 : L = fun z => ∑ l, g S.1 S'.1 l j • Λ S' l z :=
    convexLift_eq (AbstractSimplicialComplex.convex_closedFace _) hL
      (isParallelLift_sum_smul hA (faceMap T S').continuous.continuousOn Finset.univ
        (fun l => g S.1 S'.1 l j) fun l _ => hΛ.isParallelLift S' l) (p := centre S') (by
          have hc : ∀ v ∈ S'.1, (centre S').1 v ≠ 0 := fun v hv => faceCentre_ne_zero hv
          simp only [hΛ.eq_frame S' _ _ hc]
          rw [hLe _ fun v hv => hc v (h hv)]
          exact hFS.2 _ (mem_faces.2 S.2) _ (mem_faces.2 S'.2) h _ (faceMap_mem_openStar hc) j)
  have h2 : Λ S j = L ∘ faceIncl T h :=
    convexLift_eq (AbstractSimplicialComplex.convex_closedFace _) (hΛ.isParallelLift S j)
      (hL.comp (faceIncl T h).continuous.continuousOn fun _ _ => mem_univ _) (p := centre S) (by
        have hc : ∀ v ∈ S.1, (centre S).1 v ≠ 0 := fun v hv => faceCentre_ne_zero hv
        rw [hΛ.eq_frame S _ _ hc, Function.comp_apply, hLe _ hc]
        rfl)
  rw [h2, h1]
  rfl

end TorsionInvariance

end Gauge

end
