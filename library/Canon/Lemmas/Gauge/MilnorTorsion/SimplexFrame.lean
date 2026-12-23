/-
Parallel frames near the closed simplices of a triangulation.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.StarPrimitives
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SimplexLift

/-!
# Parallel frames near closed simplices

The functions of a system of frames over the open star of a simplex `s` extend to parallel functions
on the union of the open stars of its vertices, which contains the closed simplex: on the open star
of a face `t` of `s` they are the combinations of the functions of `t` with the transposed
transition matrix.

## Main definitions and results

* `Gauge.IsReidemeisterTorsion.simplexFrame e g s`: the extended functions.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.extDeriv_frameCoord_simplexFrame`: the derivative of
  the coordinates of a form is given by the covariant derivative.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r p : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {s t : Finset (Fin T.numVertices)}

omit [FiniteDimensional ℝ 𝔸] in
/-- A form with real values is smooth as soon as it is smooth in the charts. -/
theorem isLieForm_top {U : Set M} {σ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    (h : ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x σ) (range I)
      (extChartAt I x x)) : IsLieForm (⊤ : Submonoid ℝ) U σ := fun x hx =>
  ⟨h x hx, fun _ => Submodule.subset_span fun _ => Submonoid.mem_top _⟩

variable [I.Boundaryless]

open Classical in
/-- The functions of a frame over the open star of a simplex, extended to the open stars of its
vertices. -/
def simplexFrame (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
    (s : Finset (Fin T.numVertices)) (i : Fin r) : M → 𝔸 := fun x =>
  ∑ j, g (s.filter fun v => x ∈ openStarB T {v}) s i j •
    e (s.filter fun v => x ∈ openStarB T {v}) j x

omit [FiniteDimensional ℝ 𝔸] [IsManifold I ∞ M] [I.Boundaryless] in
/-- A point lies in the open star of a set of vertices when it lies in those of the vertices. -/
theorem mem_openStarB_iff {x : M} : x ∈ openStarB T s ↔ ∀ v ∈ s, x ∈ openStarB T {v} := by
  induction s using Finset.induction_on with
  | empty => simp [openStarB_empty]
  | insert w s _ ih => simp [openStarB_insert T w s, ih]

omit [FiniteDimensional ℝ 𝔸] [I.Boundaryless] in
/-- The transition matrices are orthogonal. -/
theorem IsFrameSystem.mul_transpose_eq_one (hFS : IsFrameSystem A B T e g) (ht : t ∈ faces T)
    (hs : s ∈ faces T) (hts : t ⊆ s) : g t s * (g t s).transpose = 1 := by
  refine mul_eq_one_comm.1 ?_
  obtain ⟨x, hx⟩ := openStar_nonempty T hs
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← (hFS.1 t ht).2.2 x (openStar_anti T hts hx) i j,
    hFS.2 t ht s hs hts x hx i, hFS.2 t ht s hs hts x hx j,
    bilin_sum_smul_sum_smul ((hFS.1 s hs).2.2 x hx)]
  rfl

omit [FiniteDimensional ℝ 𝔸] [I.Boundaryless] in
/-- **The extended functions** on the open star of a face. -/
theorem IsFrameSystem.simplexFrame_eq (hFS : IsFrameSystem A B T e g) (hs : s ∈ faces T)
    (hts : t ⊆ s) (ht : t.Nonempty) {x : M} (hx : x ∈ openStarB T t) (i : Fin r) :
    simplexFrame e g s i x = ∑ j, g t s i j • e t j x := by
  classical
  set u := s.filter fun v => x ∈ openStarB T {v} with hu
  have hus : u ⊆ s := Finset.filter_subset _ _
  have htu : t ⊆ u := fun v hv => Finset.mem_filter.2 ⟨hts hv, mem_openStarB_iff.1 hx v hv⟩
  have hxu : x ∈ openStarB T u := mem_openStarB_iff.2 fun v hv => (Finset.mem_filter.1 hv).2
  have hface : ∀ {a : Finset (Fin T.numVertices)}, a ⊆ s → a.Nonempty → a ∈ faces T :=
    fun h h' => mem_faces.2 (T.down_closed s (mem_faces.1 hs) _ h h')
  have huf := hface hus (ht.mono htu)
  have htf := hface hts ht
  have h1 : g u s = g t s * (g t u).transpose := by
    rw [← hFS.mul_eq htf huf hs htu hus, Matrix.mul_assoc,
      hFS.mul_transpose_eq_one htf huf htu, Matrix.mul_one]
  simp_rw [hFS.2 t htf u huf htu x hxu]
  change ∑ j, g u s i j • e u j x = _
  simp_rw [h1, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul,
    Matrix.transpose_apply]
  exact Finset.sum_comm

omit [I.Boundaryless] in
/-- In a parallel frame the coordinates of the covariant derivative are the derivatives of the
coordinates. -/
theorem _root_.Gauge.IsParallelFrameOn.frameCoord_covariantExtDeriv {U : Set M} {a : Fin r → M → 𝔸}
    (h : IsParallelFrameOn A B U a) (hU : IsOpen U)
    {ξ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸} (hξ : IsLieForm G U ξ) {x : M} (hx : x ∈ U)
    (i : Fin r) :
    frameCoord B (a i) (A.covariantExtDeriv ξ) x =
      Manifold.extDeriv I (frameCoord B (a i) ξ) x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [frameCoord_apply, h.covariantExtDeriv_eq hU hx (fun z hz => (hξ z hz).2)
    ((hξ x hx).1.differentiableWithinAt (by simp))]
  simp only [Finset.sum_apply, ContinuousAlternatingMap.sum_apply, frameMul_apply,
    bilin_sum_smul (h.orthonormal x hx)]

section Coordinates

variable (hFS : IsFrameSystem A B T e g) (hs : s ∈ faces T) (hts : t ⊆ s) (ht : t.Nonempty)
  {V : Set M} (hVt : V ⊆ openStarB T t) {ξ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
  (i : Fin r)
include hFS hs hts ht hVt

omit [I.Boundaryless] in
/-- The coordinates of a form in the extended functions, on the open star of a face. -/
theorem IsFrameSystem.frameCoord_simplexFrame {x : M} (hx : x ∈ V) :
    frameCoord B (simplexFrame e g s i) ξ x =
      (∑ j, g t s i j • frameCoord B (e t j) ξ) x := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [frameCoord_apply, hFS.simplexFrame_eq hs hts ht (hVt hx) i, map_sum, LinearMap.sum_apply,
    Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

variable (hA : HasLocalFrames A B r) (hV : IsOpen V) (hξ : IsLieForm G V ξ)
include hA hV hξ

/-- The coordinates of a smooth form in the extended functions are smooth. -/
theorem IsFrameSystem.isLieForm_frameCoord_simplexFrame :
    IsLieForm (⊤ : Submonoid ℝ) V (frameCoord B (simplexFrame e g s i) ξ) := by
  have htf : t ∈ faces T := mem_faces.2 (T.down_closed s (mem_faces.1 hs) _ hts ht)
  refine isLieForm_top fun x hx => ?_
  have h1 : IsLieForm (⊤ : Submonoid ℝ) V (∑ j, g t s i j • frameCoord B (e t j) ξ) :=
    isLieForm_sum _ fun j _ => (isLieForm_top fun y hy =>
      (hFS.isParallelFrameOn hA htf).contDiffWithinAt_frameCoord (hVt hy) j (hξ y hy).1).smul _
  have h2 := Manifold.formInChart_eventuallyEq_of_eventuallyEq (I := I) x (mem_extChartAt_target x)
    (by rw [extChartAt_to_inv]
        filter_upwards [hV.mem_nhds hx] with y hy using
          hFS.frameCoord_simplexFrame (ξ := ξ) hs hts ht hVt i hy)
  exact (h1 x hx).1.congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin (mem_range_self _))

/-- **The derivative of the coordinates** of a form in the extended functions is given by the
covariant derivative. -/
theorem IsFrameSystem.extDeriv_frameCoord_simplexFrame {x : M} (hx : x ∈ V) :
    Manifold.extDeriv I (frameCoord B (simplexFrame e g s i) ξ) x =
      frameCoord B (simplexFrame e g s i) (A.covariantExtDeriv ξ) x := by
  have htf : t ∈ faces T := mem_faces.2 (T.down_closed s (mem_faces.1 hs) _ hts ht)
  have he := (hFS.isParallelFrameOn hA htf).mono hVt
  rw [Manifold.extDeriv_congr_of_eqOn hV (fun y hy =>
      hFS.frameCoord_simplexFrame (ξ := ξ) hs hts ht hVt i hy) hx,
    hFS.frameCoord_simplexFrame hs hts ht hVt i hx,
    extDeriv_sum_smul_apply (G := (⊤ : Submonoid ℝ)) (U := V) _ _ (fun j _ =>
      isLieForm_top fun y hy => he.contDiffWithinAt_frameCoord hy j (hξ y hy).1) hx,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← he.frameCoord_covariantExtDeriv hV hξ hx]
    rfl

end Coordinates

end IsReidemeisterTorsion

end

end Gauge
