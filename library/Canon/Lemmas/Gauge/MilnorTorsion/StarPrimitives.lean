/-
Primitives of closed forms on the open stars of an arbitrary triangulation.
-/
import Canon.Lemmas.Gauge.TorsionExistence.Primitives
import Canon.Lemmas.Manifold.ContractiblePrimitives
import Mathlib.Analysis.Convex.Contractible

/-!
# Primitives on the open stars of a triangulation

The open star of a face of a triangulation is contractible, so on a manifold every closed form of
positive degree on it has a primitive.  A system of frames of a connection with local parallel
frames is a parallel frame on every open star, and the same follows for the covariant derivative.
The triangulation is only a homeomorphism; no smoothness is asked of it.

## Main results

* `Gauge.IsReidemeisterTorsion.contractibleSpace_openStar`: open stars are contractible.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.isParallelFrameOn`: systems of frames are parallel
  frames on the open stars.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.isPrimitiveSet_openStar`: primitives exist.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

section Star

variable {M : Type*} [TopologicalSpace M]

open AbstractSimplicialComplex in
/-- The open star of a face is contractible: it is star-shaped around the barycentre of the
face. -/
theorem contractibleSpace_openStar (T : TriangulationB M) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ faces T) : ContractibleSpace (openStarB T s) := by
  have hsf := mem_faces.1 hs
  have hcard : (0 : ℝ) < (s.card : ℝ)⁻¹ :=
    inv_pos.2 (by exact_mod_cast (T.complex.isRelLowerSet_faces hsf).1.card_pos)
  let b : Fin T.numVertices → ℝ := fun v => if v ∈ s then (s.card : ℝ)⁻¹ else 0
  have hb : b ∈ closedFace s := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => if_neg hv⟩
    · by_cases h : v ∈ s <;> simp [b, h]
    · simp only [b, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ (inv_pos.1 hcard).ne'
  let S : Set (Fin T.numVertices → ℝ) := {x | x ∈ T.complex.stdRealization ∧ ∀ v ∈ s, x v ≠ 0}
  have hbS : b ∈ S := ⟨closedFace_subset_realization _ hsf hb, fun v hv => by
    simpa only [b, if_pos hv] using hcard.ne'⟩
  have hstar : StarConvex ℝ b S := by
    rintro x ⟨hx, hxs⟩ α β hα hβ hαβ
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    have hst : s ⊆ t := fun v hv => mem_of_mem_closedFace_of_ne_zero hxt (hxs v hv)
    refine ⟨closedFace_subset_realization _ ht
      (convex_closedFace t (closedFace_mono hst hb) hxt hα hβ hαβ), fun v hv => ?_⟩
    have hxv : 0 < x v := (hxt.1.1 v).lt_of_ne' (hxs v hv)
    have hbv : 0 < b v := by simpa only [b, if_pos hv] using hcard
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hα.eq_or_lt with rfl | h
    · rw [zero_add] at hαβ
      simpa [hαβ] using hxv.ne'
    · positivity
  have hS := hstar.contractibleSpace ⟨b, hbS⟩
  have himg : Subtype.val '' {x : T.complex.stdRealization | ∀ v ∈ s, x.1 v ≠ 0} = S :=
    ext fun x => ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  exact ((T.toHomeomorph.image _).symm.trans
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr himg))).contractibleSpace

/-- Open stars are σ-compact. -/
theorem sigmaCompactSpace_openStar (T : TriangulationB M) (s : Finset (Fin T.numVertices)) :
    SigmaCompactSpace (openStarB T s) := by
  have := T.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 T.complex.isCompact_realization
  have := T.toHomeomorph.compactSpace
  have := T.toHomeomorph.t2Space
  have := (isOpen_openStar T s).locallyCompactSpace
  infer_instance

end Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- With local frames a parallel section over an open set is a smooth function there. -/
theorem contMDiffAt_of_mem_parallelSections (hA : HasLocalFrames A B r) {V : Set M} (hV : IsOpen V)
    {s : M → 𝔸} (hs : s ∈ parallelSections A V) {x : M} (hx : x ∈ V) :
    ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ s x := by
  have h1 := (hA.isLieForm_zeroForm hV hs x hx).1
  rw [Manifold.formInChart_constOfIsEmpty] at h1
  have h2 : ContDiffWithinAt ℝ ∞ (fun z => s ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) :=
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E 𝔸 (Fin 0)).symm.contDiff
      |>.comp_contDiffWithinAt h1).congr (fun z _ => by simp) (by simp)
  exact contMDiffAt_iff.2 ⟨((hs x).2 hx).2.1.continuousAt, by
    simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      using h2⟩

/-- A system of frames is a parallel frame on the open star of every face. -/
theorem IsFrameSystem.isParallelFrameOn (hFS : IsFrameSystem A B T e g)
    (hA : HasLocalFrames A B r) {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) :
    IsParallelFrameOn A B (openStarB T s) (e s) := by
  have hmem := fun i => hFS.mem_parallelSections hs i
  refine ⟨fun i x hx => contMDiffAt_of_mem_parallelSections hA (isOpen_openStar T s) (hmem i) hx,
    fun i x hx => ((hmem i x).2 hx).1, fun i x hx => ((hmem i x).2 hx).2.2, (hFS.1 s hs).2.2,
    fun x hx Y hY => ?_⟩
  obtain ⟨U, -, hxU, e', he'⟩ := hA x
  have hli : ∀ {u : Fin r → 𝔸}, (∀ i j, B (u i) (u j) = if i = j then 1 else 0) →
      LinearIndependent ℝ u := fun {u} hu => Fintype.linearIndependent_iff.2 fun c hc i => by
    rw [← bilin_sum_smul hu c i, hc, map_zero]
  have hspan : Submodule.span ℝ (range fun i => e' i x) = Submodule.span ℝ (lieAlgebra G) :=
    le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun i => he'.mem_span i x hxU))
      fun Z hZ => he'.sum_smul_eq x hxU Z hZ ▸ Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have horth := (hFS.1 s hs).2.2 x hx
  have heq : Submodule.span ℝ (range fun i => e s i x) = Submodule.span ℝ (lieAlgebra G) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (range_subset_iff.2 fun i => ((hmem i x).2 hx).1)) (by
        rw [← hspan, finrank_span_eq_card (hli horth),
          finrank_span_eq_card (hli (he'.orthonormal x hxU))])
  rw [← heq] at hY
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hY
  exact Finset.sum_congr rfl fun i _ => by rw [bilin_sum_smul horth c i]

end IsReidemeisterTorsion

section Primitives

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}

/-- In a parallel frame a contractible open set is a set with primitives. -/
theorem IsParallelFrameOn.isPrimitiveSet_of_contractibleSpace [T2Space M] {U : Set M}
    {e : Fin r → M → 𝔸} (h : IsParallelFrameOn A B U e) (hU : IsOpen U) [SigmaCompactSpace U]
    [ContractibleSpace U] : IsPrimitiveSet A U := by
  intro p η hη hd
  have key : ∀ i, ∃ θ : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ,
      (∀ x ∈ U, ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x θ) (range I)
        (extChartAt I x x)) ∧
      ∀ x ∈ U, Manifold.extDeriv I θ x = frameCoord B (e i) η x := fun i =>
    Manifold.exists_extDeriv_eq_on_of_contractibleSpace hU
      (fun x hx => h.contDiffWithinAt_frameCoord hx i (hη x hx).1) fun x hx =>
        h.extDeriv_frameCoord_eq_zero hU hx (fun y hy => (hη y hy).2)
          ((hη x hx).1.differentiableWithinAt (by simp)) (hd x hx) i
  choose θ hθ using key
  refine ⟨∑ i, (1 : ℝ) • frameMul (e i) (θ i), isLieForm_sum _ fun i _ =>
    (h.isLieForm_frameMul i Subset.rfl (hθ i).1).smul _, fun x hx => ?_⟩
  rw [covariantExtDeriv_sum_smul_apply _ _
    (fun i _ => h.isLieForm_frameMul i Subset.rfl (hθ i).1) hx,
    ← h.sum_frameMul_frameCoord hx (hη x hx).2, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_smul, h.covariantExtDeriv_frameMul i hx
    (((hθ i).1 x hx).differentiableWithinAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [frameMul_apply, frameMul_apply, (hθ i).2 x hx]

variable {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- **Primitives on open stars.**  For a connection with local frames and a system of frames on
any triangulation, every form of positive degree on the open star of a face that the covariant
derivative annihilates is a covariant derivative there. -/
theorem IsReidemeisterTorsion.IsFrameSystem.isPrimitiveSet_openStar
    (hFS : IsFrameSystem A B T e g) (hA : HasLocalFrames A B r)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) : IsPrimitiveSet A (openStarB T s) := by
  have := T.toHomeomorph.t2Space
  have := contractibleSpace_openStar T hs
  have := sigmaCompactSpace_openStar T s
  exact (hFS.isParallelFrameOn hA hs).isPrimitiveSet_of_contractibleSpace (isOpen_openStar T s)

end Primitives

end

end Gauge
