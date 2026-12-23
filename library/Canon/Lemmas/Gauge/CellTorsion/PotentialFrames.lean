/-
Systems of frames from potentials of the parallel transport on the open stars of the vertices.
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointRotation
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Gauge.TorsionExistence.StarFrames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.InnerProduct
import Canon.Lemmas.FundamentalGroup.FramedCover
import Canon.Lemmas.Triangulation.TwistedBoundary

/-!
# Frames with the transports of edges as transitions

The open star of a vertex is simply connected, so the transport of a flat `SU(2)`-connection has a
potential there, which is a primitive and gives a parallel frame equal to a fixed one at the
vertex.  When each face takes the frame of one of its vertices, the transition matrix of two faces
is the adjoint matrix of the transport along the edge between their vertices, backwards.

* `Gauge.IsTransport.isPrimitiveOn_of_isPotentialOn`: potentials on open sets are primitives.
* `Gauge.IsPrimitiveOn.isParallelFrameOn`: the frame of a primitive.
* `Gauge.IsTransport.exists_isFrameSystem_edgePath`: the system of frames.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set IsReidemeisterTorsion

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)} {U : Set M}
  {h : M → specialUnitaryGroup (Fin 2) ℂ}

/-- A potential of the transport on an open set is a primitive of the connection. -/
theorem IsTransport.isPrimitiveOn_of_isPotentialOn (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hU : IsOpen U) (hh : τ.IsPotentialOn U h) : IsPrimitiveOn A U h := by
  have : LocallyPathConnectedSpace H :=
    I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  have key : ∀ x ∈ U, ∃ W, x ∈ W ∧ IsPrimitiveOn A W h := by
    intro x hx
    obtain ⟨V, f, hV, -, hxV, hf⟩ := exists_isPrimitiveOn A hA x
    set W := pathComponentIn (U ∩ V) x
    have hW : IsOpen W := (hU.inter hV).pathComponentIn x
    obtain ⟨c, hc⟩ := ((hτ hV hf).mono (pathComponentIn_subset.trans inter_subset_right)
      : τ.IsPotentialOn W f).exists_const_mul (hh.mono (pathComponentIn_subset.trans
        inter_subset_left)) (isPathConnected_pathComponentIn ⟨hx, hxV⟩)
    refine ⟨W, mem_pathComponentIn_self ⟨hx, hxV⟩,
      ((hf.mono (pathComponentIn_subset.trans inter_subset_right)).const_mul c
        ).congr_of_eventuallyEq fun y hy => ?_⟩
    filter_upwards [hW.mem_nhds hy] with z hz using hc z hz
  choose W hxW hW using key
  exact ⟨fun x hx => (hW x hx).contMDiffAt x (hxW x hx),
    fun x hx => (hW x hx).deriv_eq x (hxW x hx)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A primitive gives a parallel frame, orthonormal for every positive multiple of
`-Re tr (X Y)`. -/
theorem IsPrimitiveOn.isParallelFrameOn (hh : IsPrimitiveOn A U h) {c : ℝ} (hc : 0 < c)
    (hB : ∀ X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 2) ℂ)),
        B X Y = c * traceForm 2 X Y) :
    IsParallelFrameOn A B U fun j y => (Real.sqrt c)⁻¹ •
      (star (h y : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
        (h y : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hk : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  have hconj := fun y => suTwoFrame_conj (g := (h y : Matrix (Fin 2) (Fin 2) ℂ))
    (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 (h y).2).1)
    (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 (h y).2).1)
  have hd : ∀ (j : Fin 3), ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun y => star (h y : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
        (h y : Matrix (Fin 2) (Fin 2) ℂ)) x := fun j x hx =>
    (((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.mul
      contDiff_const).mul contDiff_id).comp_contMDiffAt (hh.contMDiffAt x hx)
  refine ⟨fun j x hx =>
      (contMDiffAt_const (I' := 𝓘(ℝ, ℝ)) (c := (Real.sqrt c)⁻¹)).smul (hd j x hx),
    fun j x _ => Submodule.smul_mem _ _ ((hconj x).1 j), fun j x hx v => ?_, fun x _ i j => ?_,
    fun x _ Y hY => ?_⟩
  · have hs : HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun y => star (h y : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j) x _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) (h x : Matrix (Fin 2) (Fin 2) ℂ)).star.mul_const'
        (suTwoFrame j)).hasMFDerivAt.comp x (hh.hasMFDerivAt hx)
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      ((hs.mul' (hh.hasMFDerivAt hx)).const_smul (Real.sqrt c)⁻¹).mfderiv).trans ?_
    change (Real.sqrt c)⁻¹ • ((star (h x : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j) *
        NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v) +
      star (NormedSpace.fromTangentSpace (h x : Matrix (Fin 2) (Fin 2) ℂ)
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
            (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v)) * suTwoFrame j *
        (h x : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [hh.deriv_eq x hx v, star_mul, star_connection_apply, smul_mul_assoc, mul_smul_comm,
      ← smul_sub]
    congr 1
    noncomm_ring
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hB _ ((hconj x).1 i) _ ((hconj x).1 j), (hconj x).2.1 i j]
    split_ifs
    · linear_combination hk
    · ring
  · conv_rhs => rw [← (hconj x).2.2 Y hY]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul,
      hB _ ((hconj x).1 i) _ hY]
    congr 1
    linear_combination traceForm 2 (star (h x : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame i *
      (h x : Matrix (Fin 2) (Fin 2) ℂ)) Y * hk

/-- The conjugates of the frame of a product in the frame of the second factor. -/
theorem star_mul_suTwoFrame_mul (a b : specialUnitaryGroup (Fin 2) ℂ) (j : Fin 3) :
    star ((a * b : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
        ((a * b : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ i, adjointMatrix ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j •
        (star (b : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame i *
          (b : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have e : ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
      star ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ∑ i, adjointMatrix ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j •
        suTwoFrame i :=
    (sum_traceForm_suTwoFrame_smul (conj_suTwoFrame_mem_span a⁻¹ j)).symm
  calc _ = star (b : Matrix (Fin 2) (Fin 2) ℂ) *
        (((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
          star ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) *
        (b : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Submonoid.coe_mul, star_mul, coe_inv_specialUnitaryGroup, star_star, mul_assoc]
    _ = _ := by simp only [e, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

namespace IsReidemeisterTorsion

variable {T : TriangulationB M}

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The open star of a vertex is simply connected. -/
theorem isSimplyConnected_openStarB_singleton (T : TriangulationB M) (v : Fin T.numVertices) :
    IsSimplyConnected (openStarB T {v}) := by
  set p : Fin T.numVertices → ℝ := Pi.single v 1
  set S : Set (Fin T.numVertices → ℝ) := {x | x ∈ T.complex.stdRealization ∧ x v ≠ 0}
  have hs : StarConvex ℝ p S := by
    rintro x ⟨hx, hxv⟩ a b ha hb hab
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    have hvt : v ∈ t := by_contra fun hn => hxv (hxt.2 v hn)
    refine ⟨AbstractSimplicialComplex.closedFace_subset_realization T.complex ht
      (AbstractSimplicialComplex.convex_closedFace t
        (AbstractSimplicialComplex.single_mem_closedFace hvt) hxt ha hb hab), ?_⟩
    have h1 : 0 < x v := lt_of_le_of_ne (hxt.1.1 v) (Ne.symm hxv)
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rcases ha.lt_or_eq with hpos | rfl
    · positivity
    · rw [show b = 1 by linarith]; linarith
  have hp : p ∈ S := ⟨by
    simpa [p, AbstractSimplicialComplex.coe_vertex] using (T.complex.vertex v).2, by simp [p]⟩
  have e : openStarB T {v} =
      (Subtype.val ∘ T.toHomeomorph.symm : M → Fin T.numVertices → ℝ) ⁻¹' S := by
    ext x
    simp only [openStarB, Homeomorph.image_eq_preimage_symm, S, mem_preimage, mem_ofPred_eq,
      Function.comp_apply, Finset.mem_singleton, forall_eq]
    exact ⟨fun hx => ⟨(T.toHomeomorph.symm x).2, hx⟩, fun hx => hx.2⟩
  rw [e]
  exact hs.isSimplyConnected_preimage
    (Topology.IsEmbedding.subtypeVal.comp T.toHomeomorph.symm.isEmbedding) hp
    fun x hx => ⟨T.toHomeomorph ⟨x, hx.1⟩, by simp⟩

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A point of an edge with weight at one of its ends lies in the open star of that end. -/
theorem edgePath_mem_openStarB {v w : Fin T.numVertices} (hvw : {v, w} ∈ T.complex.faces)
    (t : unitInterval) (u : Fin T.numVertices)
    (ht : (1 - (t : ℝ)) * (if u = v then 1 else 0) + (t : ℝ) * (if u = w then 1 else 0) ≠ 0) :
    T.edgePath hvw t ∈ openStarB T {u} := by
  refine mem_image_of_mem T.toHomeomorph fun z hz => ?_
  obtain rfl := Finset.mem_singleton.1 hz
  simpa [AbstractSimplicialComplex.linePath_apply, AbstractSimplicialComplex.coe_vertex,
    Pi.single_apply] using ht

end IsReidemeisterTorsion

/-- **Frames with transports of edges as transitions.**  If each face has a chosen vertex, some
system of frames has as transition matrix of two faces the adjoint matrix of the inverse of the
transport along the edge between their vertices. -/
theorem IsTransport.exists_isFrameSystem_edgePath (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B) (T : TriangulationB M)
    (top : Finset (Fin T.numVertices) → Fin T.numVertices) (htop : ∀ s ∈ faces T, top s ∈ s) :
    ∃ (e : Finset (Fin T.numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ),
      IsFrameSystem A B T e g ∧ ∀ s s', ∀ h : {top s, top s'} ∈ T.complex.faces,
        g s s' = adjointMatrix ((τ.toFun (T.edgePath h))⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
  classical
  have : LocallyPathConnectedSpace H :=
    I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨c, hc, hBc⟩ := exists_pos_forall_eq_mul_traceForm hB
  have hpot : ∀ v, ∃ h : M → specialUnitaryGroup (Fin 2) ℂ,
      τ.IsPotentialOn (openStarB T {v}) h ∧ h (T.vertex v) = 1 := fun v => by
    have : SimplyConnectedSpace (openStarB T {v}) := isSimplyConnected_openStarB_singleton T v
    obtain ⟨f, hf⟩ := τ.exists_isPotentialOn (openStarB T {v})
    exact ⟨_, hf.const_mul (f (T.vertex v))⁻¹, inv_mul_cancel _⟩
  choose h hh h1 using hpot
  let e : Finset (Fin T.numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ := fun s j =>
    (openStarB T s).indicator fun y => (Real.sqrt c)⁻¹ •
      (star (h (top s) y : Matrix (Fin 2) (Fin 2) ℂ) * suTwoFrame j *
        (h (top s) y : Matrix (Fin 2) (Fin 2) ℂ))
  refine ⟨e, fun s s' => if hf : {top s, top s'} ∈ T.complex.faces then
    adjointMatrix ((τ.toFun (T.edgePath hf))⁻¹ : specialUnitaryGroup (Fin 2) ℂ) else 1,
    ⟨fun s hs => ?_, fun s hs s' hs' hss x hx j => ?_⟩, fun s s' hf => dif_pos hf⟩
  · have hsub : openStarB T s ⊆ openStarB T {top s} :=
      openStar_anti T (Finset.singleton_subset_iff.2 (htop s hs))
    have hF := ((hτ.isPrimitiveOn_of_isPotentialOn hA (isOpen_openStar T _)
      (hh (top s))).isParallelFrameOn hc hBc).mono hsub
    have horth : ∀ x ∈ openStarB T s, ∀ i j, B (e s i x) (e s j x) =
        if i = j then 1 else 0 := fun x hx i j => by
      simp only [e, indicator_of_mem hx]
      exact hF.orthonormal x hx i j
    refine ⟨?_, le_antisymm ?_ fun f hf => ?_, horth⟩
    · obtain ⟨x, hx⟩ := openStar_nonempty T hs
      refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
      have h2 := bilin_sum_smul (horth x hx) a i
      rw [show ∑ l, a l • e s l x = 0 by simpa using congrFun ha x, map_zero] at h2
      exact h2.symm
    · rw [Submodule.span_le, range_subset_iff]
      exact fun i => hF.indicator_mem_parallelSections (isOpen_openStar T s) Subset.rfl i
    · obtain ⟨a, rfl⟩ := hF.exists_eq_sum_smul (isOpen_openStar T s)
        (isPreconnected_openStar T hs) Subset.rfl hf
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set a := top s
  set b := top s'
  have habs : {a, b} ⊆ s' :=
    Finset.insert_subset (hss (htop s hs)) (Finset.singleton_subset_iff.2 (htop s' hs'))
  have hf : {a, b} ∈ T.complex.faces :=
    T.down_closed s' (mem_faces.1 hs') _ habs (Finset.insert_nonempty _ _)
  set p := T.edgePath hf
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hzero : (half : ℝ) = 1 / 2 := rfl
  have hfst : ∀ t : unitInterval, t ≤ half → p t ∈ openStarB T {a} := fun t ht =>
    edgePath_mem_openStarB hf t a (by
      have := (Subtype.coe_le_coe.2 ht).trans_eq hzero
      rw [if_pos rfl]; split_ifs <;> linarith)
  have hsnd : ∀ t : unitInterval, half ≤ t → p t ∈ openStarB T {b} := fun t ht =>
    edgePath_mem_openStarB hf t b (by
      have := hzero.symm.trans_le (Subtype.coe_le_coe.2 ht)
      rw [if_pos rfl]; split_ifs <;> linarith)
  have hsub : ∀ (r r' : unitInterval) (v : Fin T.numVertices), r ≤ r' →
      (∀ t ∈ Icc r r', p t ∈ openStarB T {v}) → ∀ t, p.subpath r r' t ∈ openStarB T {v} :=
    fun r r' v hr hv t => by
      have ht : p.subpath r r' t ∈ range (p.subpath r r') := mem_range_self t
      rw [Path.range_subpath_of_le p r r' hr] at ht
      obtain ⟨z, hz, hzt⟩ := ht
      exact hzt ▸ hv z hz
  have hk : τ.toFun p = h a (p half) * (h b (p half))⁻¹ := by
    have e1 := hh a _ (hsub 0 half a unitInterval.nonneg' fun t ht => hfst t ht.2)
    have e2 := hh b _ (hsub half 1 b unitInterval.le_one' fun t ht => hsnd t ht.1)
    have e := τ.map_subpath_mul p 0 half 1
    rw [Path.subpath_zero_one, PathTransport.map_cast, e1, e2, p.source, p.target, h1, h1] at e
    rw [← e]
    group
  have hmid : p half ∈ openStarB T {a, b} :=
    mem_image_of_mem T.toHomeomorph fun v hv => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · obtain ⟨y, hy, hye⟩ := hfst half le_rfl
        exact T.toHomeomorph.injective hye ▸ hy a (Finset.mem_singleton_self a)
      · rw [Finset.mem_singleton.1 hv]
        obtain ⟨y, hy, hye⟩ := hsnd half le_rfl
        exact T.toHomeomorph.injective hye ▸ hy b (Finset.mem_singleton_self b)
  have hpc : IsPathConnected (openStarB T {a, b}) :=
    (isOpen_openStar T _).isConnected_iff_isPathConnected.1
      ⟨⟨_, hmid⟩, isPreconnected_openStar T (mem_faces.2 hf)⟩
  obtain ⟨k, hk'⟩ := ((hh b).mono (openStar_anti T (by simp))).exists_const_mul
    ((hh a).mono (openStar_anti T (by simp))) hpc
  have hkp : k = τ.toFun p := by rw [hk, hk' _ hmid, mul_inv_cancel_right]
  have hxab : x ∈ openStarB T {a, b} := openStar_anti T habs hx
  have hxs : x ∈ openStarB T s := openStar_anti T hss hx
  simp only [e, indicator_of_mem hx, indicator_of_mem hxs, a, b] at hk' hkp hf ⊢
  rw [hk' x hxab, hkp, star_mul_suTwoFrame_mul, Finset.smul_sum, dif_pos hf]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end

end Gauge
