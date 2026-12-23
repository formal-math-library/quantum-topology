/-
Systems of frames of a flat connection and its holonomy.
-/
import Canon.Lemmas.Gauge.Holonomy.AdjointRotation
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SimplexLift
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.Covering.GaugeClassesFinite

/-!
# Systems of frames and the adjoint holonomy

The transition matrices of a system of frames of a flat `SU(2)`-connection on a triangulation are,
up to an orthogonal change of the frames, those of the local system of the adjoint holonomy.

## Main results

* `Gauge.IsTransport.parallelLift_target`: parallel lifts along a path are conjugated by the
  transport.
* `Gauge.IsTransport.exists_transition_eq`: transition matrices are the transports of the edges
  between the least vertices.
* `Gauge.IsTransport.exists_transition_eq_twistRepresentation`: they are the local system of the
  adjoint holonomy, up to an orthogonal change of the frames.
* `Gauge.IsTransport.value_eq_value_twistRepresentation`: hence the two torsions are equal.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Filter IsReidemeisterTorsion

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} {r : ℕ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- A parallel section conjugated by a primitive is locally constant. -/
theorem IsParallelFrameOn.eventually_conj_eq {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    {U : Set M} {e : Fin r → M → Matrix (Fin 2) (Fin 2) ℂ}
    {h : M → specialUnitaryGroup (Fin 2) ℂ} (he : IsParallelFrameOn A B U e) (hU : IsOpen U)
    (hh : IsPrimitiveOn A U h) (i : Fin r) {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, (h y : Matrix (Fin 2) (Fin 2) ℂ) * e i y *
        star (h y : Matrix (Fin 2) (Fin 2) ℂ) =
      (h x : Matrix (Fin 2) (Fin 2) ℂ) * e i x * star (h x : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hq := fun y (hy : y ∈ U) =>
    (hh.hasMFDerivAt hy).mul' ((he.contMDiffAt i y hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hd := fun y (hy : y ∈ U) => mfderiv_mul_star_apply
    (hh.hasMFDerivAt hy).mdifferentiableAt
    (show MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * e i z) y from (hq y hy).mdifferentiableAt)
  refine Manifold.eventually_eq_of_mfderiv_eq_zero (I := I) hU (fun y hy => (hd y hy).1)
    (fun y hy => ContinuousLinearMap.ext fun v => ((hd y hy).2 v).trans ?_) hx
  have h1 : NormedSpace.fromTangentSpace ((h y : Matrix (Fin 2) (Fin 2) ℂ) * e i y)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ) * e i z) y v) =
      (h y : Matrix (Fin 2) (Fin 2) ℂ) * e i y * A y ![v] := by
    refine (congrArg (fun L : TangentSpace I y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      (hq y hy).mfderiv).trans ?_
    change (h y : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (e i y)
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (e i) y v) +
      NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) y v) * e i y = _
    rw [he.deriv_eq i y hy v, hh.deriv_eq y hy v]
    noncomm_ring
  rw [hh.deriv_eq y hy v, h1, star_mul, star_connection_apply]
  simp only [neg_mul, mul_neg, mul_assoc, neg_add_cancel]
  rfl

/-- **Parallel lifts along a path are conjugated by the transport.** -/
theorem IsTransport.parallelLift_target (hA : A.IsFlat) (hτ : IsTransport A τ) {a b : M}
    (q : Path a b) {σ : unitInterval → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : IsParallelLift A (traceForm 2) r q univ σ) :
    σ 1 = (((τ.toFun q)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * σ 0 *
      star (((τ.toFun q)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  set F : unitInterval → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    (τ.toFun (q.subpath 0 t) : Matrix (Fin 2) (Fin 2) ℂ) * σ t *
      star (τ.toFun (q.subpath 0 t) : Matrix (Fin 2) (Fin 2) ℂ) with hF
  have hloc : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨U, hU, htU, e, he, c, hc⟩ := hσ t (mem_univ t)
    obtain ⟨V, h, hV, -, htV, hh⟩ := exists_isPrimitiveOn A hA (q t)
    rw [nhdsWithin_univ] at hc
    have hW : IsOpen (U ∩ V) := hU.inter hV
    have he' := fun i => (he.mono inter_subset_left).eventually_conj_eq hW
      (hh.mono inter_subset_right) i ⟨htU, htV⟩
    have hmem : ∀ᶠ s in 𝓝 t, ∀ z ∈ uIcc t s, q z ∈ U ∩ V :=
      (tendsto_const_nhds.uIcc tendsto_id).eventually (eventually_smallSets_forall.2
        (q.continuous.continuousAt.eventually (hW.mem_nhds ⟨htU, htV⟩)))
    filter_upwards [hc, hmem, q.continuous.continuousAt.eventually (eventually_all.2 he')]
      with s hs hsm hse
    have hp : τ.toFun (q.subpath t s) = (h (q t))⁻¹ * h (q s) := by
      refine hτ hV hh _ fun z => ?_
      have : q.subpath t s z ∈ range (q.subpath t s) := ⟨z, rfl⟩
      rw [Path.range_subpath] at this
      obtain ⟨w, hw, hwz⟩ := this
      exact hwz ▸ (hsm w hw).2
    have ht0 : σ t = ∑ i, c i • e i (q t) := hc.self_of_nhds
    simp only [hF, ← τ.map_subpath_mul q 0 t s, hp, hs, ht0, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
    have hu := Matrix.mem_unitaryGroup_iff'.1
      (Matrix.mem_specialUnitaryGroup_iff.1 (h (q t)).2).1
    have key : star (h (q t) : Matrix (Fin 2) (Fin 2) ℂ) * ((h (q s) : Matrix (Fin 2) (Fin 2) ℂ) *
        e i (q s) * star (h (q s) : Matrix (Fin 2) (Fin 2) ℂ)) *
          (h (q t) : Matrix (Fin 2) (Fin 2) ℂ) = e i (q t) := by
      rw [hse i]
      simp only [← mul_assoc, hu, one_mul]
      rw [mul_assoc, hu, mul_one]
    simp only [Submonoid.coe_mul, coe_inv_specialUnitaryGroup, star_mul, star_star]
    rw [← key]
    simp only [mul_assoc]
  have hF0 : F 0 = σ 0 := by
    simp only [hF, Path.subpath_self, τ.map_refl, Submonoid.coe_one, star_one, one_mul, mul_one]
  have hF1 : F 1 = (τ.toFun q : Matrix (Fin 2) (Fin 2) ℂ) * σ 1 *
      star (τ.toFun q : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [hF, Path.subpath_zero_one, PathTransport.map_cast]
  have h1 := hloc.apply_eq_of_preconnectedSpace 1 0
  rw [hF1, hF0] at h1
  have hu := (Matrix.mem_specialUnitaryGroup_iff.1 (τ.toFun q).2).1
  rw [coe_inv_specialUnitaryGroup, star_star, ← h1]
  simp only [mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hu, mul_one]
  rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.1 hu, one_mul]

variable {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ}

/-- **Transition matrices and transport.**  In suitable orthonormal coordinates at the least
vertices of the faces, the transition matrix of the faces `s ⊆ s'` is the adjoint matrix of the
transport of the edge from the least vertex of `s'` to the least vertex of `s`. -/
theorem IsTransport.exists_transition_eq (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hFS : IsFrameSystem A (traceForm 2) T e g) :
    ∃ P : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ s ∈ faces T, (P s)ᵀ * P s = 1) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → ∀ (hs : s.Nonempty) (hs' : s'.Nonempty)
        (h : {s'.min' hs', s.min' hs} ∈ T.complex.faces),
        g s s' = (P s')ᵀ * adjointMatrix (τ.toFun (T.edgePath h)) * P s := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ => 1, fun _ _ => by simp, fun _ _ _ _ _ hs _ _ => ?_⟩
    exact isEmptyElim (T.vertex (hs.choose))
  obtain ⟨x₀⟩ := hM
  have hL : HasLocalFrames A (traceForm 2) 3 := fun x => exists_isParallelFrameOn A hA x
  let f : (Fin T.numVertices → ℝ) → M := fun y =>
    if h : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, h⟩ else x₀
  have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
  obtain ⟨σ, hσ, hg⟩ := hFS.exists_faceLift hL hf
  set pt : Fin T.numVertices → Fin T.numVertices → ℝ := fun v => Pi.single v 1 with hpt
  let P : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ := fun s =>
    if hs : s.Nonempty then
      Matrix.of fun k j => traceForm 2 (suTwoFrame k) (σ s j (pt (s.min' hs)))
    else 1
  have hP : ∀ s ∈ faces T, (P s)ᵀ * P s = 1 := by
    intro s hs
    have hne := nonempty_of_mem_faces hs
    have hy : pt (s.min' hne) ∈ AbstractSimplicialComplex.closedFace s :=
      AbstractSimplicialComplex.single_mem_closedFace (Finset.min'_mem s hne)
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← (hσ s hs).2 _ hy i j]
    conv_rhs => rw [← sum_traceForm_suTwoFrame_smul (((hσ s hs).1 i).mem_span hy),
      ← sum_traceForm_suTwoFrame_smul (((hσ s hs).1 j).mem_span hy),
      bilin_sum_smul_sum_smul (fun k l => by
        rw [traceForm_apply, ← Complex.neg_re, suTwoFrame_orthonormal]; split_ifs <;> simp)]
    simp only [P, dif_pos hne]
    rfl
  refine ⟨P, hP, fun s hs s' hs' hss hne hne' h => ?_⟩
  set v := s.min' hne with hv
  set v' := s'.min' hne' with hv'
  set K := AbstractSimplicialComplex.closedFace s'
  set p := T.complex.linePath (T.complex.vertex v') (T.complex.vertex v)
    (T.segment_vertex_mem_realization h) with hp
  set b := τ.toFun (T.edgePath h) with hb
  have hpK : MapsTo (fun t => (p t : Fin T.numVertices → ℝ)) univ K := fun t _ =>
    T.linePath_vertex_mem_closedFace _ (Finset.min'_mem s' hne') (hss (Finset.min'_mem s hne)) t
  have hstep : ∀ i, σ s' i (pt v) = (((b⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * σ s' i (pt v') *
        star (((b⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro i
    have hlift := ((((hσ s' hs').1 i).comp
      (continuous_subtype_val.comp p.continuous).continuousOn hpK).congr_map
        (γ' := fun t => T.edgePath h t) fun t _ => (hf (p t)).symm)
    have hend := hτ.parallelLift_target hA (T.edgePath h) hlift
    simpa [Function.comp_def, hp, hpt, AbstractSimplicialComplex.coe_vertex] using hend
  have hmain : P s = adjointMatrix (b⁻¹ : specialUnitaryGroup (Fin 2) ℂ) * P s' * g s s' := by
    ext k j
    simp only [P, dif_pos hne, dif_pos hne', ← hv, ← hv', Matrix.of_apply, Matrix.mul_apply]
    rw [hg s hs s' hs' hss _
      (AbstractSimplicialComplex.single_mem_closedFace (Finset.min'_mem s hne)) j]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, hstep i, traceForm_suTwoFrame_conj _ (((hσ s' hs').1 i).mem_span
      (AbstractSimplicialComplex.single_mem_closedFace (Finset.min'_mem s' hne')))]
  rw [hmain, coe_inv_specialUnitaryGroup, adjointMatrix_star]
  simp only [← mul_assoc]
  rw [mul_assoc (P s')ᵀ (adjointMatrix _), adjointMatrix_mul_transpose, mul_one, hP s' hs',
    one_mul]

/-- **The local system of the adjoint holonomy.**  The transition matrices of a system of frames
are, up to an orthogonal change of the frames, those of the adjoint holonomy. -/
theorem IsTransport.exists_transition_eq_twistRepresentation (hA : A.IsFlat)
    (hτ : IsTransport A τ) (hFS : IsFrameSystem A (traceForm 2) T e g) {x₀ : M}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ Q : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ s ∈ faces T, (Q s)ᵀ * Q s = 1) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g s s' = (Q s')ᵀ *
        twistRepresentation T (adjointRepresentation.comp (τ.holonomyHom x₀)) γ s s' * Q s := by
  classical
  obtain ⟨P, hP, hg⟩ := hτ.exists_transition_eq hA hFS
  choose p hp using fun x : M => Quotient.exists_rep (γ x)
  let R : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ := fun s =>
    if hs : s.Nonempty then adjointMatrix (τ.toFun (p (T.vertex (s.min' hs)))) else 1
  have hR : ∀ s, (R s)ᵀ * R s = 1 := fun s => by
    unfold R
    split_ifs with hs
    · exact mul_eq_one_comm.1 (adjointMatrix_mul_transpose _)
    · simp
  refine ⟨fun s => R s * P s, fun s hs => ?_, fun s hs s' hs' hss => ?_⟩
  · rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (R s)ᵀ, hR, one_mul, hP s hs]
  have hne := nonempty_of_mem_faces hs
  have hne' := nonempty_of_mem_faces hs'
  have h := T.pair_mem_faces (mem_faces.1 hs') (Finset.min'_mem s' hne')
    (hss (Finset.min'_mem s hne))
  set v := s.min' hne with hv
  set v' := s'.min' hne' with hv'
  have hloop : τ.holonomyHom x₀ (T.edgeLoop γ v' v) = (τ.toFun (p (T.vertex v')) *
      τ.toFun (T.edgePath h) * (τ.toFun (p (T.vertex v)))⁻¹)⁻¹ := by
    have hpm : ∀ x, γ x = Path.Homotopic.Quotient.mk (p x) := fun x => (hp x).symm
    rw [T.edgeLoop_of_mem γ h, hpm, hpm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      PathTransport.holonomyHom_mk, τ.map_trans, τ.map_trans, τ.toFun_symm]
  have htw : twistRepresentation T (adjointRepresentation.comp (τ.holonomyHom x₀)) γ s s' =
      R s' * adjointMatrix (τ.toFun (T.edgePath h)) * (R s)ᵀ := by
    unfold twistRepresentation
    rw [dif_pos ⟨hne, hne'⟩, MonoidHom.comp_apply, coe_adjointRepresentation, ← hv, ← hv', hloop,
      coe_inv_specialUnitaryGroup, adjointMatrix_star, Matrix.transpose_transpose,
      adjointMatrix_mul, adjointMatrix_mul, coe_inv_specialUnitaryGroup, adjointMatrix_star]
    simp only [R, dif_pos hne, dif_pos hne']
    rfl
  rw [htw, hg s hs s' hs' hss hne hne' h, Matrix.transpose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (R s')ᵀ (R s'), hR, one_mul, ← mul_assoc (R s)ᵀ (R s), hR, one_mul]

/-- The torsion value of a system of frames is that of the local system of the adjoint
holonomy. -/
theorem IsTransport.value_eq_value_twistRepresentation (hA : A.IsFlat)
    (hτ : IsTransport A τ) (hFS : IsFrameSystem A (traceForm 2) T e g) {x₀ : M}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    value (k := 0) (faces T) g 0 = value (k := 0) (faces T)
      (twistRepresentation T (adjointRepresentation.comp (τ.holonomyHom x₀)) γ) 0 := by
  obtain ⟨Q, hQ, hg⟩ := hτ.exists_transition_eq_twistRepresentation hA hFS γ
  exact value_frameChange _ _ _ Q hQ hg

/-- The Laplacians of a system of frames and of the local system of the adjoint holonomy have the
same determinants. -/
theorem IsTransport.det_laplacian_eq_twistRepresentation (hA : A.IsFlat)
    (hτ : IsTransport A τ) (hFS : IsFrameSystem A (traceForm 2) T e g) {x₀ : M}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (q : ℕ) :
    (laplacian (faces T) g q).det = (laplacian (faces T)
      (twistRepresentation T (adjointRepresentation.comp (τ.holonomyHom x₀)) γ) q).det := by
  obtain ⟨Q, hQ, hg⟩ := hτ.exists_transition_eq_twistRepresentation hA hFS γ
  exact det_laplacian_frameChange _ _ _ Q hQ hg q

end

end Gauge
