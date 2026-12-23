/-
Chains of simplices with coefficients in the frames of a connection.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Coefficients
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.FaceFrames

/-!
# Chains with coefficients in frames

The chains of a triangulation with coefficients in the local system of a connection have their
coefficients at the least vertices of the simplices.  The frames of a system over the closed
simplices give other coordinates for them.  In these the boundary is given by the transition
matrices, and the straightening of small simplices by the matrices between the frames of two
triangulations.

## Main definitions

* `Gauge.TorsionInvariance.frameEquiv`: the change of coordinates at a simplex.
* `Gauge.TorsionInvariance.nearSimplex`: the simplex on the nearest vertices of the corners of a
  small simplex.

## Main results

* `Gauge.TorsionInvariance.simplexBdry_frameEquiv`: boundaries in frames.
* `Gauge.TorsionInvariance.retract_frameEquiv`: the straightening in frames.
-/

noncomputable section

namespace Gauge

open scoped Manifold ContDiff Topology Matrix

open Set IsReidemeisterTorsion SpineCalculus.Singular SingularSubdivision

open AbstractSimplicialComplex (closedFace)

set_option maxSynthPendingDepth 3

namespace TorsionInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r k : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  (hA : HasLocalFrames A B r) {ε : Fin r → 𝔸}
  (hε : ∀ i, ε i ∈ Submodule.span ℝ (lieAlgebra G))
  (hεo : ∀ i j, B (ε i) (ε j) = if i = j then 1 else 0)
  (hεs : ∀ Y ∈ Submodule.span ℝ (lieAlgebra G), ∑ i, B (ε i) Y • ε i = Y)

section Frames

variable {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {Λ : ∀ S : T.faces, Fin r → closedFace S.1 → 𝔸} (hFS : IsFrameSystem A B T e g)
  (hΛ : IsFaceFrame A B T e Λ)

/-- A simplex as a face. -/
abbrev simplexFace (s : T.Simplex k) : T.faces := ⟨s.1, s.2.1⟩

/-- The values of the extended frame at the least vertex of a simplex, in the coordinates of the
basis of the Lie algebra. -/
def frameMatrix (B : LinearMap.BilinForm ℝ 𝔸) (ε : Fin r → 𝔸)
    (Λ : ∀ S : T.faces, Fin r → closedFace S.1 → 𝔸) (s : T.Simplex k) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => B (ε i) (Λ (simplexFace s) j (corner T (simplexFace s) (s.vertex 0)))

include hFS hΛ hεo hεs in
/-- The frame matrix is orthogonal. -/
theorem frameMatrix_transpose_mul (s : T.Simplex k) :
    (frameMatrix B ε Λ s)ᵀ * frameMatrix B ε Λ s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply,
    ← hΛ.orthonormal hFS (simplexFace s) (corner T (simplexFace s) (s.vertex 0)) i j,
    ← hεs _ ((hΛ.isParallelLift (simplexFace s) i).mem_span (mem_univ _)),
    ← hεs _ ((hΛ.isParallelLift (simplexFace s) j).mem_span (mem_univ _)),
    bilin_sum_smul_sum_smul hεo]
  rfl

/-- The coefficients in the frame of a simplex as coefficients at its least vertex. -/
def frameEquiv (s : T.Simplex k) : (Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ) :=
  Matrix.toLin'OfInv (frameMatrix_transpose_mul hεo hεs hFS hΛ s)
    (mul_eq_one_comm.1 (frameMatrix_transpose_mul hεo hεs hFS hΛ s))

/-- The value at the least vertex of a lift with given coefficients in the frame. -/
theorem frameEquiv_sum (s : T.Simplex k) (u : Fin r → ℝ) :
    frameEquiv hεo hεs hFS hΛ s u = fun i => B (ε i)
      (∑ j, u j • Λ (simplexFace s) j (corner T (simplexFace s) (s.vertex 0))) := by
  funext i
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm (u _)]
  rfl

include hA in
/-- The value of a lift at the least vertex, from its coefficients in the frame. -/
theorem frameEquiv_bilin (s : T.Simplex k) {L : closedFace s.1 → 𝔸}
    (hL : IsParallelLift A B r (faceMap T (simplexFace s)) univ L) (y : closedFace s.1) :
    frameEquiv hεo hεs hFS hΛ s (fun j => B (Λ (simplexFace s) j y) (L y)) =
      fun i => B (ε i) (L (corner T (simplexFace s) (s.vertex 0))) := by
  rw [frameEquiv_sum, ← hΛ.eq_sum hA hFS hL]

/-- The singular simplex of a simplex runs through its closed face. -/
theorem toSingular_eq_comp (s : T.Simplex k) : (s.toSingular : C(Splx k, M)) =
    (faceMap T (simplexFace s)).comp (affineIn (AbstractSimplicialComplex.convex_closedFace _)
      (corner T (simplexFace s) ∘ s.vertex)) :=
  (cornerSimplex_vertex T (S := simplexFace s) (fun i => s.vertex_mem i) fun _ => rfl).symm

omit [FiniteDimensional ℝ 𝔸] [I.Boundaryless] in
/-- A lift over a closed simplex gives one over the singular simplex. -/
theorem isParallelLift_toSingular (s : T.Simplex k) {L : closedFace s.1 → 𝔸}
    (hL : IsParallelLift A B r (faceMap T (simplexFace s)) univ L) :
    IsParallelLift A B r (s.toSingular : C(Splx k, M)) univ
      (L ∘ affineIn (AbstractSimplicialComplex.convex_closedFace _)
        (corner T (simplexFace s) ∘ s.vertex)) := by
  rw [toSingular_eq_comp]
  exact hL.comp (ContinuousMap.continuous _).continuousOn fun _ _ => mem_univ _

/-- The transports along the edges of a simplex are read off the lifts over the closed simplex. -/
theorem parallelSystem_segment_toSingular (s : T.Simplex k) {L : closedFace s.1 → 𝔸}
    (hL : IsParallelLift A B r (faceMap T (simplexFace s)) univ L) (i j : Fin (k + 1)) :
    (parallelSystem hA hε hεo hεs).segment (convex_splx k) (s.toSingular : C(Splx k, M))
        (vertices k i) (vertices k j)
        (fun l => B (ε l) (L (corner T (simplexFace s) (s.vertex i)))) =
      fun l => B (ε l) (L (corner T (simplexFace s) (s.vertex j))) := by
  have h := parallelSystem_segment hA hε hεo hεs (convex_splx k)
    (isParallelLift_toSingular s hL) (vertices k i) (vertices k j)
  simpa only [Function.comp_apply, vertices, affineIn_vertex] using h

/-- **Boundaries in frames.**  The boundary of a simplex with its coefficients in the frames is
given by the transition matrices. -/
theorem simplexBdry_frameEquiv (s : T.Simplex (k + 1)) (u : Fin r → ℝ) :
    (parallelSystem hA hε hεo hεs).simplexBdry T k
        (Finsupp.single s (frameEquiv hεo hεs hFS hΛ s u)) =
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (s.face i)
        (frameEquiv hεo hεs hFS hΛ (s.face i) ((g (s.face i).1 s.1)ᵀ *ᵥ u)) := by
  rw [LocalSystem.simplexBdry_single]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg _ ?_)
  let L : closedFace s.1 → 𝔸 := fun y => ∑ j, u j • Λ (simplexFace s) j y
  have hL : IsParallelLift A B r (faceMap T (simplexFace s)) univ L :=
    isParallelLift_sum_smul hA (faceMap T (simplexFace s)).continuous.continuousOn Finset.univ u
      fun j _ => hΛ.isParallelLift _ j
  have hsub : (simplexFace (s.face i)).1 ⊆ (simplexFace s).1 := Finset.erase_subset _ _
  rw [frameEquiv_sum, parallelSystem_segment_toSingular hA hε hεo hεs s hL 0 (i.succAbove 0)]
  have hL' : IsParallelLift A B r (faceMap T (simplexFace (s.face i))) univ (L ∘ faceIncl T hsub) :=
    hL.comp (faceIncl T hsub).continuous.continuousOn fun _ _ => mem_univ _
  have h2 := frameEquiv_bilin hA hεo hεs hFS hΛ (s.face i) (L := L ∘ faceIncl T hsub) hL'
    (corner T (simplexFace (s.face i)) ((s.face i).vertex 0))
  rw [Function.comp_apply, faceIncl_corner T hsub ((s.face i).vertex_mem 0), s.face_vertex] at h2
  rw [← h2]
  congr 1
  funext j
  rw [hΛ.transition hA hFS hsub,
    faceIncl_corner T hsub (s.face_vertex i 0 ▸ (s.face i).vertex_mem 0)]
  exact bilin_sum_smul_sum_smul (hΛ.orthonormal hFS (simplexFace s) _) _ u

end Frames

section Retract

variable {S T : TriangulationB M} {eS : Finset (Fin S.numVertices) → Fin r → M → 𝔸}
  {gS : Finset (Fin S.numVertices) → Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {ΛS : ∀ F : S.faces, Fin r → closedFace F.1 → 𝔸} (hS : IsFrameSystem A B S eS gS)
  (hΛS : IsFaceFrame A B S eS ΛS)
  {eT : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {gT : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {ΛT : ∀ F : T.faces, Fin r → closedFace F.1 → 𝔸} (hT : IsFrameSystem A B T eT gT)
  (hΛT : IsFaceFrame A B T eT ΛT)

/-- The simplex on the nearest vertices of the corners of a small simplex. -/
def nearSimplex {σ : C(Splx k, M)} (hσ : IsSmall (nearSets T) σ)
    (hi : Function.Injective (nearTuple T σ)) : T.Simplex k :=
  ⟨(nearFace T hσ).1, (nearFace T hσ).2, by
    simp [nearFace, Finset.card_image_of_injective _ hi]⟩

/-- A point with non-zero coordinates at a set of vertices is in its open star. -/
theorem mem_openStar_of_coords {s : Finset (Fin T.numVertices)} {x : M}
    (h : ∀ v ∈ s, coords T x v ≠ 0) : x ∈ openStarB T s :=
  ⟨T.toHomeomorph.symm x, h, T.toHomeomorph.apply_symm_apply x⟩

/-- The barycentre of the standard simplex has no vanishing coordinate. -/
theorem bary_vertices_pos (k : ℕ) (i : Fin (k + 1)) : 0 < bary k (vertices k) i := by
  rw [bary_apply]
  simp only [vertices, ← Finset.mul_sum]
  have h : ∑ j : Fin (k + 1), (stdSimplex.vertex (S := ℝ) j : Splx k) i = 1 := by
    simp [Pi.single_apply]
  rw [h, mul_one]
  positivity

/-- The coordinates of a point of the straight simplex on different vertices of a face. -/
theorem affineIn_corner_apply {F : T.faces} {w : Fin (k + 1) → Fin T.numVertices}
    (hw : ∀ i, w i ∈ F.1) (hi : Function.Injective w) (p : Splx k) (i : Fin (k + 1)) :
    (affineIn (AbstractSimplicialComplex.convex_closedFace F.1) (corner T F ∘ w) p).1 (w i) =
      p i := by
  rw [coe_affineIn, Finset.sum_apply, Finset.sum_eq_single i]
  · simp [coe_corner T (hw i)]
  · intro j _ hj
    simp [coe_corner T (hw j), hi.ne hj.symm]
  · simp

/-- **The straightening in frames.**  A small simplex with its coefficients in the frames of one
triangulation is straightened to the simplex on the nearest vertices, with the coefficients in the
frames of the other. -/
theorem retract_frameEquiv (s : S.Simplex k)
    (hs : IsSmall (nearSets T) (s.toSingular : C(Splx k, M)))
    (hi : Function.Injective (nearTuple T (s.toSingular : C(Splx k, M))))
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : ∀ x ∈ openStarB S s.1, ∀ i,
      eT (nearFace T hs).1 i x = ∑ j, R i j • eS s.1 j x) (u : Fin r → ℝ) :
    (parallelSystem hA hε hεo hεs).retract T k
        (Finsupp.single s.toSingular (frameEquiv hεo hεs hS hΛS s u)) =
      ((Equiv.Perm.sign (Tuple.sort (nearTuple T (s.toSingular : C(Splx k, M)))) : ℤˣ) : ℤ) •
        Finsupp.single (nearSimplex hs hi)
          (frameEquiv hεo hεs hT hΛT (nearSimplex hs hi) (R *ᵥ u)) := by
  rw [LocalSystem.retract, Finsupp.lsum_single, dif_pos ⟨hs, hi⟩, LinearMap.smul_apply,
    LinearMap.comp_apply, Finsupp.lsingle_apply]
  refine congrArg _ (congrArg (Finsupp.single (nearSimplex hs hi)) ?_)
  set σ : C(Splx k, M) := s.toSingular with hσ
  set ℒ := parallelSystem hA hε hεo hεs
  set w := nearTuple T σ with hw
  set F := nearFace T hs with hF
  have hwF : ∀ i, w i ∈ F.1 := nearTuple_mem_nearFace T hs
  -- the lift over the given simplex
  let L : closedFace s.1 → 𝔸 := fun y => ∑ j, u j • ΛS (simplexFace s) j y
  have hL : IsParallelLift A B r (faceMap S (simplexFace s)) univ L :=
    isParallelLift_sum_smul hA (faceMap S (simplexFace s)).continuous.continuousOn Finset.univ u
      fun j _ => hΛS.isParallelLift _ j
  have hL₁ := isParallelLift_toSingular s hL
  set L₁ := L ∘ affineIn (AbstractSimplicialComplex.convex_closedFace _)
    (corner S (simplexFace s) ∘ s.vertex) with hL₁_def
  -- its extension over the straight homotopy
  obtain ⟨K, hK, hK0⟩ := exists_convexLift hA (convex_prismSet k)
    ((isCompact_stdSimplex ℝ _).prod isCompact_Icc) (straighten T k σ) (level k 0 (vertices k 0))
    (hL₁.mem_span (mem_univ (vertices k 0)))
  have hlevel : ∀ t, IsParallelLift A B r ((straighten T k σ).comp (level k t)) univ
      (K ∘ level k t) := fun t =>
    hK.comp (level k t).continuous.continuousOn fun _ _ => mem_univ _
  have hK0' : K ∘ level k 0 = L₁ := by
    refine convexLift_eq (convex_splx k) (σ := σ) ?_ hL₁ (p := vertices k 0) hK0
    have h := hlevel 0
    rwa [straighten_comp_level_zero] at h
  -- the lift over the simplex on the nearest vertices
  obtain ⟨N, hN, hN0⟩ := exists_convexLift hA (AbstractSimplicialComplex.convex_closedFace _)
    (isCompact_closedFace _) (faceMap T F) (corner T F (w 0))
    (hK.mem_span (mem_univ (level k 1 (vertices k 0))))
  have hN1 : N ∘ affineIn (AbstractSimplicialComplex.convex_closedFace _) (corner T F ∘ w) =
      K ∘ level k 1 := by
    refine convexLift_eq (convex_splx k) (σ := cornerSimplex T F w)
      (hN.comp (ContinuousMap.continuous _).continuousOn fun _ _ => mem_univ _) ?_
      (p := vertices k 0) ?_
    · have h := hlevel 1
      rwa [straighten_comp_level_one T hs] at h
    · rw [Function.comp_apply, vertices, affineIn_vertex]
      exact hN0
  -- the left side is the value of this lift at the least vertex
  have h0 : frameEquiv hεo hεs hS hΛS s u =
      fun i => B (ε i) (K (level k 0 (vertices k 0))) := by
    rw [frameEquiv_sum, hK0, hL₁_def, Function.comp_apply, vertices, affineIn_vertex]
    rfl
  have h1 : ℒ.track T σ (frameEquiv hεo hεs hS hΛS s u) =
      fun i => B (ε i) (N (corner T F (w 0))) := by
    rw [h0, hN0]
    exact parallelSystem_segment hA hε hεo hεs (convex_prismSet k) hK _ _
  have h2 : ℒ.cornerTransport T F (w 0) (w (Tuple.sort w 0))
      (ℒ.track T σ (frameEquiv hεo hεs hS hΛS s u)) =
        fun i => B (ε i) (N (corner T F (w (Tuple.sort w 0)))) := by
    rw [h1]
    exact parallelSystem_segment hA hε hεo hεs (AbstractSimplicialComplex.convex_closedFace _) hN
      _ _
  have hv : (nearSimplex hs hi).vertex 0 = w (Tuple.sort w 0) :=
    congrFun (Finset.orderEmbOfFin_unique _ (fun i => nearTuple_mem_nearFace T hs _)
      ((Tuple.monotone_sort w).strictMono_of_injective (hi.comp (Equiv.injective _)))).symm 0
  refine h2.trans ?_
  set b := bary k (vertices k)
  set y := affineIn (AbstractSimplicialComplex.convex_closedFace F.1) (corner T F ∘ w) b with hy
  have h3 := frameEquiv_bilin hA hεo hεs hT hΛT (nearSimplex hs hi) hN y
  rw [hv] at h3
  refine h3.symm.trans (congrArg _ (funext fun i => ?_))
  -- the inner products are constant along the track of the barycentre
  have hFv : ∀ v ∈ F.1, ∃ j, w j = v := fun v hv => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hv
    exact ⟨j, hj⟩
  let P : C(Icc (0 : ℝ) 1, prismSet k) :=
    ⟨fun t => ⟨((b : Fin (k + 1) → ℝ), (t : ℝ)), b.2, t.2⟩, by fun_prop⟩
  have hP : ∀ t, (straighten T k σ).comp P t ∈ openStarB T F.1 := fun t => by
    refine mem_openStar_of_coords fun v hv => ?_
    obtain ⟨j, rfl⟩ := hFv v hv
    rw [ContinuousMap.comp_apply, coords_straighten T hs]
    have hb : (∑ l, b l • (Pi.single (w l) 1 : Fin T.numVertices → ℝ)) (w j) = b j := by
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro l _ hl
        simp [hi.ne hl.symm]
      · simp
    have h9 : straightCoords T σ (P t) (w j) = (1 - (t : ℝ)) * coords T (σ b) (w j) + t * b j := by
      rw [← hb]
      rfl
    have h10 : 0 < coords T (σ b) (w j) := by
      obtain ⟨U, hU, hσU⟩ := hs
      exact ((coords_mem_stdSimplex T (σ b)).1 (w j)).lt_of_ne'
        (hU _ (hσU ⟨vertices k j, rfl⟩) _ (hσU ⟨b, rfl⟩))
    rw [h9]
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht]
      simpa using h10.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h10.le)
        (mul_pos ht (bary_vertices_pos k j))).ne'
  have h4 := convexLift_bilin (convex_Icc 0 1) (σ := (straighten T k σ).comp P)
    (isParallelLift_parallelSections hA ((straighten T k σ).comp P).continuous.continuousOn
      (isOpen_openStar T F.1) (hT.mem_parallelSections (mem_faces.2 F.2) i) fun t _ => hP t)
    (hK.comp P.continuous.continuousOn fun _ _ => mem_univ _) (0 : unitInterval)
    (1 : unitInterval)
  have h5 : N y = K (level k 1 b) := congrFun hN1 b
  have h6 : ΛT F i y = eT F.1 i (straighten T k σ (level k 1 b)) := by
    rw [hΛT.eq_frame F i y fun v hv => ?_]
    · exact congrArg _ (ContinuousMap.congr_fun (straighten_comp_level_one T hs) b).symm
    · obtain ⟨j, rfl⟩ := hFv v hv
      rw [hy, affineIn_corner_apply hwF hi]
      exact (bary_vertices_pos k j).ne'
  have hsv : ∀ v ∈ s.1, (affineIn (AbstractSimplicialComplex.convex_closedFace _)
      (corner S (simplexFace s) ∘ s.vertex) b).1 v ≠ 0 := fun v hv => by
    obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = v := by
      rw [← Set.mem_range]
      exact (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ hv
    rw [affineIn_corner_apply (F := simplexFace s) (fun j => s.vertex_mem j) s.vertex.injective]
    exact (bary_vertices_pos k j).ne'
  have hσb : faceMap S (simplexFace s) (affineIn (AbstractSimplicialComplex.convex_closedFace _)
      (corner S (simplexFace s) ∘ s.vertex) b) = σ b :=
    (ContinuousMap.congr_fun (toSingular_eq_comp s) b).symm
  have h7 : K (level k 0 b) = ∑ j, u j • eS s.1 j (σ b) := by
    refine (congrFun hK0' b).trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    rw [hΛS.eq_frame _ _ _ hsv, hσb]
  have h8 : straighten T k σ (level k 0 b) = σ b :=
    ContinuousMap.congr_fun (straighten_comp_level_zero T σ) b
  have hσS : σ b ∈ openStarB S s.1 := hσb ▸ faceMap_mem_openStar hsv
  refine (congrArg₂ (fun a c => B a c) h6 h5).trans (h4.trans ?_)
  refine (congrArg₂ (fun a c => B a c) ((congrArg (eT F.1 i) h8).trans (hR _ hσS i)) h7).trans ?_
  exact bilin_sum_smul_sum_smul ((hS.1 _ (mem_faces.2 s.2.1)).2.2 _ hσS) _ _

end Retract

end TorsionInvariance

end Gauge

end
