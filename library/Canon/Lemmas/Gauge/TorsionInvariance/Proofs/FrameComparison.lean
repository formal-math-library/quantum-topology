/-
The comparison of a fine triangulation with another one, in the frames of a connection.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation
import Canon.Lemmas.Gauge.ReidemeisterTorsion.StarHarmonic
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.FrameChains
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.LocalSystemTorsion
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.StarMap
import Canon.Lemmas.Triangulation.PrismBoundary

/-!
# Fine triangulations and frames

Let the simplices of a triangulation `S` of a manifold be small for a triangulation `T`, and let a
connection with local parallel frames have systems of frames on both.  The nearest vertices give a
map from the simplices of `S` with coefficients in the frames to those of `T`.  Its transposed
matrix takes the cochain of a closed form to a cochain of the same form.  In the coordinates at the
least vertices it is the comparison of the two triangulations with coefficients in the local system
of the connection, so that on a closed connected 3-manifold its cone has torsion `± 1`.

## Main definitions

* `Gauge.TorsionInvariance.frameBdry`: the boundary of simplices with coefficients in frames.
* `Gauge.TorsionInvariance.frameMap`: the map of simplices with coefficients in frames.

## Main results

* `Gauge.TorsionInvariance.chainMatrix_frameBdry`: boundaries are dual to coboundaries.
* `Gauge.TorsionInvariance.exists_cochainMap`: the map of cochains.
-/

noncomputable section

namespace Gauge

open scoped Manifold ContDiff Topology Matrix

open Set IsReidemeisterTorsion SpineCalculus.Singular SingularSubdivision SpineCalculus.Torsion

open SpineCalculus.Tuples (sortChain_single sortChain_single_of_not_injective
  sortChain_single_of_strictMono)

open AbstractSimplicialComplex (closedFace)

set_option maxSynthPendingDepth 3

namespace TorsionInvariance

section Boundary

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {r : ℕ}
  (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)

/-- Pairs of a face and an index as pairs of a simplex and an index. -/
def faceProd (r k : ℕ) : Face (faces T) k × Fin r ≃ T.Simplex k × Fin r :=
  (faceEquivSimplex T k).prodCongr (Equiv.refl _)

/-- The boundary of simplices with coefficients in frames with given transition matrices. -/
def frameBdry (k : ℕ) : (T.Simplex (k + 1) →₀ (Fin r → ℝ)) →ₗ[ℝ] (T.Simplex k →₀ (Fin r → ℝ)) :=
  Finsupp.lsum ℝ fun s => ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (Finsupp.lsingle (s.face i) ∘ₗ (g (s.face i).1 s.1)ᵀ.mulVecLin)

/-- The boundary of one simplex. -/
theorem frameBdry_single {k : ℕ} (s : T.Simplex (k + 1)) (u : Fin r → ℝ) :
    frameBdry T g k (Finsupp.single s u) = ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single (s.face i) ((g (s.face i).1 s.1)ᵀ *ᵥ u) := by
  rw [frameBdry, Finsupp.lsum_single, LinearMap.sum_apply]
  rfl

/-- The matrix of the boundary is dual to the coboundary. -/
theorem chainMatrix_frameBdry (k : ℕ) :
    (chainMatrix (frameBdry T g k)).submatrix (faceProd T r k) (faceProd T r (k + 1)) =
      (coboundary (faces T) g (k + 1) k)ᵀ := by
  ext ⟨p, i⟩ ⟨s, j⟩
  have hs : s.1.card = k + 2 := s.2.2
  have hsum : ∀ f : Fin T.numVertices → ℝ, ∑ v ∈ s.1, f v = ∑ l, f (s.1.orderEmbOfFin hs l) :=
    fun f => by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s.1 hs, Finset.sum_map]
      rfl
  rw [Matrix.submatrix_apply, show faceProd T r (k + 1) (s, j) = (faceEquivSimplex T (k + 1) s, j)
    from rfl, chainMatrix_apply, frameBdry_single, Matrix.transpose_apply, coboundary,
    hsum, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.card_filter_lt_orderEmbOfFin]
  by_cases h : p.1 = s.1.erase (s.1.orderEmbOfFin hs l)
  · have h' : (faceEquivSimplex T (k + 1) s).face l = faceEquivSimplex T k p := Subtype.ext h.symm
    rw [if_pos h, Finsupp.smul_apply, show (faceProd T r k (p, i)).1 = faceEquivSimplex T k p from
      rfl, ← h', Finsupp.single_eq_same, h', ← Int.cast_smul_eq_zsmul ℝ, Matrix.mulVec_single_one]
    push_cast
    rfl
  · rw [if_neg h, Finsupp.smul_apply, Finsupp.single_eq_of_ne fun h' => h (congrArg Subtype.val h'),
      smul_zero]
    rfl

end Boundary

section Near

variable {X : Type*} [TopologicalSpace X] {S T : TriangulationB X} {r k : ℕ}

variable (S T) in
/-- The vertex of `T` nearest to a vertex of `S`. -/
def nearVertex (v : Fin S.numVertices) : Fin T.numVertices := near T (S.vertex v)

/-- The corners of the singular simplex of a simplex are its vertices. -/
theorem toSingular_vertices (s : S.Simplex k) (i : Fin (k + 1)) :
    s.toSingular (vertices k i) = S.vertex (s.vertex i) := by
  refine coords_injective S ?_
  rw [coords_toSingular, coords_vertex]
  simp [vertices, Pi.single_apply]

/-- The nearest vertices of the corners of a simplex. -/
theorem nearTuple_toSingular (s : S.Simplex k) :
    nearTuple T (s.toSingular : C(Splx k, X)) = nearVertex S T ∘ s.vertex :=
  funext fun i => congrArg (near T) (toSingular_vertices s i)

variable (hfine : ∀ (k : ℕ) (s : S.Simplex k), IsSmall (nearSets T) (s.toSingular : C(Splx k, X)))

include hfine in
/-- The open star of a vertex lies in that of the nearest vertex. -/
theorem openStarB_subset_nearVertex (w : Fin S.numVertices) :
    openStarB S {w} ⊆ openStarB T {nearVertex S T w} := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨F, hF, hyF⟩ := mem_iUnion₂.1 y.2
  have hw : w ∈ F := AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hyF
    (hy w (Finset.mem_singleton_self w))
  let s : S.Simplex (F.card - 1) := ⟨F, hF, (Nat.sub_add_cancel (Finset.card_pos.2 ⟨w, hw⟩)).symm⟩
  obtain ⟨U, hU, hsU⟩ := hfine _ s
  obtain ⟨j, hj⟩ : ∃ j, s.vertex j = w := by
    rw [← Set.mem_range]
    exact (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ hw
  have h := hU _ (hsU ⟨vertices _ j, rfl⟩) _ (hsU (s.mem_range_toSingular hyF))
  refine mem_openStar_of_coords fun v hv => ?_
  rw [Finset.mem_singleton.1 hv, nearVertex, ← hj, ← toSingular_vertices]
  exact h

open Classical in
/-- The map of simplices with coefficients given by the nearest vertices and matrices `R`. -/
def frameMap (R : Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    (S.Simplex k →₀ (Fin r → ℝ)) →ₗ[ℝ] (T.Simplex k →₀ (Fin r → ℝ)) :=
  Finsupp.lsum ℝ fun s =>
    if h : Function.Injective (nearTuple T (s.toSingular : C(Splx k, X))) then
      ((Equiv.Perm.sign (Tuple.sort (nearTuple T (s.toSingular : C(Splx k, X)))) : ℤˣ) : ℤ) •
        (Finsupp.lsingle (nearSimplex (hfine k s) h) ∘ₗ (R s.1).mulVecLin)
    else 0

/-- The transposed matrix of the map takes cochains to their pullbacks. -/
theorem frameMap_transpose_mulVec (R : Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ)
    (z : Face (faces T) k × Fin r → ℝ) (s : Face (faces S) k) (j : Fin r) :
    (((chainMatrix (frameMap hfine R k)).submatrix (faceProd T r k) (faceProd S r k))ᵀ *ᵥ z)
      (s, j) = vertexPullback (nearVertex S T)
        (fun t => ∑ i, R s.1 i j * cochainExt (faces T) k z t i) s.1 := by
  have hv := nearTuple_toSingular (T := T) (faceEquivSimplex S k s)
  have hsum : (((chainMatrix (frameMap hfine R k)).submatrix (faceProd T r k)
      (faceProd S r k))ᵀ *ᵥ z) (s, j) = ∑ a : Face (faces T) k × Fin r,
        frameMap hfine R k (Finsupp.single (faceEquivSimplex S k s) (Pi.single j 1))
          (faceEquivSimplex T k a.1) a.2 * z a :=
    Finset.sum_congr rfl fun a _ => congrArg (· * z a) (chainMatrix_apply _ _ _ _)
  rw [hsum, frameMap, Finsupp.lsum_single, vertexPullback_eq _ _ s.2.2]
  by_cases h : Function.Injective (nearTuple T ((faceEquivSimplex S k s).toSingular : C(Splx k, X)))
  · have h' : Function.Injective (nearVertex S T ∘ s.1.orderEmbOfFin s.2.2) := by
      rw [hv] at h
      exact h
    set N := nearSimplex (hfine k (faceEquivSimplex S k s)) h with hN
    obtain ⟨p, hp⟩ := (faceEquivSimplex T k).surjective N
    have hpN : Finset.univ.image ((nearVertex S T ∘ s.1.orderEmbOfFin s.2.2) ∘
        Tuple.sort (nearVertex S T ∘ s.1.orderEmbOfFin s.2.2)) = p.1 := by
      refine Eq.trans ?_ (congrArg Subtype.val hp).symm
      show _ = Finset.univ.image (nearTuple T _)
      rw [hv, ← Finset.coe_inj, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.image_univ, EquivLike.range_comp]
      rfl
    rw [dif_pos h, ← hN, sortChain_single h' (Tuple.monotone_sort _), map_zsmul, tupleValue_single,
      hpN, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · simp only [cochainExt_of_mem z p.2, hp, LinearMap.smul_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Finsupp.smul_apply,
        Finsupp.single_eq_same, Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum]
      rw [hv]
      rfl
    · intro a _ ha
      have ha' : faceEquivSimplex T k a ≠ N := fun h => ha ((faceEquivSimplex T k).injective
        (h.trans hp.symm))
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne ha', smul_zero, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero]
    · simp
  · have h' : ¬Function.Injective (nearVertex S T ∘ s.1.orderEmbOfFin s.2.2) := fun h' => h (by
      rw [hv]
      exact h')
    rw [dif_neg h, sortChain_single_of_not_injective h', map_zero]
    simp

end Near

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r k : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  (hA : HasLocalFrames A B r) {ε : Fin r → 𝔸}
  (hε : ∀ i, ε i ∈ Submodule.span ℝ (lieAlgebra G))
  (hεo : ∀ i j, B (ε i) (ε j) = if i = j then 1 else 0)
  (hεs : ∀ Y ∈ Submodule.span ℝ (lieAlgebra G), ∑ i, B (ε i) Y • ε i = Y)

section Gauge

variable {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {Λ : ∀ S : T.faces, Fin r → closedFace S.1 → 𝔸} (hFS : IsFrameSystem A B T e g)
  (hΛ : IsFaceFrame A B T e Λ)

/-- The coefficients of all simplices in the frames as coefficients at the least vertices. -/
def frameGauge (k : ℕ) : (T.Simplex k →₀ (Fin r → ℝ)) →ₗ[ℝ] (T.Simplex k →₀ (Fin r → ℝ)) :=
  gauge T T (fun _ s => s) (fun _ s => frameEquiv hεo hεs hFS hΛ s) k

include hA hε in
/-- The change of coefficients commutes with boundaries. -/
theorem frameGauge_frameBdry (k : ℕ) :
    frameGauge hεo hεs hFS hΛ k ∘ₗ frameBdry T g k =
      (parallelSystem hA hε hεo hεs).simplexBdry T k ∘ₗ frameGauge hεo hεs hFS hΛ (k + 1) := by
  refine Finsupp.lhom_ext fun s u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, frameGauge, frameGauge, gauge_single,
    simplexBdry_frameEquiv, frameBdry_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, gauge_single]

/-- The determinant of the change of coefficients is `± 1`. -/
theorem abs_det_frameGauge (k : ℕ) : |(chainMatrix (frameGauge hεo hεs hFS hΛ k)).det| = 1 := by
  classical
  let G : ∀ k (U : TriangulationB M), U.Simplex k → ((Fin r → ℝ) ≃ₗ[ℝ] (Fin r → ℝ)) :=
    fun k U s => if h : U = T then frameEquiv hεo hεs hFS hΛ (h ▸ s : T.Simplex k)
      else LinearEquiv.refl ℝ _
  have hG : ∀ k (s : T.Simplex k), G k T s = frameEquiv hεo hεs hFS hΛ s := fun k s => dif_pos rfl
  have h := det_chainMatrix_gauge (k := k) G T
  simp only [hG] at h
  rw [frameGauge, h, Finset.abs_prod]
  refine Finset.prod_eq_one fun s _ => ?_
  have h1 := congrArg Matrix.det (frameMatrix_transpose_mul hεo hεs hFS hΛ s)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  rw [show (frameEquiv hεo hεs hFS hΛ s).toLinearMap = Matrix.toLin' (frameMatrix B ε Λ s) from rfl,
    LinearMap.det_toLin']
  exact (abs_eq_abs.2 (mul_self_eq_one_iff.1 h1)).trans abs_one

end Gauge

section Comparison

variable {S T : TriangulationB M} {eS : Finset (Fin S.numVertices) → Fin r → M → 𝔸}
  {gS : Finset (Fin S.numVertices) → Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {ΛS : ∀ F : S.faces, Fin r → closedFace F.1 → 𝔸} (hS : IsFrameSystem A B S eS gS)
  (hΛS : IsFaceFrame A B S eS ΛS)
  {eT : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {gT : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {ΛT : ∀ F : T.faces, Fin r → closedFace F.1 → 𝔸} (hT : IsFrameSystem A B T eT gT)
  (hΛT : IsFaceFrame A B T eT ΛT)
  (hfine : ∀ (k : ℕ) (s : S.Simplex k), IsSmall (nearSets T) (s.toSingular : C(Splx k, M)))
  {R : Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  (hR : ∀ s ∈ faces S, ∀ x ∈ openStarB S s, ∀ i,
    eT (s.image (nearVertex S T)) i x = ∑ j, R s i j • eS s j x)

include hA hε hR in
/-- The change of coefficients turns the map in frames into the comparison. -/
theorem frameGauge_frameMap (k : ℕ) :
    frameGauge hεo hεs hT hΛT k ∘ₗ frameMap hfine R k =
      (parallelSystem hA hε hεo hεs).comparison S T 0 k ∘ₗ frameGauge hεo hεs hS hΛS k := by
  refine Finsupp.lhom_ext fun s u => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, frameGauge, frameGauge, gauge_single,
    LocalSystem.comparison, LinearMap.comp_apply, LinearMap.comp_apply, ofSimplices_single,
    pow_zero, Module.End.one_apply, frameMap, Finsupp.lsum_single]
  by_cases h : Function.Injective (nearTuple T (s.toSingular : C(Splx k, M)))
  · have himg : (nearFace T (hfine k s)).1 = s.1.image (nearVertex S T) := by
      show Finset.univ.image (nearTuple T _) = _
      rw [nearTuple_toSingular, ← Finset.image_image]
      exact congrArg _ (Finset.image_orderEmbOfFin_univ _ s.2.2)
    rw [dif_pos h, retract_frameEquiv hA hε hεo hεs hS hΛS hT hΛT s (hfine k s) h
      (R := R s.1) (by rw [himg]; exact hR s.1 (mem_faces.2 s.2.1)) u, LinearMap.smul_apply,
      map_zsmul, LinearMap.comp_apply, Finsupp.lsingle_apply, gauge_single]
    rfl
  · rw [dif_neg h, LocalSystem.retract, Finsupp.lsum_single, dif_neg fun h' => h h'.2]
    simp

omit [I.Boundaryless] [FiniteDimensional ℝ 𝔸] in
include hS hT hfine in
/-- The frames of `T` in those of `S`, on the open stars of `S`. -/
theorem exists_frame_eq_sum : ∃ R : Finset (Fin S.numVertices) → Matrix (Fin r) (Fin r) ℝ,
    ∀ s ∈ faces S, ∀ x ∈ openStarB S s, ∀ i,
      eT (s.image (nearVertex S T)) i x = ∑ j, R s i j • eS s j x := by
  have key : ∀ s : Finset (Fin S.numVertices), ∃ P : Matrix (Fin r) (Fin r) ℝ, s ∈ faces S →
      ∀ x ∈ openStarB S s, ∀ i, eT (s.image (nearVertex S T)) i x = ∑ j, P i j • eS s j x := by
    intro s
    by_cases hs : s ∈ faces S
    swap
    · exact ⟨0, fun h => absurd h hs⟩
    have hsub := openStarB_subset_image (openStarB_subset_nearVertex hfine) s
    obtain ⟨x, hx⟩ := openStar_nonempty S hs
    have hs' : s.image (nearVertex S T) ∈ faces T := mem_faces_of_mem_openStarB
      ((S.nonempty_of_mem _ (mem_faces.1 hs)).image _) (hsub hx)
    have hex : ∀ i, ∃ c : Fin r → ℝ, ∑ j, c j • eS s j =
        (openStarB S s).indicator (eT (s.image (nearVertex S T)) i) := fun i => by
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).1 ?_
      rw [(hS.1 s hs).2.1]
      exact indicator_mem_parallelSections A (isOpen_openStar S s) hsub
        (hT.mem_parallelSections hs' i)
    choose c hc using hex
    refine ⟨Matrix.of c, fun _ x hx i => ?_⟩
    have h1 := congrFun (hc i) x
    rw [Set.indicator_of_mem hx] at h1
    simpa [Finset.sum_apply] using h1.symm
  choose R hR using key
  exact ⟨R, hR⟩

omit [I.Boundaryless] [FiniteDimensional ℝ 𝔸] in
include hR in
/-- The map in frames carries the cochain of a closed form to a cochain of the form. -/
theorem isDeRhamCocycle_frameMap {q : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸}
    {z : Face (faces T) q × Fin r → ℝ}
    (h : IsDeRhamCocycle A T eT q 0 (fun _ => η) (cochainExt (faces T) q z)) :
    IsDeRhamCocycle A S eS q 0 (fun _ => η) (cochainExt (faces S) q
      (((chainMatrix (frameMap hfine R q)).submatrix (faceProd T r q) (faceProd S r q))ᵀ *ᵥ
        z)) := by
  refine h.vertexPullback (openStarB_subset_nearVertex hfine) (fun s _ hs x _ => ?_)
    fun s hs hcard x hx => ?_
  · rw [vertexPullback_eq _ _ hs, sortChain_single_of_strictMono fun i j hij => by omega,
      tupleValue_single]
  · rw [show cochainExt (faces S) q _ s = fun j => _ from funext fun j =>
      (cochainExt_of_mem _ ⟨hs, hcard⟩ j).trans (frameMap_transpose_mulVec hfine R z _ j)]
    by_cases hinj : InjOn (nearVertex S T) s
    · simp only [vertexPullback_of_injOn _ hinj, smul_assoc, hR s hs x hx, Finset.sum_smul,
        Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [mul_comm (R s i j)]
    · simp only [vertexPullback_of_not_injOn _ hinj, zero_smul, Finset.sum_const_zero]

include hA hε hεo hεs hS hT hΛS hΛT hR in
/-- The map in frames is a map of complexes, and its cone has torsion `± 1`. -/
theorem abs_matTorsion_frameMap [T2Space M] [CompactSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    (∀ q, chainMatrix (frameBdry T gT q) * chainMatrix (frameMap hfine R (q + 1)) =
      chainMatrix (frameMap hfine R q) * chainMatrix (frameBdry S gS q)) ∧
    |matTorsion (coneMat (fun q => chainMatrix (frameBdry T gT q))
      (fun q => chainMatrix (frameBdry S gS q)) fun q => chainMatrix (frameMap hfine R q))| =
        1 := by
  classical
  let ℒ := parallelSystem hA hε hεo hεs
  have hN : ℒ.IsFineFor S T 0 := fun k s u => by
    rw [pow_zero, Module.End.one_apply]
    exact single_mem_chainsIn (hfine k s) u
  have hunit : ∀ {x : ℝ}, |x| = 1 → IsUnit x := fun {x} hx => isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, abs_zero] at hx
    exact zero_ne_one hx
  have hDT := fun q => abs_det_frameGauge hεo hεs hT hΛT q
  have hDS := fun q => abs_det_frameGauge hεo hεs hS hΛS q
  have hbT : ∀ q, chainMatrix (frameGauge hεo hεs hT hΛT q) * chainMatrix (frameBdry T gT q) =
      ℒ.boundaryMatrix T q * chainMatrix (frameGauge hεo hεs hT hΛT (q + 1)) := fun q => by
    rw [LocalSystem.boundaryMatrix, ← chainMatrix_comp, ← chainMatrix_comp,
      frameGauge_frameBdry hA hε hεo hεs hT hΛT q]
  have hbS : ∀ q, chainMatrix (frameGauge hεo hεs hS hΛS q) * chainMatrix (frameBdry S gS q) =
      ℒ.boundaryMatrix S q * chainMatrix (frameGauge hεo hεs hS hΛS (q + 1)) := fun q => by
    rw [LocalSystem.boundaryMatrix, ← chainMatrix_comp, ← chainMatrix_comp,
      frameGauge_frameBdry hA hε hεo hεs hS hΛS q]
  have hf : ∀ q, chainMatrix (frameGauge hεo hεs hT hΛT q) * chainMatrix (frameMap hfine R q) =
      ℒ.comparisonMatrix S T 0 q * chainMatrix (frameGauge hεo hεs hS hΛS q) := fun q => by
    rw [LocalSystem.comparisonMatrix, ← chainMatrix_comp, ← chainMatrix_comp,
      frameGauge_frameMap hA hε hεo hεs hS hΛS hT hΛT hfine hR q]
  refine ⟨fun q => ?_, ?_⟩
  · rw [← Matrix.nonsing_inv_mul_cancel_left _ (chainMatrix (frameBdry T gT q) * _)
        (hunit (hDT q)), ← Matrix.nonsing_inv_mul_cancel_left _
        (chainMatrix (frameMap hfine R q) * _) (hunit (hDT q)), ← Matrix.mul_assoc _ _
        (chainMatrix (frameMap hfine R (q + 1))), hbT, Matrix.mul_assoc (ℒ.boundaryMatrix T q), hf,
      ← Matrix.mul_assoc (ℒ.boundaryMatrix T q), ℒ.boundaryMatrix_mul_comparisonMatrix hN,
      ← Matrix.mul_assoc _ (chainMatrix (frameMap hfine R q)), hf, Matrix.mul_assoc, ← hbS,
      Matrix.mul_assoc]
  · have h := matTorsion_coneMat_conj (fun q => hunit (hDT q)) (fun q => hunit (hDS q)) hbT hbS hf
      (m := S.numVertices + T.numVertices) (fun i hi => isEmpty_simplex_prod T r (by omega))
      (fun i hi => isEmpty_simplex_prod S r (by omega))
    rw [ℒ.coneTorsion_eq S T hN] at h
    rw [h, abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod,
      Finset.prod_eq_one fun i _ => by rw [abs_zpow, hDT, _root_.one_zpow],
      Finset.prod_eq_one fun i _ => by rw [abs_zpow, hDS, _root_.one_zpow], one_mul, one_mul,
      abs_coneTorsion_eq_one ℒ (abs_det_parallelSystem hA hε hεo hεs)]

include hA hS hT hfine in
/-- **Cochains of a fine triangulation.**  Let the simplices of a triangulation `S` of a closed
connected 3-manifold be small for a triangulation `T`.  The cochains of `T` in its frames map to
those of `S`, the map commutes with the coboundaries and its cone has torsion `± 1`, and it carries
the cochain of a closed form to a cochain of the same form. -/
theorem exists_cochainMap [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    ∃ f : ∀ q, Matrix (Face (faces S) q × Fin r) (Face (faces T) q × Fin r) ℝ,
      (∀ q, f (q + 1) * coboundary (faces T) gT (q + 1) q =
        coboundary (faces S) gS (q + 1) q * f q) ∧
      |matTorsion (coneMat (fun q => (coboundary (faces T) gT (q + 1) q)ᵀ)
        (fun q => (coboundary (faces S) gS (q + 1) q)ᵀ) fun q => (f q)ᵀ)| = 1 ∧
      ∀ q (η : LinearMap.ker (A.covariantExtDerivLinear q)) z,
        IsDeRhamCocycle A T eT q 0 (fun _ => η.1.1) (cochainExt (faces T) q z) →
        IsDeRhamCocycle A S eS q 0 (fun _ => η.1.1) (cochainExt (faces S) q (f q *ᵥ z)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
  obtain ⟨U, -, hx₀, e₀, he₀⟩ := hA x₀
  obtain ⟨ΛS, hΛS⟩ := exists_isFaceFrame hA hS
  obtain ⟨ΛT, hΛT⟩ := exists_isFaceFrame hA hT
  obtain ⟨R, hR⟩ := exists_frame_eq_sum hS hT hfine
  obtain ⟨h1, h2⟩ := abs_matTorsion_frameMap hA (fun i => he₀.mem_span i x₀ hx₀)
    (he₀.orthonormal x₀ hx₀) (he₀.sum_smul_eq x₀ hx₀) hS hΛS hT hΛT hfine hR
  refine ⟨fun q => ((chainMatrix (frameMap hfine R q)).submatrix (faceProd T r q)
    (faceProd S r q))ᵀ, fun q => ?_, ?_, fun q η z h => isDeRhamCocycle_frameMap hfine hR h⟩
  · rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, ← chainMatrix_frameBdry, ← chainMatrix_frameBdry,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, h1]
  · obtain ⟨s, hs⟩ := exists_matTorsion_coneMat_submatrix (F := ℝ) (faceProd T r) (faceProd S r)
      (m := S.numVertices + T.numVertices) (fun i hi => isEmpty_simplex_prod T r (by omega))
      (fun i hi => isEmpty_simplex_prod S r (by omega))
    simp only [← chainMatrix_frameBdry, Matrix.transpose_transpose]
    rw [hs, abs_mul, h2, mul_one]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp

end Comparison

end Frames

end TorsionInvariance

end Gauge

end
