/-
The marked points at the corners of an ideal triangulation of a compact surface minus points.
-/
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Lemmas.Surface.IdealRealization.LoopBoundary
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.TypeBoundary

/-!
# Marked points at corners

Let `T` be an ideal triangulation of the complement of a finite set `P` in a compact Hausdorff
surface `K`.  The points of a face near one of its missing vertices converge to a point of `P`.
Here this is said with the filter that defines the flags at corners, so that the marked point of a
corner is the puncture of its flag.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.CornerTendsto`: a corner tends to a point.
* `GarsideBaxter.DonaldsonThomas.cornerPoint`: the marked point of a corner.
* `GarsideBaxter.DonaldsonThomas.IsProperExchange`: a straight diagonal exchange onto a
  triangulation without self-folded faces.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_cornerTendsto`, `CornerTendsto.unique`: every corner tends
  to exactly one marked point.
* `GarsideBaxter.DonaldsonThomas.vertex_eq_of_cornerTendsto`: corners at one marked point are one
  ideal vertex, and `exists_cornerTendsto_eq`: every marked point is reached.
* `GarsideBaxter.DonaldsonThomas.mem_boundary_of_cornerTendsto`: the start of a boundary edge is on
  the boundary.
-/

open Filter Topology Set Surface
open scoped Manifold

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [TopologicalSpace K] {P : Finset K} {F E : Type*}

/-- The corner `k` of the face `f` tends to the point `p` of the compact surface. -/
def CornerTendsto (T : IdealTriangulation ↥((P : Set K)ᶜ) F E) (f : F) (k : Fin 3) (p : K) :
    Prop :=
  Tendsto (fun z => (T.faceMap f z : K))
    (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) (𝓝 p)

/-- `T'` is the straight diagonal exchange of `T` at an edge between two faces, and has no
self-folded face. -/
def IsProperExchange [DecidableEq F] (T T' : IdealTriangulation ↥((P : Set K)ᶜ) F E) : Prop :=
  ∃ (f₁ f₂ : F) (k₁ k₂ : Fin 3) (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂),
    T' = T.diagonalExchange hf hd ∧ ∀ f, Function.Injective (T'.side f)

/-- A surface of finite type is charted over the half-plane. -/
theorem nonempty_chartedSpace_of_isOfType {g b : ℕ} (hK : IsOfType K g b 0) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) K) :=
  (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.1 hK.isTopologicalManifold).2.2

/-- The corner filter in one coordinate. -/
theorem comap_single_eq (k : Fin 3) :
    comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1)) =
      comap (fun x : idealTriangle => (x : Fin 3 → ℝ) k) (𝓝 1) := by
  refine le_antisymm ?_ (map_le_iff_le_comap.1 (tendsto_pi_nhds.2 fun j => ?_))
  · refine map_le_iff_le_comap.1 ?_
    have h := ((continuous_apply k).tendsto (Pi.single k (1 : ℝ) : Fin 3 → ℝ)).comp
      (tendsto_comap (f := (Subtype.val : idealTriangle → Fin 3 → ℝ)))
    simpa [Tendsto, Function.comp_def] using h
  · rcases eq_or_ne j k with rfl | hj
    · simpa using tendsto_comap (f := fun x : idealTriangle => (x : Fin 3 → ℝ) j) (x := 𝓝 1)
    · rw [Pi.single_eq_of_ne hj]
      refine squeeze_zero (fun x => idealTriangle_nonneg x.2 j) (fun x => ?_)
        (by simpa using (tendsto_comap (f := fun x : idealTriangle => (x : Fin 3 → ℝ) k)
          (x := 𝓝 1)).const_sub 1)
      have hs := idealTriangle_sum x.2 k
      have h1 := idealTriangle_nonneg x.2 (k + 1)
      have h2 := idealTriangle_nonneg x.2 (k + 2)
      rcases fin_three_cases k j with rfl | rfl | rfl
      · exact absurd rfl hj
      · linarith
      · linarith

variable {T : IdealTriangulation ↥((P : Set K)ᶜ) F E} {f g : F} {k l : Fin 3} {p q : K}

/-- A corner tends to at most one point. -/
theorem CornerTendsto.unique [T2Space K] (h : CornerTendsto T f k p) (h' : CornerTendsto T f k q) :
    p = q := by
  have := FockGoncharov.neBot_corner k
  exact tendsto_nhds_unique h h'

/-- A sequence of points of a face going into a corner goes to the point of that corner. -/
theorem CornerTendsto.tendsto (h : CornerTendsto T f k p) {ι : Type*} {u : Filter ι}
    {a : ι → idealTriangle} (ha : Tendsto (fun n => (a n : Fin 3 → ℝ) k) u (𝓝 1)) :
    Tendsto (fun n => (T.faceMap f (a n) : K)) u (𝓝 p) := by
  refine (show Tendsto (fun z => (T.faceMap f z : K)) _ _ from h).comp ?_
  rw [comap_single_eq]
  exact tendsto_comap_iff.2 ha

variable (T)

/-- The triangulated surface is an open part of the surface. -/
theorem isOpenEmbedding_toHomeomorph [T1Space K] :
    IsOpenEmbedding fun z => ((T.toHomeomorph z : ↥((P : Set K)ᶜ)) : K) :=
  P.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    T.toHomeomorph.isOpenEmbedding

/-- The triangulated surface is the complement of the marked points. -/
theorem range_toHomeomorph :
    range (fun z => ((T.toHomeomorph z : ↥((P : Set K)ᶜ)) : K)) = (P : Set K)ᶜ := by
  change range (Subtype.val ∘ T.toHomeomorph) = _
  rw [range_comp, T.toHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]

variable [CompactSpace K] [T2Space K]

/-- The marked point to which a corner tends. -/
def cornerPoint (q : F × Fin 3) : P :=
  ⟨IdealRealization.cornerLimit P.finite_toSet (isOpenEmbedding_toHomeomorph T)
      (range_toHomeomorph T) q,
    IdealRealization.cornerLimit_mem P.finite_toSet (isOpenEmbedding_toHomeomorph T)
      (range_toHomeomorph T) q⟩

/-- The points of a face near a corner tend to its marked point. -/
theorem tendsto_cornerPoint (f : F) (i : Fin 3) : Tendsto (fun z => (T.faceMap f z : K))
    (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (cornerPoint T (f, i) : K)) := by
  rw [comap_single_eq]
  exact IdealRealization.tendsto_cornerLimit P.finite_toSet (isOpenEmbedding_toHomeomorph T)
    (range_toHomeomorph T) (f, i)

variable {T} in
/-- The marked point of a corner is unique. -/
theorem eq_cornerPoint {f : F} {i : Fin 3} {p : P}
    (hp : Tendsto (fun z => (T.faceMap f z : K))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (p : K))) :
    p = cornerPoint T (f, i) :=
  Subtype.ext (CornerTendsto.unique hp (tendsto_cornerPoint T f i))

/-- A corner tends to a point exactly when that is its marked point. -/
theorem cornerTendsto_iff : CornerTendsto T f k p ↔ (cornerPoint T (f, k) : K) = p :=
  ⟨fun h => CornerTendsto.unique (tendsto_cornerPoint T f k) h,
    fun h => h ▸ tendsto_cornerPoint T f k⟩

variable {T} in
/-- Glued corners have one marked point. -/
theorem cornerPoint_eq_of_cornerGlued {q q' : F × Fin 3} (h : CornerGlued T.side q q') :
    cornerPoint T q = cornerPoint T q' :=
  Subtype.ext (IdealRealization.cornerLimit_eq_of_cornerGlued P.finite_toSet
    (isOpenEmbedding_toHomeomorph T) (range_toHomeomorph T) h)

/-- Every corner tends to a marked point. -/
theorem exists_cornerTendsto (f : F) (k : Fin 3) : ∃ p ∈ P, CornerTendsto T f k p :=
  ⟨_, (cornerPoint T (f, k)).2, tendsto_cornerPoint T f k⟩

variable {T}

/-- The point to which a corner tends is marked. -/
theorem CornerTendsto.mem (h : CornerTendsto T f k p) : p ∈ P := by
  obtain ⟨q, hq, h'⟩ := exists_cornerTendsto T f k
  exact h.unique h' ▸ hq

/-- The start of a side and the end of a side glued to it tend to the same point. -/
theorem cornerTendsto_of_side_eq (hne : (f, k) ≠ (g, l)) (hside : T.side f k = T.side g l) :
    CornerTendsto T f k p ↔ CornerTendsto T g (l + 1) p := by
  simp only [cornerTendsto_iff, cornerPoint]
  rw [IdealRealization.cornerLimit_eq_of_side_eq _ _ _ hne hside]

variable [ChartedSpace (EuclideanHalfSpace 2) K]

/-- Corners at one marked point are one ideal vertex. -/
theorem vertex_eq_of_cornerTendsto (h : CornerTendsto T f k p) (h' : CornerTendsto T g l p) :
    T.vertex f k = T.vertex g l := by
  have := T.finite_faces
  exact IdealRealization.quot_eq_of_cornerLimit_eq T.sideLeTwo P.finite_toSet
    (isOpenEmbedding_toHomeomorph T) (range_toHomeomorph T)
    (((cornerTendsto_iff T).1 h).trans ((cornerTendsto_iff T).1 h').symm)

variable (T)

/-- Every marked point is reached by a corner. -/
theorem exists_cornerTendsto_eq (hp : p ∈ P) : ∃ f k, CornerTendsto T f k p := by
  have := T.finite_faces
  obtain ⟨⟨f, k⟩, h⟩ := IdealRealization.exists_cornerLimit_eq P.finite_toSet
    (isOpenEmbedding_toHomeomorph T) (range_toHomeomorph T)
    (by rw [range_toHomeomorph]; exact dense_compl_of_finite P.finite_toSet)
    (Finset.mem_coe.2 hp)
  exact ⟨f, k, (cornerTendsto_iff T).2 h⟩

variable {T}

/-- The start of a boundary edge is on the boundary. -/
theorem mem_boundary_of_cornerTendsto (h : CornerTendsto T f k p)
    (hb : ∀ g l, T.side g l = T.side f k → (g, l) = (f, k)) :
    p ∈ TopManifold.boundary 2 K := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  have hj := isOpenEmbedding_toHomeomorph T
  rw [← (cornerTendsto_iff T).1 h, TopManifold.boundary_eq_modelBoundary]
  refine closure_minimal ?_
    isClosed_boundary
    (IdealRealization.cornerLimit_mem_closure_image_sideSet P.finite_toSet hj
      (range_toHomeomorph T) f k)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact (IdealRealization.apply_mem_boundary_iff hj _).2
    ((IdealRealization.mk_mem_boundary_iff f x).2 ⟨k, hx, fun q hq => hb q.1 q.2 hq⟩)

end GarsideBaxter.DonaldsonThomas
