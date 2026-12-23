/-
The chart of a face of a surface cut into triangles without glued sides.
-/
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.IdealTriangulation.DisjointFaces

/-!
# The chart of a face

On a smooth surface which is cut into ideal triangles none of whose sides are glued, every face is a
component with the coordinates of the plane triangle.  The boundary of the surface consists of the
sides, and different sides of a face lie in different components of the boundary.

## Main definitions

* `FurtherTheory.TriangleFrame.IsFaceChart`: a face with its plane coordinates.

## Main results

* `FurtherTheory.TriangleFrame.exists_isFaceChart`: every face has plane coordinates.
* `FurtherTheory.TriangleFrame.IsFaceChart.mem_boundary_iff`,
  `FurtherTheory.TriangleFrame.IsFaceChart.side_eq`: the boundary and its components.
-/

open scoped Manifold ContDiff Topology
open Set Module Surface Surface.IdealTriangulation

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  {F E : Type*} {τ : IdealTriangulation D F E} {f : F}

/-- A triangulated surface has charts in the half-plane, and its boundary does not depend on the
charts. -/
theorem exists_chartedSpace_boundary_eq (hV : finrank ℝ V = 2) (τ : IdealTriangulation D F E) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) D, I.boundary D = (𝓡∂ 2).boundary D := by
  have : Fact (SideLeTwo τ.side) := ⟨τ.side_le_two⟩
  let : ChartedSpace (IdealRealization τ.side) D :=
    τ.toHomeomorph.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let := ChartedSpace.comp (EuclideanHalfSpace 2) (IdealRealization τ.side) D
  exact ⟨inferInstance, (boundary_eq_setOf_not_isPlanarAt I hV).trans
    (boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin).symm⟩

/-- The face `f` in plane coordinates: `g` is its characteristic map, read in the plane, and `h` is
the inverse. -/
structure IsFaceChart [IsManifold I ∞ D] (o : Manifold.Orientation I D)
    (τ : IdealTriangulation D F E) (f : F) (g : EuclideanSpace ℝ (Fin 2) → D)
    (h : D → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- No sides are glued. -/
  injective_side : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2
  /-- The surface has dimension two. -/
  finrank_eq : finrank ℝ V = 2
  /-- The map `g` is the characteristic map of the face. -/
  eq_faceMap : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
    g p = τ.faceMap f ⟨planeToTriangle p, hp⟩
  /-- It is smooth on the plane triangle. -/
  contMDiffOn : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g
    (planeToTriangle ⁻¹' idealTriangle)
  /-- It is regular and preserves the orientation. -/
  exists_basis : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle,
    ∃ b : Basis (Fin 2) ℝ (TangentSpace I (g p)),
      (∀ i : Fin 2, b i = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) p (EuclideanSpace.single i (1 : ℝ))) ∧
      (b.reindex (finCongr finrank_eq.symm)).orientation = o.toFun (g p)
  /-- The map `h` is smooth on the face. -/
  contMDiffAt_symm : ∀ z ∈ τ.faceSet f, ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ h z
  /-- It goes to the plane triangle. -/
  symm_mem : ∀ z ∈ τ.faceSet f, h z ∈ planeToTriangle ⁻¹' idealTriangle
  /-- It is the inverse of `g`. -/
  apply_symm : ∀ z ∈ τ.faceSet f, g (h z) = z

/-- **The plane coordinates of a face.** -/
theorem exists_isFaceChart [IsManifold I ∞ D] {o : Manifold.Orientation I D}
    (hτ : τ.IsSmooth I o) (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) :
    ∃ g h, IsFaceChart o τ f g h := by
  obtain ⟨h, hh, hhv⟩ := hτ.exists_contMDiffAt_planeInverse hinj f
  obtain ⟨hV, hfaces⟩ := hτ
  obtain ⟨g, hg, hgs, hgb⟩ := hfaces f
  exact ⟨g, h, hinj, hV, hg, hgs, hgb, hh, fun z hz => (hhv z hz).1,
    fun z hz => (hg _ (hhv z hz).1).trans (hhv z hz).2⟩

namespace IsFaceChart

variable [IsManifold I ∞ D] {o : Manifold.Orientation I D} {g : EuclideanSpace ℝ (Fin 2) → D}
  {h : D → EuclideanSpace ℝ (Fin 2)} (hg : IsFaceChart o τ f g h)
include hg

/-- The points of the plane triangle go to the face. -/
theorem mem_faceSet {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planeToTriangle ⁻¹' idealTriangle) :
    g p ∈ τ.faceSet f :=
  hg.eq_faceMap p hp ▸ mem_range_self _

/-- The sides of the face lie on the face. -/
theorem mem_faceSet_of_mem_edgeSet {z : D} {k : Fin 3} (hz : z ∈ τ.edgeSet (τ.side f k)) :
    z ∈ τ.faceSet f := by
  obtain ⟨f', k', x, he, -, rfl⟩ := hz
  obtain rfl : f' = f := congrArg Prod.fst (hg.injective_side (a₁ := (f', k')) (a₂ := (f, k)) he)
  exact mem_range_self x

/-- The characteristic map is injective on the plane triangle. -/
theorem injOn : InjOn g (planeToTriangle ⁻¹' idealTriangle) := fun p hp q hq e => by
  rw [hg.eq_faceMap p hp, hg.eq_faceMap q hq,
    faceMap_eq_faceMap_iff_of_injective hg.injective_side] at e
  rw [← triangleToPlane_planeToTriangle p, ← triangleToPlane_planeToTriangle q]
  exact congrArg (fun x : idealTriangle => triangleToPlane x.1) e.2

/-- The map `h` is the inverse of the characteristic map. -/
theorem symm_apply {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planeToTriangle ⁻¹' idealTriangle) :
    h (g p) = p :=
  hg.injOn (hg.symm_mem _ (hg.mem_faceSet hp)) hp (hg.apply_symm _ (hg.mem_faceSet hp))

/-- The differentials of the characteristic map are injective. -/
theorem injective_mfderivWithin {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planeToTriangle ⁻¹' idealTriangle) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
      (planeToTriangle ⁻¹' idealTriangle) p) := by
  obtain ⟨b, hb, -⟩ := hg.exists_basis p hp
  exact (bijective_of_basis_eq_apply_single _ b hb).1

/-- The points of the side `k`. -/
theorem mem_edgeSet_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planeToTriangle ⁻¹' idealTriangle) {k : Fin 3} :
    g p ∈ τ.edgeSet (τ.side f k) ↔ planeToTriangle p (k + 2) = 0 := by
  rw [hg.eq_faceMap p hp, faceMap_mem_edgeSet_iff_of_isBoundaryEdge
    (isBoundaryEdge_of_injective hg.injective_side _)]
  exact and_iff_right rfl

/-- The boundary points of the face are the points of its sides. -/
theorem mem_boundary_iff {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planeToTriangle ⁻¹' idealTriangle) :
    g p ∈ I.boundary D ↔ ∃ k : Fin 3, planeToTriangle p (k + 2) = 0 := by
  obtain ⟨_, hb⟩ := exists_chartedSpace_boundary_eq (I := I) hg.finrank_eq τ
  rw [hb, IdealTriangulation.mem_boundary_iff (T := τ)]
  constructor
  · rintro ⟨e, he, hpe⟩
    obtain ⟨f', k, rfl⟩ := τ.side_surjective e
    rw [hg.eq_faceMap p hp, faceMap_mem_edgeSet_iff_of_isBoundaryEdge he] at hpe
    exact ⟨k, hpe.2⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, isBoundaryEdge_of_injective hg.injective_side _, (hg.mem_edgeSet_iff hp).2 hk⟩

/-- **Different sides lie in different components of the boundary.** -/
theorem side_eq {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planeToTriangle ⁻¹' idealTriangle)
    (hq : q ∈ planeToTriangle ⁻¹' idealTriangle) {k l : Fin 3}
    (hk : planeToTriangle p (k + 2) = 0) (hl : planeToTriangle q (l + 2) = 0)
    (e : connectedComponentIn (I.boundary D) (g p) = connectedComponentIn (I.boundary D) (g q)) :
    k = l := by
  obtain ⟨_, hb⟩ := exists_chartedSpace_boundary_eq (I := I) hg.finrank_eq τ
  have hedge : ∀ {p : EuclideanSpace ℝ (Fin 2)} (_ : p ∈ planeToTriangle ⁻¹' idealTriangle)
      {k : Fin 3}, planeToTriangle p (k + 2) = 0 →
      connectedComponentIn (I.boundary D) (g p) = τ.edgeSet (τ.side f k) := fun hp _ hk => by
    rw [hb]
    exact connectedComponentIn_boundary_eq (isBoundaryEdge_of_injective hg.injective_side _)
      ((hg.mem_edgeSet_iff hp).2 hk)
  rw [hedge hp hk, hedge hq hl] at e
  exact side_unique hp hk ((hg.mem_edgeSet_iff hp).1 (e ▸ (hg.mem_edgeSet_iff hp).2 hk))

/-- A path that starts on the face stays there. -/
theorem path_mem_faceSet {γ : ℝ → D} (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 ∈ τ.faceSet f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ τ.faceSet f :=
  (isPreconnected_Icc.image _ hγ).subset_isClopen
    ⟨isClosed_faceSet_of_injective hg.injective_side f,
      isOpen_faceSet_of_injective hg.injective_side f⟩
    ⟨_, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), h0⟩ (mem_image_of_mem _ ht)

end IsFaceChart

end FurtherTheory.TriangleFrame
