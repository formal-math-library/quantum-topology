import Canon.Lemmas.Topology.SuperlevelComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.TraceCorners
import Canon.Published2.NormalArc

/-!
# Normal traces and normal arcs

The surfaces `h j = 0`, for `1 ≤ j ≤ n`, are compared with the triangles of a simplicial complex.
`Canon.Chartwise.HasNormalTraces` asks that no component of the trace of such a surface on a
triangle has two points on one side.  The official condition
`Published2.NormalArc.MeetsInNormalArcs` asks that the trace consists of finitely many normal arcs.
For surfaces in general position the two differ in the closed components of the traces alone.  There
are none when the pieces of the surfaces in the tetrahedra are discs, the case for which the
condition is made; then the two agree.

## Main results

* `forall_meetsInNormalArcs_iff`: the relation for surfaces in general position.
* `hasNormalTraces_iff`: the two conditions agree for the stages of a chain with disc pieces.
-/

open Set Topology Geometry
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.NormalTraces

open NormalArc Canon Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The triangle with the vertices `v 0`, `v 1`, `v 2`, parametrised by barycentric coordinates. -/
def triangle (v : Fin 3 → E) (x : stdSimplex ℝ (Fin 3)) : E := ∑ i, x i • v i

variable {v : Fin 3 → E}

/-- The parametrisation is continuous. -/
theorem continuous_triangle : Continuous (triangle v) := by
  unfold triangle
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- The barycentric coordinates of a point are unique. -/
theorem injective_triangle (hv : AffineIndependent ℝ v) : Function.Injective (triangle v) := by
  intro x y hxy
  have h := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv x.1 y.1
    x.2.2 y.2.2 (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ x.2.2,
        Finset.affineCombination_eq_linear_combination _ _ _ y.2.2]
      exact hxy)
  exact Subtype.ext h

/-- A triangle with affinely independent vertices is embedded. -/
theorem isEmbedding_triangle (hv : AffineIndependent ℝ v) : IsEmbedding (triangle v) :=
  (continuous_triangle.isClosedEmbedding (injective_triangle hv)).isEmbedding

variable [DecidableEq E]

/-- A point in the hull of some of the vertices has coordinates that vanish at the others. -/
theorem exists_triangle_eq (hv : Function.Injective v) {t : Finset (Fin 3)} {y : E}
    (hy : y ∈ convexHull ℝ (t.image v : Set E)) :
    ∃ x, (∀ i ∉ t, x i = 0) ∧ triangle v x = y := by
  obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.1 hy
  rw [Finset.sum_image hv.injOn] at hw1
  refine ⟨⟨fun i => if i ∈ t then w (v i) else 0, fun i => ?_, ?_⟩, fun i hi => if_neg hi, ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hw0 _ (Finset.mem_image_of_mem v hi), le_rfl]
  · simpa using hw1
  · rw [Finset.sum_image hv.injOn]
    show ∑ i, (if i ∈ t then w (v i) else 0) • v i = _
    simp [ite_smul]

/-- A point is in the hull of some of the vertices if its coordinates vanish at the others. -/
theorem triangle_mem_convexHull_iff (hv : AffineIndependent ℝ v) {t : Finset (Fin 3)}
    {x : stdSimplex ℝ (Fin 3)} :
    triangle v x ∈ convexHull ℝ (t.image v : Set E) ↔ ∀ i ∉ t, x i = 0 := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := exists_triangle_eq hv.injective h
    rwa [← injective_triangle hv hyx]
  · intro h
    have e : triangle v x = ∑ i ∈ t, x i • v i :=
      (Finset.sum_subset (Finset.subset_univ t) fun i _ hi => by rw [h i hi, zero_smul]).symm
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => x.2.1 i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem v hi))
    rw [Finset.sum_subset (Finset.subset_univ t) fun i _ hi => h i hi]
    exact x.2.2

/-- The triangle is the convex hull of its vertices. -/
theorem range_triangle (hv : AffineIndependent ℝ v) :
    range (triangle v) = convexHull ℝ (Finset.univ.image v : Set E) := by
  refine Subset.antisymm (range_subset_iff.2 fun x => (triangle_mem_convexHull_iff hv).2 (by simp))
    fun y hy => ?_
  obtain ⟨x, -, rfl⟩ := exists_triangle_eq hv.injective hy
  exact mem_range_self x

/-- The side of the triangle opposite the vertex `v k` is given by `x k = 0`. -/
theorem triangle_mem_side_iff (hv : AffineIndependent ℝ v) {k : Fin 3} {x : stdSimplex ℝ (Fin 3)} :
    triangle v x ∈ convexHull ℝ (((Finset.univ.image v).erase (v k) : Finset E) : Set E) ↔
      x k = 0 := by
  rw [← Finset.image_erase hv.injective, triangle_mem_convexHull_iff hv]
  simp

/-- The side with the vertices `v i` and `v j` is given by the third coordinate. -/
theorem triangle_mem_segment_iff (hv : AffineIndependent ℝ v) {i j k : Fin 3} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) {x : stdSimplex ℝ (Fin 3)} :
    triangle v x ∈ segment ℝ (v i) (v j) ↔ x k = 0 := by
  have h : (Finset.univ.image v).erase (v k) = {v i, v j} := by
    rw [← Finset.image_erase hv.injective, show Finset.univ.erase k = {i, j} by
      revert i j k; decide, Finset.image_insert, Finset.image_singleton]
  rw [← triangle_mem_side_iff hv, h, Finset.coe_pair, convexHull_pair]

/-- The components of the trace in barycentric coordinates. -/
theorem image_connectedComponentIn_trace (hv : AffineIndependent ℝ v) (S : Set E)
    (x : stdSimplex ℝ (Fin 3)) :
    triangle v '' connectedComponentIn (triangle v ⁻¹' S) x =
      connectedComponentIn (S ∩ convexHull ℝ (Finset.univ.image v : Set E)) (triangle v x) := by
  rw [(isEmbedding_triangle hv).image_connectedComponentIn_eq, image_preimage_eq_inter_range,
    range_triangle hv]

/-- Two different vertices are the ends of the side on which some coordinate vanishes. -/
theorem exists_triangle_mem_segment_iff (hv : AffineIndependent ℝ v) {p q : E}
    (hp : p ∈ Finset.univ.image v) (hq : q ∈ Finset.univ.image v) (hpq : p ≠ q) :
    ∃ k, ∀ x, triangle v x ∈ segment ℝ p q ↔ x k = 0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  have hij : i ≠ j := fun h => hpq (congrArg v h)
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    clear hp hq hpq
    revert i j
    decide
  exact ⟨k, fun x => triangle_mem_segment_iff hv hij hki hkj⟩

/-- Every coordinate vanishes on the side between two vertices. -/
theorem exists_mem_segment_iff (hv : AffineIndependent ℝ v) (k : Fin 3) :
    ∃ p ∈ Finset.univ.image v, ∃ q ∈ Finset.univ.image v, p ≠ q ∧
      ∀ x, triangle v x ∈ segment ℝ p q ↔ x k = 0 := by
  obtain ⟨i, j, hij, hki, hkj⟩ : ∃ i j : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j := by
    revert k
    decide
  exact ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i), v j,
    Finset.mem_image_of_mem v (Finset.mem_univ j), hv.injective.ne hij,
    fun x => triangle_mem_segment_iff hv hij hki hkj⟩

/-- A normal arc has at most one point on each side, and a point on some side. -/
theorem side_of_isNormalArc {A : Set (stdSimplex ℝ (Fin 3))}
    (h : IsNormalArc A) :
    (∀ k, ∀ x ∈ A, x k = 0 → ∀ y ∈ A, y k = 0 → y = x) ∧ ∃ x ∈ A, ∃ k, x k = 0 := by
  obtain ⟨γ, -, rfl, hb, i, j, hij, hi, hj⟩ := h
  refine ⟨?_, γ 0, mem_range_self 0, i, (hi i).2 rfl⟩
  rintro k _ ⟨s, rfl⟩ hs _ ⟨t, rfl⟩ ht
  rcases (hb s).1 ⟨k, hs⟩ with rfl | rfl <;> rcases (hb t).1 ⟨k, ht⟩ with rfl | rfl
  · rfl
  · exact absurd (((hi k).1 hs).symm.trans ((hj k).1 ht)) hij
  · exact absurd (((hi k).1 ht).symm.trans ((hj k).1 hs)) hij
  · rfl

/-- The vertices of a triangle of a complex are affinely independent. -/
theorem affineIndependent_of_mem_faces {K : SimplicialComplex ℝ E} (hv : Function.Injective v)
    (hs : Finset.univ.image v ∈ K.faces) : AffineIndependent ℝ v :=
  let g : Fin 3 ↪ (Finset.univ.image v : Finset E) :=
    ⟨fun i => ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩,
      fun _ _ hij => hv (congrArg Subtype.val hij)⟩
  (K.indep hs).comp_embedding g

/-- **Normal arcs in one triangle.**  The zeros of a transverse smooth function meet a triangle of
the complex in normal arcs exactly when no component of their trace has two points on one side and
every component has a point on some side. -/
theorem meetsInNormalArcs_triangle_iff [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {f : E → ℝ} (hf : IsTransverseTo K f) (hd : IsSmoothNear K f) (hv : Function.Injective v)
    (hs : Finset.univ.image v ∈ K.faces) :
    MeetsInNormalArcs (triangle v) {y | f y = 0} ↔
      ∀ x ∈ triangle v ⁻¹' {y | f y = 0},
        (∀ k, x k = 0 → ∀ y ∈ connectedComponentIn (triangle v ⁻¹' {y | f y = 0}) x,
          y k = 0 → y = x) ∧
        ∃ y ∈ connectedComponentIn (triangle v ⁻¹' {y | f y = 0}) x, ∃ k, y k = 0 := by
  have hva := affineIndependent_of_mem_faces hv hs
  have h3 : (Finset.univ.image v).card = 3 := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  set S : Set E := {y | f y = 0}
  refine ⟨fun h x hx => ?_, fun h => ⟨?_, fun x hx => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := side_of_isNormalArc (h.2 x hx)
    exact ⟨fun k => h1 k x (mem_connectedComponentIn hx), h2⟩
  · refine Finite.of_finite_image (f := image (triangle v)) ?_
      (injective_triangle hva).image_injective.injOn
    refine (hf.finite_components hd hs h3).subset ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨triangle v x, ⟨hx, range_triangle hva ▸ mem_range_self x⟩,
      (image_connectedComponentIn_trace hva S x).symm⟩
  · have hx' : triangle v x ∈ S ∩ convexHull ℝ (Finset.univ.image v : Set E) :=
      ⟨hx, range_triangle hva ▸ mem_range_self x⟩
    have hC := image_connectedComponentIn_trace hva S x
    rcases hf.component hd hs h3 hx' with ⟨e, he⟩ | ⟨-, hoff⟩
    · let e' : unitInterval ≃ₜ connectedComponentIn (triangle v ⁻¹' S) x :=
        e.trans ((Homeomorph.setCongr hC.symm).trans
          ((isEmbedding_triangle hva).homeomorphImage _).symm)
      have he' : ∀ r, triangle v (e' r) = e r := fun r => by
        have := ((isEmbedding_triangle hva).homeomorphImage
          (connectedComponentIn (triangle v ⁻¹' S) x)).apply_symm_apply
            (Homeomorph.setCongr hC.symm (e r))
        exact congrArg Subtype.val this
      have hside : ∀ r, (∃ k, (e' r).1 k = 0) ↔ r = 0 ∨ r = 1 := fun r => by
        simp only [← triangle_mem_side_iff hva, he']
        rw [Subtype.ext_iff, Subtype.ext_iff]
        refine Iff.trans ?_ (he r)
        simp
      have hmem : ∀ r, (e' r).1 ∈ triangle v ⁻¹' S := fun r =>
        connectedComponentIn_subset _ _ (e' r).2
      have hvert : ∀ r i j, (e' r).1 i = 0 → (e' r).1 j = 0 → i = j := fun r i j hi hj => by
        by_contra hij
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, ∀ l, l ≠ k → l = i ∨ l = j := by
          clear hi hj
          revert i j
          decide
        have := (triangle_mem_convexHull_iff hva (t := {k})).2 fun l hl =>
          (hk l (by simpa using hl)).elim (fun h => h ▸ hi) fun h => h ▸ hj
        rw [Finset.image_singleton, Finset.coe_singleton, convexHull_singleton,
          mem_singleton_iff] at this
        refine hf.apply_vertex_ne_zero (K.down_closed hs ?_ (Finset.singleton_nonempty (v k)))
          (this ▸ hmem r)
        exact Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem v (Finset.mem_univ k))
      obtain ⟨i, hi⟩ := (hside 0).2 (Or.inl rfl)
      obtain ⟨j, hj⟩ := (hside 1).2 (Or.inr rfl)
      refine ⟨fun r => (e' r).1, IsEmbedding.subtypeVal.comp e'.isEmbedding, ?_, hside, i, j, ?_,
        fun k => ⟨fun hk => hvert 0 k i hk hi, fun hk => hk ▸ hi⟩,
        fun k => ⟨fun hk => hvert 1 k j hk hj, fun hk => hk ▸ hj⟩⟩
      · exact (range_comp Subtype.val e').trans (by
          rw [e'.range_coe, image_univ, Subtype.range_coe])
      · rintro rfl
        have := (h _ (hmem 0)).1 i hi _ (connectedComponentIn_eq (e' 0).2 ▸ (e' 1).2) hj
        exact one_ne_zero (e'.injective (Subtype.ext this))
    · obtain ⟨-, y, hy, k, hk⟩ := h x hx
      exact absurd ((triangle_mem_side_iff hva).2 hk) (hoff _ (hC ▸ mem_image_of_mem _ hy) _
        (Finset.mem_image_of_mem v (Finset.mem_univ k)))

/-- **Normal traces and normal arcs.**  For smooth functions in general position to the complex, all
surfaces `h j = 0`, `1 ≤ j ≤ n`, meet all triangles in normal arcs exactly when the traces are
normal and none of them has a closed component inside a triangle. -/
theorem forall_meetsInNormalArcs_iff [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    {h : ℕ → E → ℝ} {n : ℕ} (hf : ∀ j ∈ Finset.Icc 1 n, IsTransverseTo K (h j))
    (hd : ∀ j ∈ Finset.Icc 1 n, IsSmoothNear K (h j)) :
    (∀ j ∈ Finset.Icc 1 n, ∀ v : Fin 3 → E, Function.Injective v →
      Finset.univ.image v ∈ K.faces → MeetsInNormalArcs (triangle v) {y | h j y = 0}) ↔
    HasNormalTraces K h n ∧ ∀ j ∈ Finset.Icc 1 n, ∀ s ∈ K.faces, s.card = 3 →
      ∀ x ∈ {y | h j y = 0} ∩ convexHull ℝ (s : Set E),
        ∃ a ∈ connectedComponentIn ({y | h j y = 0} ∩ convexHull ℝ (s : Set E)) x,
          ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ a ∈ segment ℝ p q := by
  have hcard : ∀ s : Finset E, s.card = 3 →
      ∃ v : Fin 3 → E, Function.Injective v ∧ Finset.univ.image v = s := fun s hs => by
    refine ⟨fun i => (s.equivFinOfCardEq hs).symm i, Subtype.val_injective.comp
      (Equiv.injective _), Finset.ext fun x => ?_⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ Subtype.coe_prop _,
      fun hx => ⟨s.equivFinOfCardEq hs ⟨x, hx⟩, by simp⟩⟩
  constructor
  · intro H
    refine ⟨fun j hj s hs h3 p hp q hq hpq a ha b hb hab => ?_, fun j hj s hs h3 x hx => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := hcard s h3
      have hva := affineIndependent_of_mem_faces hv hs
      obtain ⟨k, hk⟩ := exists_triangle_mem_segment_iff hva hp hq hpq
      obtain ⟨x, rfl⟩ : a ∈ range (triangle v) := by
        rw [range_triangle hva]
        exact segment_subset_convexHull hp hq ha.2
      rw [← image_connectedComponentIn_trace hva] at hab
      obtain ⟨y, hy, rfl⟩ := hab
      have := (meetsInNormalArcs_triangle_iff (hf j hj) (hd j hj) hv hs).1 (H j hj v hv hs) x ha.1
      rw [this.1 k ((hk x).1 ha.2) y hy ((hk y).1 hb)]
    · obtain ⟨v, hv, rfl⟩ := hcard s h3
      have hva := affineIndependent_of_mem_faces hv hs
      obtain ⟨x, rfl⟩ : x ∈ range (triangle v) := by
        rw [range_triangle hva]
        exact hx.2
      obtain ⟨-, y, hy, k, hk⟩ :=
        (meetsInNormalArcs_triangle_iff (hf j hj) (hd j hj) hv hs).1 (H j hj v hv hs) x hx.1
      obtain ⟨p, hp, q, hq, hpq, h⟩ := exists_mem_segment_iff hva k
      rw [← image_connectedComponentIn_trace hva]
      exact ⟨_, mem_image_of_mem _ hy, p, hp, q, hq, hpq, (h y).2 hk⟩
  · rintro ⟨H1, H2⟩ j hj v hv hs
    have hva := affineIndependent_of_mem_faces hv hs
    have h3 : (Finset.univ.image v).card = 3 := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    refine (meetsInNormalArcs_triangle_iff (hf j hj) (hd j hj) hv hs).2 fun x hx => ⟨?_, ?_⟩
    · intro k hxk y hy hyk
      obtain ⟨p, hp, q, hq, hpq, h⟩ := exists_mem_segment_iff hva k
      refine injective_triangle hva (H1 j hj _ hs h3 p hp q hq hpq _ ⟨hx, (h x).2 hxk⟩ _
        ((h y).2 hyk) ?_)
      rw [← image_connectedComponentIn_trace hva]
      exact mem_image_of_mem _ hy
    · obtain ⟨a, ha, p, hp, q, hq, hpq, hside⟩ :=
        H2 j hj _ hs h3 (triangle v x) ⟨hx, range_triangle hva ▸ mem_range_self x⟩
      rw [← image_connectedComponentIn_trace hva] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      obtain ⟨k, hk⟩ := exists_triangle_mem_segment_iff hva hp hq hpq
      exact ⟨y, hy, k, (hk y).1 hside⟩

/-- **Normal traces of the stages of a chain.**  Let the surfaces `h j = 0` in a 3-manifold be in
general position to a mesh and let their pieces in the tetrahedra be discs.  Then their traces are
normal exactly when the surfaces meet all triangles of the mesh in normal arcs. -/
theorem hasNormalTraces_iff [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N]
    [IsManifold (𝓡 3) ∞ N] {O : Set N} {φ : E → N} {h : ℕ → N → ℝ} {g : ℕ → N → Circle} {n : ℕ}
    (hc : IsStageChain O h g n) (hKO : φ '' K.space ⊆ O) (hm : IsMeshed K φ h n)
    (hD : HasDiscPieces K (fun i => h i ∘ φ) n) :
    HasNormalTraces K (fun i => h i ∘ φ) n ↔
      ∀ j ∈ Finset.Icc 1 n, ∀ v : Fin 3 → E, Function.Injective v →
        Finset.univ.image v ∈ K.faces → MeetsInNormalArcs (φ ∘ triangle v) {x | h j x = 0} := by
  refine Iff.trans ?_ (forall_meetsInNormalArcs_iff hm.isTransverseTo fun j hj =>
    hm.isSmoothNear hc (Finset.mem_Icc.1 hj).2).symm
  exact (and_iff_left fun j hj s hs h3 x hx => hc.exists_mem_edge hKO hm hD hj hs h3 hx).symm

end Published2.Links.NormalTraces

end
