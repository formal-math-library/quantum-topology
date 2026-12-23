/-
Subdivisions by the flags of a smooth triangulation are the barycentric subdivisions.
-/
import Canon.Lemmas.Links2.Proofs.Triangulation.Cells
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PushField
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FlagSubdivision

/-!
# Flag subdivisions of smooth triangulations

In `Canon.SmoothTriangulation.IsFlagSubdivision` a function `F` assigns to every vertex of a smooth
triangulation `T'` a simplex of `T`; the vertex lies at the barycentre of the simplex, `T'` is
linear in the coordinates of `T`, and the vertices of a simplex of `T'` belong to a chain of
simplices of `T`.  The official `Published2.TriangulationCells.IsBarycentricSubdivision` asks in
addition that every simplex of `T` belong to a vertex and that every chain belong to a simplex of
`T'`.  Both follow, as the two triangulations fill the same manifold.

## Main result

* `Published2.Links.FlagSubdivision.isFlagSubdivision_iff`
-/

open Set
open Canon (SmoothTriangulation simplexBarycentre closedSimplex geometricRealization)
open Published2.TriangulationCells (IsBarycentricSubdivision)
open scoped Manifold

namespace Published2.Links.FlagSubdivision

open Links.Triangulation (equiv centroid_eq)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- The coordinates of a point in the triangulation and in the subdivision. -/
theorem coordinates_eq (h : T.IsFlagSubdivision T' F) (x : M) :
    (T.homeo.symm x).1 = ∑ v, (T'.homeo.symm x).1 v • simplexBarycentre (F v) := by
  obtain ⟨y, hy, hxy⟩ := h.exists_linear (T'.homeo.symm x)
  rw [← hy, ← T.homeo.symm_apply_apply y, ← hxy, T'.homeo.apply_symm_apply]

/-- A vertex as a point of the realisation. -/
theorem single_mem_realization (v : Fin T.numVertices) :
    (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ geometricRealization T.complex :=
  mem_iUnion₂.2 ⟨{v}, T.complex.singleton_mem v, single_mem_stdSimplex ℝ v, fun _ hw =>
    Pi.single_eq_of_ne (Finset.notMem_singleton.1 hw) _⟩

/-- Each vertex of the subdivision lies at the barycentre of its simplex. -/
theorem vertex_eq (h : T.IsFlagSubdivision T' F) (v : Fin T'.numVertices) :
    (T.homeo.symm (T'.homeo ⟨_, single_mem_realization v⟩)).1 = simplexBarycentre (F v) := by
  rw [coordinates_eq h, T'.homeo.symm_apply_apply]
  simp [Pi.single_apply]

/-- A set of vertices whose barycentre lies in the realisation is a simplex. -/
theorem mem_faces_of_barycentre {s : Finset (Fin T.numVertices)} (hs : s.Nonempty)
    (h : simplexBarycentre s ∈ geometricRealization T.complex) : s ∈ T.complex.faces := by
  obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 h
  refine (T.complex.isRelLowerSet_faces ht).2 (fun k hk => by_contra fun hkt => ?_) hs
  have := hst.2 k hkt
  rw [simplexBarycentre, if_pos hk, inv_eq_zero, Nat.cast_eq_zero] at this
  exact Finset.card_ne_zero_of_mem hk this

/-- Membership in a set of vertices, read off its barycentre. -/
theorem simplexBarycentre_apply_ne_zero {m : ℕ} {s : Finset (Fin m)} {k : Fin m} :
    simplexBarycentre s k ≠ 0 ↔ k ∈ s := by
  by_cases hk : k ∈ s
  · simp [simplexBarycentre, hk, Finset.card_ne_zero_of_mem hk]
  · simp [simplexBarycentre, hk]

/-- Every point of the realisation has coordinates in the subdivision. -/
theorem exists_coordinates (h : T.IsFlagSubdivision T' F) {z : Fin T.numVertices → ℝ}
    (hz : z ∈ geometricRealization T.complex) : ∃ t ∈ T'.complex.faces, ∃ y ∈ closedSimplex t,
      z = ∑ v, y v • simplexBarycentre (F v) := by
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm (T.homeo ⟨z, hz⟩)).2
  refine ⟨t, ht, _, hy, Eq.trans ?_ (coordinates_eq h _)⟩
  rw [T.homeo.symm_apply_apply]

/-- Every simplex belongs to a vertex of the subdivision, as its barycentre is a point. -/
theorem exists_eq (h : T.IsFlagSubdivision T' F) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : ∃ v, F v = s := by
  obtain ⟨t, ht, y, hyt, hy⟩ := exists_coordinates h (mem_iUnion₂.2
    ⟨s, hs, Canon.simplexBarycentre_mem_stdSimplex (T.complex.isRelLowerSet_faces hs).1⟩)
  have hsupp : ∀ v, y v ≠ 0 → v ∈ t := fun v hv => by_contra fun hvt => hv (hyt.2 v hvt)
  obtain ⟨v, hv, hmax⟩ := Canon.exists_forall_subset_of_chain (F := F)
    (s := Finset.univ.filter fun v => y v ≠ 0)
    (by
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hyt.1.2.trans_ne one_ne_zero)
      exact ⟨v, by simpa using hv⟩)
    (fun v hv w hw => h.chain t ht v (hsupp v (Finset.mem_filter.1 hv).2) w
      (hsupp w (Finset.mem_filter.1 hw).2))
  have hv0 := (Finset.mem_filter.1 hv).2
  refine ⟨v, Finset.ext fun k => ?_⟩
  have hterm : ∀ w, 0 ≤ y w * simplexBarycentre (F w) k := fun w =>
    mul_nonneg (hyt.1.1 w) ((Canon.simplexBarycentre_mem_stdSimplex (h.nonempty w)).1.1 k)
  have hk : simplexBarycentre s k = ∑ w, y w * simplexBarycentre (F w) k :=
    (congrFun hy k).trans (Finset.sum_apply _ _ _)
  rw [← simplexBarycentre_apply_ne_zero (s := s), hk, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg fun w _ => hterm w]
  refine ⟨fun hkv h0 => ?_, fun h0 => ?_⟩
  · exact mul_ne_zero hv0 (simplexBarycentre_apply_ne_zero.2 hkv) (h0 v (Finset.mem_univ v))
  · push Not at h0
    obtain ⟨w, -, hw⟩ := h0
    exact hmax w (by simpa using left_ne_zero_of_mul hw)
      (simplexBarycentre_apply_ne_zero.1 (right_ne_zero_of_mul hw))

/-- Every chain of simplices belongs to a simplex of the subdivision. -/
theorem mem_faces_of_chain (h : T.IsFlagSubdivision T' F) {s : Finset (Fin T'.numVertices)}
    (hs : s.Nonempty) (hF : ∀ v ∈ s, F v ∈ T.complex.faces)
    (hc : ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) : s ∈ T'.complex.faces := by
  obtain ⟨v, hv, hmax⟩ := Canon.exists_forall_subset_of_chain hs hc
  have hb := Canon.simplexBarycentre_mem_stdSimplex hs
  -- the point with equal coordinates at the vertices of the chain
  have hz : ∑ w, simplexBarycentre s w • simplexBarycentre (F w) ∈ closedSimplex (F v) := by
    refine ⟨(convex_stdSimplex ℝ _).sum_mem (fun w _ => hb.1.1 w) hb.1.2 fun w _ =>
      (Canon.simplexBarycentre_mem_stdSimplex (h.nonempty w)).1, fun k hk => ?_⟩
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w ∈ s
    · simp [simplexBarycentre, show k ∉ F w from fun hkw => hk (hmax w hw hkw)]
    · simp [hb.2 w hw]
  obtain ⟨t, ht, y, hyt, hy⟩ := exists_coordinates h (mem_iUnion₂.2 ⟨F v, hF v hv, hz⟩)
  have hmem : ∀ w, simplexBarycentre s w ≠ 0 → w ∈ s := fun w => simplexBarycentre_apply_ne_zero.1
  have hmem' : ∀ w, y w ≠ 0 → w ∈ t := fun w hw => by_contra fun hwt => hw (hyt.2 w hwt)
  have hsy := Canon.eq_of_sum_smul_simplexBarycentre_comp h.injective h.nonempty hb.1.1 hyt.1.1
    (fun i j hi hj => hc i (hmem i hi) j (hmem j hj))
    (fun i j hi hj => h.chain t ht i (hmem' i hi) j (hmem' j hj)) hy
  exact (T'.complex.isRelLowerSet_faces ht).2
    (fun w hw => hmem' w (hsy ▸ simplexBarycentre_apply_ne_zero.2 hw)) hs

/-- **Barycentric subdivisions.**  For all smooth triangulations `T` and `T'` of a manifold and
every function `F`: the triangulation `T'` is a subdivision of `T` by flags in the sense of the
proofs, with the simplices `F v` at its vertices `v`, exactly when it is the barycentric subdivision
of `T` in the official sense and every vertex `v` lies at the barycentre of the simplex `F v`. -/
theorem isFlagSubdivision_iff : T.IsFlagSubdivision T' F ↔
    IsBarycentricSubdivision (equiv T'.toTriangulation) (equiv T.toTriangulation) ∧
      ∀ v, (T.homeo.symm (T'.homeo ⟨_, single_mem_realization v⟩)).1 = simplexBarycentre (F v) := by
  constructor
  · intro h
    have hF : ∀ v, F v ∈ T.complex.faces := fun v =>
      mem_faces_of_barycentre (h.nonempty v) (vertex_eq h v ▸ Subtype.coe_prop _)
    refine ⟨⟨.ofBijective (fun v => ⟨F v, hF v⟩)
      ⟨fun v w hvw => h.injective (congrArg Subtype.val hvw), fun ⟨s, hs⟩ => ?_⟩,
      fun t => ⟨fun ht => ⟨?_, ?_, ?_⟩, fun ht => ?_⟩, fun x => ?_⟩, vertex_eq h⟩
    · obtain ⟨v, rfl⟩ := exists_eq h hs
      exact ⟨v, rfl⟩
    · exact ((T'.complex.isRelLowerSet_faces ht).1).image _
    · simp only [Finset.mem_image]
      rintro _ ⟨v, -, rfl⟩
      exact hF v
    · intro _ hs _ hs' _
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hs'
      exact h.chain t ht v hv w hw
    · exact mem_faces_of_chain h (Finset.image_nonempty.1 ht.1) (fun v _ => hF v) fun v hv w hw =>
        ht.2.2.total (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ hw)
    · refine (coordinates_eq h x).trans (Finset.sum_congr rfl fun v _ => congrArg _ ?_)
      exact (centroid_eq (h.nonempty v)).symm
  · rintro ⟨⟨b, hb, hx⟩, hv⟩
    have hne : ∀ v, (b v).1.Nonempty := fun v => (T.complex.isRelLowerSet_faces (b v).2).1
    have hx' : ∀ x, (T.homeo.symm x).1 =
        ∑ v, (T'.homeo.symm x).1 v • simplexBarycentre (b v).1 := fun x =>
      (hx x).trans (Finset.sum_congr rfl fun v _ => congrArg _ (centroid_eq (hne v)))
    obtain rfl : F = fun v => (b v).1 := funext fun v => by
      have hbv := (hv v).symm.trans (hx' _)
      have hbv' : simplexBarycentre (F v) = simplexBarycentre (b v).1 := by
        rw [T'.homeo.symm_apply_apply] at hbv
        simpa [Pi.single_apply] using hbv
      exact Finset.ext fun k => simplexBarycentre_apply_ne_zero.symm.trans <|
        (iff_of_eq (congrArg (fun z => z k ≠ 0) hbv')).trans simplexBarycentre_apply_ne_zero
    refine ⟨fun x => ⟨T.homeo.symm (T'.homeo x), ?_, (T.homeo.apply_symm_apply _).symm⟩, hne,
      Subtype.val_injective.comp b.injective, fun s hs v hv w hw => ?_⟩
    · rw [hx', T'.homeo.symm_apply_apply]
      rfl
    · exact ((hb s).1 hs).2.2.total (Finset.mem_image_of_mem _ hv) (Finset.mem_image_of_mem _ hw)

end Published2.Links.FlagSubdivision
