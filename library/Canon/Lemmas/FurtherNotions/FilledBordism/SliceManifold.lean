import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.FurtherNotions.FilledBordism.BoundaryFrame
import Canon.Lemmas.FurtherNotions.FramedPoints.BendProduct
import Canon.Lemmas.StableMappingClass.HomSpaces.SlabCharts

/-!
# Slices of bordisms with coloured boundary

A bordism with coloured boundary is the half of a bordism that crosses the bounding hyperplane
transversally.  It is a manifold with boundary, and so is its part at a height in an interval.

## Main definitions and results

* `FurtherNotions.bordismPoints σ`, `FurtherNotions.bordismSlice σ i c`: the points of a bordism, and those
  at the height `c` in the direction `i`.
* `FurtherNotions.exists_domainChart_half`: the half of a submanifold has charts in the half-space.
* `FurtherNotions.isSubmanifold_bordismSlice`, `FurtherNotions.isSubmersiveOnAt_bordismSlice`: a slice is a
  submanifold that crosses the hyperplane transversally.
-/

open Bundle Module Set HigherBord Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

section Half

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ} {N : Set V} {L H : V →L[ℝ] ℝ}

/-- The half of a submanifold on one side of a hyperplane that it crosses transversally has charts
in the half-space, and the hyperplane is their edge. -/
theorem exists_domainChart_half_coord [FiniteDimensional ℝ V] (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → IsSubmersiveOnAt (m + 1) N (L : V →ₗ[ℝ] ℝ) ⊤ y)
    (x : {y | y ∈ N ∧ 0 ≤ L y}) : ∃ C : DomainChart (𝓡∂ (m + 1)) {y | y ∈ N ∧ 0 ≤ L y},
      (x : V) ∈ C.source ∧ (0 < C.coord x 0 ↔ 0 < L x) := by
  rcases x.2.2.eq_or_lt with h0 | h0
  · obtain ⟨-, c, F, hc, hF, -, hs⟩ := hL x x.2.1 h0.symm
    obtain ⟨v, hv, hLv⟩ := hs 1 trivial
    obtain ⟨C, hC, hCx⟩ := StableMappingClass.HomSpaces.exists_domainChart_of_cut
      (K := {y | y ∈ N ∧ 0 ≤ L y}) hF hc isOpen_univ (mem_univ _) L 0 h0.symm hv hLv
      fun y _ => Iff.rfl
    exact ⟨C, hC, by rw [hCx, ← h0]⟩
  · obtain ⟨c, F, hc, hF⟩ := hN x x.2.1
    obtain ⟨C, hC, hCx⟩ := StableMappingClass.HomSpaces.exists_domainChart_of_agree
      (K := {y | y ∈ N ∧ 0 ≤ L y}) hF hc (isOpen_lt continuous_const L.continuous) h0
      fun y hy => and_iff_left (le_of_lt hy)
    exact ⟨C, hC, iff_of_true hCx h0⟩

/-- The half of a submanifold on one side of a hyperplane that it crosses transversally has charts
in the half-space. -/
theorem exists_domainChart_half [FiniteDimensional ℝ V] (hN : IsSubmanifold (m + 1) N)
    (hL : ∀ y ∈ N, L y = 0 → IsSubmersiveOnAt (m + 1) N (L : V →ₗ[ℝ] ℝ) ⊤ y)
    (x : {y | y ∈ N ∧ 0 ≤ L y}) :
    ∃ C : DomainChart (𝓡∂ (m + 1)) {y | y ∈ N ∧ 0 ≤ L y}, (x : V) ∈ C.source :=
  (exists_domainChart_half_coord hN hL x).imp fun _ h => h.1

/-- A linear map that is submersive on a submanifold together with the height is submersive on the
part at one height. -/
theorem isSubmersiveOnAt_inter_height {G : Type*} [AddCommGroup G] [Module ℝ G] {p : V →ₗ[ℝ] G}
    {T : Submodule ℝ G} {c : ℝ} {x : V} (hx : H x = c)
    (h : IsSubmersiveOnAt (m + 1) N (p.prod (H : V →ₗ[ℝ] ℝ)) (T.prod ⊤) x) :
    IsSubmersiveOnAt m (N ∩ {y | H y = c}) p T x := by
  have hd : fderiv ℝ (fun y => H y - c) x = H := (H.hasFDerivAt.sub_const c).fderiv
  have := HigherBord.IsSubmersiveOnAt.inter_level (g := fun y => H y - c)
    (H.contDiff.sub contDiff_const) (sub_eq_zero.2 hx) (hd.symm ▸ h)
  simpa only [sub_eq_zero] using this

end Half

/-- The coordinate of `ℝ^r × ℝ^d` that vanishes on the hyperplane. -/
def wallCoord (r d : ℕ) : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ :=
  (firstCoord r).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The height of a point of `ℝ^r × ℝ^d` in the direction `i`. -/
def heightCoord (r : ℕ) {d : ℕ} (i : Fin d) : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

section Points

variable {n d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The points of a bordism without parameters. -/
abbrev bordismPoints (σ : PBordSimplex r n d k 0) : Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}

/-- A bordism without parameters in terms of its points. -/
theorem eq_setOf_bordismPoints (σ : PBordSimplex r n d k 0) :
    σ.M = {x | (x.1, x.2.1) ∈ bordismPoints σ} := by
  ext x
  change x ∈ σ.M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ σ.M
  rw [← ExtSimplex.eq_vertex_zero x.2.2]

variable {σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k 0} {y : (Fin r → ℝ) × (Fin d → ℝ)}

/-- The vectors in the graph of a structured bordism are tangent vectors. -/
theorem exists_mem_tangentSpace {z : GraphInf (EuclideanSpace ℝ (Fin n)) E d 0}
    (hz : z ∈ σ.graphInf) (hzy : z.1.1 = Total.toInf (y.1, y.2, ExtSimplex.vertex 0)) :
    ∃ v ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, z.1.2 = (extendZero r v.1, v.2) := by
  obtain ⟨q, rfl⟩ := hz
  have hq := q.2.2
  rw [σ.toPBordSimplex.verticalSpace_eq_tangentSpace (eq_setOf_bordismPoints _) q.2.1,
    Total.toInf_injective hzy] at hq
  exact ⟨q.1.2, hq, rfl⟩

/-- A bordism crosses the hyperplane transversally. -/
theorem isSubmersiveOnAt_bordismPoints (h : GraphInf.IsTransverse σ.I σ.graphInf)
    (hy : y ∈ bordismPoints σ.toPBordSimplex) (h0 : wallCoord r d y = 0) :
    IsSubmersiveOnAt n (bordismPoints σ.toPBordSimplex) (wallCoord r d : _ →ₗ[ℝ] ℝ) ⊤ y := by
  obtain ⟨z, hz, hzy, hz0⟩ := h.1 _ ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy,
    Submodule.zero_mem _⟩, rfl⟩ ((firstCoord_apply _).symm.trans h0)
  obtain ⟨v, hv, hzv⟩ := exists_mem_tangentSpace hz hzy
  have hv0 : wallCoord r d v ≠ 0 := fun h => hz0 (by
    rw [hzv]
    exact (firstCoord_apply _).symm.trans h)
  refine (isSubmersiveOnAt_iff_map_tangentSpace hy).2 ⟨σ.isSubmanifold_base y hy, eq_top_iff.2
    fun w _ => ⟨(w / wallCoord r d v) • v, Submodule.smul_mem _ _ hv, ?_⟩⟩
  simp [hv0]

/-- Over the intervals of a direction the height has no critical points. -/
theorem exists_heightCoord_eq_one (hy : y ∈ bordismPoints σ.toPBordSimplex) {i : Fin d}
    (j : Fin (k i + 1)) (ha : (σ.I i).a j (ExtSimplex.vertex 0) ≤ heightCoord r i y)
    (hb : heightCoord r i y ≤ (σ.I i).b j (ExtSimplex.vertex 0)) :
    ∃ e ∈ tangentSpace (bordismPoints σ.toPBordSimplex) y, heightCoord r i e = 1 := by
  obtain ⟨-, h⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hy).1
    (σ.isSubmersiveOnAt_base i j y hy ha hb)
  obtain ⟨e, he, he1⟩ := h.ge (trivial : (fun _ => (1 : ℝ)) ∈ ⊤)
  exact ⟨e, he, congrFun he1 ⟨i, le_rfl⟩⟩

/-- The tangent vectors of a bordism are those of its half. -/
theorem exists_mfderiv_val_eq [NeZero n]
    (hW : ∀ x : {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord r d y},
      ∃ C : DomainChart (𝓡∂ n) {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord r d y},
        (x : (Fin r → ℝ) × (Fin d → ℝ)) ∈ C.source)
    (w : {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord r d y})
    {e : (Fin r → ℝ) × (Fin d → ℝ)} (he : e ∈ tangentSpace (bordismPoints σ.toPBordSimplex) w) :
    letI := DomainChart.chartedSpace hW
    ∃ v : TangentSpace (𝓡∂ n) w,
      mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) Subtype.val w v = e := by
  let _ := DomainChart.chartedSpace hW
  let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
    (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin d → ℝ)) Subtype.val w).toLinearMap
  have hle : LinearMap.range D ≤ tangentSpace (bordismPoints σ.toPBordSimplex) w := by
    rintro _ ⟨v, rfl⟩
    have h := σ.toPBordSimplex.mfderiv_mem_verticalSpace (J := Subtype.val) (fun w => w.2.1)
      ((DomainChart.contMDiff_val hW w).mdifferentiableAt (by simp)) v
    rwa [σ.toPBordSimplex.verticalSpace_eq_tangentSpace (eq_setOf_bordismPoints _) w.2.1] at h
  have := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [LinearMap.finrank_range_of_inj (f := D) (DomainChart.injective_mfderiv_val hW w),
      finrank_tangentSpace σ.isSubmanifold_base w.2.1, finrank_euclideanSpace_fin])
  exact this.ge he

end Points

section Slice

variable {m d r : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  {σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r (m + 1) d k 0} {i : Fin d} {c : ℝ}

/-- The points of a bordism at the height `c` in the direction `i`. -/
abbrev bordismSlice (σ : PBordSimplex r (m + 1) d k 0) (i : Fin d) (c : ℝ) :
    Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  bordismPoints σ ∩ {y | heightCoord r i y = c}

variable {j : Fin (k i + 1)} (ha : (σ.I i).a j (ExtSimplex.vertex 0) ≤ c)
  (hb : c ≤ (σ.I i).b j (ExtSimplex.vertex 0))

include ha hb

/-- A slice at a height in an interval is a submanifold. -/
theorem isSubmanifold_bordismSlice : IsSubmanifold m (bordismSlice σ.toPBordSimplex i c) := by
  intro y hy
  obtain ⟨e, he, he1⟩ := exists_heightCoord_eq_one hy.1 j (ha.trans_eq hy.2.symm)
    (hy.2.trans_le hb)
  obtain ⟨-, l, F, hl, hF, -⟩ := isSubmersiveOnAt_inter_height
    (p := (0 : (Fin r → ℝ) × (Fin d → ℝ) →ₗ[ℝ] ℝ)) (T := ⊥) hy.2
    ((isSubmersiveOnAt_iff_map_tangentSpace hy.1).2 ⟨σ.isSubmanifold_base y hy.1, by
      refine le_antisymm ?_ fun w hw => ?_
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨rfl, trivial⟩
      · exact ⟨w.2 • e, Submodule.smul_mem _ _ he, Prod.ext hw.1.symm (by simp [he1])⟩⟩)
  exact ⟨l, F, hl, hF⟩

/-- Such a slice crosses the hyperplane transversally. -/
theorem isSubmersiveOnAt_bordismSlice (h : GraphInf.IsTransverse σ.I σ.graphInf)
    {y : (Fin r → ℝ) × (Fin d → ℝ)} (hy : y ∈ bordismSlice σ.toPBordSimplex i c)
    (h0 : wallCoord r d y = 0) :
    IsSubmersiveOnAt m (bordismSlice σ.toPBordSimplex i c) (wallCoord r d : _ →ₗ[ℝ] ℝ) ⊤ y := by
  have ha' := ha.trans_eq hy.2.symm
  have hb' := hy.2.trans_le hb
  obtain ⟨e, he, he1⟩ := exists_heightCoord_eq_one hy.1 j ha' hb'
  obtain ⟨z, hz, hzy, hz0, hzi⟩ := h.2 i j _ ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy.1,
    Submodule.zero_mem _⟩, rfl⟩ ((firstCoord_apply _).symm.trans h0) ha' hb'
  obtain ⟨v, hv, hzv⟩ := exists_mem_tangentSpace hz hzy
  have hv0 : wallCoord r d v ≠ 0 := fun h => hz0 (by
    rw [hzv]
    exact (firstCoord_apply _).symm.trans h)
  have hvi : heightCoord r i v = 0 := by
    have := hzi i le_rfl
    rw [hzv] at this
    exact this
  refine isSubmersiveOnAt_inter_height hy.2 ((isSubmersiveOnAt_iff_map_tangentSpace hy.1).2
    ⟨σ.isSubmanifold_base y hy.1, le_antisymm (fun _ _ => ⟨trivial, trivial⟩) fun w _ =>
      ⟨((w.1 - w.2 * wallCoord r d e) / wallCoord r d v) • v + w.2 • e,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ he), ?_⟩⟩)
  exact Prod.ext (by simp [hv0]) (by simp [hvi, he1])

end Slice

end FurtherNotions
