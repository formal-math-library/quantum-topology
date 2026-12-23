/-
Copies and twists of manifolds with corner actions.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.CornerEnds

/-!
# Copies and twists

Copies of a manifold are oriented sheet by sheet, and marked points with a corner action give
marked points on the copies.  An action can be twisted by an automorphism of the group.

## Main definitions and results

* `Manifold.Sheets.orientation`, `Manifold.Sheets.preserves_mk`.
* `CassonGordon.CornerData.sheets`, `CassonGordon.CornerData.IsCornerAction.sheets`.
* `CassonGordon.Twist`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold.Sheets

open _root_.Manifold.Sheets

variable {ι N E H : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H N]
  [IsManifold I 1 N]

/-- The copies oriented one by one. -/
def orientation (o : ι → Manifold.Orientation I N) : Manifold.Orientation I (Sheets ι N) where
  toFun q := ((o (index q)).comap (proj : Sheets ι N → N) isLocalDiffeomorph_proj.contMDiff
    fun x => (isLocalDiffeomorph_proj (n := 1) x).bijective_mfderiv one_ne_zero).toFun q
  locally_const q₀ := by
    filter_upwards [((o (index q₀)).comap (proj : Sheets ι N → N)
      isLocalDiffeomorph_proj.contMDiff
      fun x => (isLocalDiffeomorph_proj (n := 1) x).bijective_mfderiv one_ne_zero).locally_const q₀,
      (isOpen_index (N := N) (index q₀)).mem_nhds rfl] with q hq hi
    have hi' : index q = index q₀ := hi
    rw [hi']
    exact hq

/-- A copy carries its orientation. -/
theorem preserves_mk (o : ι → Manifold.Orientation I N) (i : ι) :
    (o i).Preserves (orientation o) (mk i : N → Sheets ι N) := fun x => by
  refine Orientation.PreservesAt.of_comp_left (o'' := o i) (g := (proj : Sheets ι N → N)) ?_
    (Orientation.preservesAt_id (o i) x) ?_ ?_
  · exact Orientation.preserves_comap (o i) (proj : Sheets ι N → N)
      isLocalDiffeomorph_proj.contMDiff
      (fun y => (isLocalDiffeomorph_proj (n := 1) y).bijective_mfderiv one_ne_zero) (mk i x)
  · exact (isLocalDiffeomorph_proj (n := 1)).contMDiff.mdifferentiableAt one_ne_zero
  · exact (contMDiff_mk (n := 1) i).mdifferentiableAt one_ne_zero

end FurtherProofs.RationalSurgery.Manifold.Sheets

namespace FurtherProofs.RationalSurgery.CassonGordon

open FurtherProofs.RationalSurgery

/-- A manifold with its action twisted by an endomorphism of the group. -/
def Twist {G : Type} [Group G] (_α : G →* G) (P : Type) : Type := P

namespace Twist

variable {G : Type} [Group G] (α : G →* G) (P : Type)

instance [TopologicalSpace P] : TopologicalSpace (Twist α P) :=
  inferInstanceAs (TopologicalSpace P)

instance [TopologicalSpace P] [T2Space P] : T2Space (Twist α P) := inferInstanceAs (T2Space P)

instance [TopologicalSpace P] [CompactSpace P] : CompactSpace (Twist α P) :=
  inferInstanceAs (CompactSpace P)

instance [MulAction G P] : MulAction G (Twist α P) where
  smul g x := HSMul.hSMul (α := G) (β := P) (α g) x
  one_smul x := by
    show HSMul.hSMul (α := G) (β := P) (α 1) x = x
    rw [map_one]
    exact one_smul G (show P from x)
  mul_smul g h x := by
    show HSMul.hSMul (α := G) (β := P) (α (g * h)) x =
      HSMul.hSMul (α := G) (β := P) (α g) (HSMul.hSMul (α := G) (β := P) (α h) x)
    rw [map_mul]
    exact mul_smul (α g) (α h) (show P from x)

instance [TopologicalSpace P] [MulAction G P] [ContinuousConstSMul G P] :
    ContinuousConstSMul G (Twist α P) :=
  ⟨fun g => (continuous_const_smul (α g) : Continuous fun x : P => α g • x)⟩

instance {H : Type} [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P] :
    ChartedSpace H (Twist α P) :=
  inferInstanceAs (ChartedSpace H P)

instance {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I n P] : IsManifold I n (Twist α P) :=
  inferInstanceAs (IsManifold I n P)

end Twist

namespace CornerData

variable {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [MulAction Γ P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [IsManifold (𝓡 4) ∞ P] [Nonempty P]
  (C : CornerData Γ P ι) (κ : Type)

/-- The chart of a marked point on a copy. -/
def sheetsChart (q : κ × ι) : OpenPartialHomeomorph (Sheets κ P) (EuclideanSpace ℝ (Fin 4)) :=
  ((Sheets.isOpenEmbedding_mk (N := P) q.1).toOpenPartialHomeomorph _).symm.trans (C.chart q.2)

omit [IsManifold (𝓡 4) ∞ P] in
/-- The domain of a chart on a copy. -/
theorem mem_source_sheetsChart {q : κ × ι} {x : Sheets κ P} :
    x ∈ (C.sheetsChart κ q).source ↔
      Sheets.index x = q.1 ∧ Sheets.proj x ∈ (C.chart q.2).source := by
  simp only [sheetsChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨⟨y, rfl⟩, h⟩
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at h
    exact ⟨rfl, h⟩
  · rintro ⟨h1, h2⟩
    have e : Sheets.mk q.1 (Sheets.proj x) = x := by rw [← h1, Sheets.mk_index_proj]
    refine ⟨⟨_, e⟩, ?_⟩
    rw [← e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    exact h2

omit [IsManifold (𝓡 4) ∞ P] in
/-- A chart on a copy at a point of the copy. -/
theorem sheetsChart_mk (q : κ × ι) (y : P) : C.sheetsChart κ q (Sheets.mk q.1 y) =
    C.chart q.2 y := by
  simp [sheetsChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

omit [IsManifold (𝓡 4) ∞ P] in
/-- A chart on a copy is the chart of the projection. -/
theorem sheetsChart_eqOn (q : κ × ι) :
    EqOn (C.sheetsChart κ q) (C.chart q.2 ∘ Sheets.proj) (C.sheetsChart κ q).source := by
  intro x hx
  have e : Sheets.mk q.1 (Sheets.proj x) = x := by
    rw [← (C.mem_source_sheetsChart κ).1 hx |>.1, Sheets.mk_index_proj]
  rw [← e]
  exact C.sheetsChart_mk κ q _

/-- The marked points on the copies. -/
def sheets : CornerData Γ (Sheets κ P) (κ × ι) where
  chart := C.sheetsChart κ
  contMDiffOn_chart q := ((C.contMDiffOn_chart q.2).comp
    Sheets.isLocalDiffeomorph_proj.contMDiff.contMDiffOn
    fun _ hx => ((C.mem_source_sheetsChart κ).1 hx).2).congr (C.sheetsChart_eqOn κ q)
  contMDiffOn_symm q := by
    refine (((Sheets.contMDiff_mk (n := ∞) q.1).comp_contMDiffOn (C.contMDiffOn_symm q.2)).mono
      fun _ hx => hx.1).congr fun w hw => ?_
    simp [sheetsChart]
  rot := C.rot
  centre q := Sheets.mk q.1 (C.centre q.2)
  centre_mem q := (C.mem_source_sheetsChart κ).2 ⟨rfl, C.centre_mem q.2⟩
  chart_centre q := (C.sheetsChart_mk κ q _).trans (C.chart_centre q.2)
  smul_mem h q x hx := (C.mem_source_sheetsChart κ).2
    ⟨((C.mem_source_sheetsChart κ).1 hx).1,
      C.smul_mem h q.2 _ ((C.mem_source_sheetsChart κ).1 hx).2⟩
  chart_smul h q x hx := by
    obtain ⟨h1, h2⟩ := (C.mem_source_sheetsChart κ).1 hx
    have e : x = Sheets.mk q.1 (Sheets.proj x) := by rw [← h1, Sheets.mk_index_proj]
    rw [e, Sheets.smul_mk, C.sheetsChart_mk, C.sheetsChart_mk, C.chart_smul h q.2 _ h2]
  disjoint q q' hne := disjoint_left.2 fun x hx hx' => by
    obtain ⟨h1, h2⟩ := (C.mem_source_sheetsChart κ).1 hx
    obtain ⟨h1', h2'⟩ := (C.mem_source_sheetsChart κ).1 hx'
    exact disjoint_left.1 (C.disjoint fun e => hne (Prod.ext (h1.symm.trans h1') e)) h2 h2'
  radius := C.radius
  radius_pos := C.radius_pos
  closedBall_subset q w hw := by
    have := C.closedBall_subset q.2 hw
    simp [sheetsChart, this]
  free h x hx e := C.free h (Sheets.proj x)
    (fun ⟨j, hj⟩ => hx ⟨(Sheets.index x, j), by
      show Sheets.mk _ (C.centre j) = x
      rw [hj, Sheets.mk_index_proj]⟩) (congrArg Sheets.proj e)

/-- An action on a manifold acts on the marked points of the copies. -/
theorem IsCornerAction.sheets [T2Space P] [Finite ι] {G : Type} [CommGroup G] [MulAction G P]
    {R : ι → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
    (hC : C.IsCornerAction R) : (C.sheets κ).IsCornerAction fun q : κ × ι => R q.2 where
  smul_mem g q x hx := (C.mem_source_sheetsChart κ).2
    ⟨((C.mem_source_sheetsChart κ).1 hx).1,
      hC.smul_mem g q.2 _ ((C.mem_source_sheetsChart κ).1 hx).2⟩
  chart_smul g q x hx := by
    obtain ⟨h1, h2⟩ := (C.mem_source_sheetsChart κ).1 hx
    have e : x = Sheets.mk q.1 (Sheets.proj x) := by rw [← h1, Sheets.mk_index_proj]
    show C.sheetsChart κ q (g • x) = R q.2 g (C.sheetsChart κ q x)
    rw [e, Sheets.smul_mk, C.sheetsChart_mk, C.sheetsChart_mk, hC.chart_smul g q.2 _ h2]
  free g x hx e := hC.free g (Sheets.proj x)
    (fun ⟨j, hj⟩ => hx ⟨(Sheets.index x, j), by
      show Sheets.mk _ (C.centre j) = x
      rw [hj, Sheets.mk_index_proj]⟩) (congrArg Sheets.proj e)

end CornerData

end FurtherProofs.RationalSurgery.CassonGordon
