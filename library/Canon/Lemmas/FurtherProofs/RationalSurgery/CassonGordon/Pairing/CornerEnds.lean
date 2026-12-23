/-
The ends of the complement of marked points, and actions which fix the points.
-/
import Canon.Lemmas.Manifold.DiscreteSheets
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.CornerEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EndGluing

/-!
# The ends at marked points

The complement of marked points of a compact 4-manifold with disjoint charts at them has one end
for each, with base the unit sphere.  An action of a group which fixes the points and is orthogonal
in each chart, by representations which may differ from point to point, acts on the complement and
on the ends.

## Main definitions and results

* `CassonGordon.CornerLink`, `CassonGordon.CornerData.sphereEnd`,
  `CassonGordon.CornerData.isCylinderEnd_sphereEnd`.
* `CassonGordon.CornerData.IsCornerAction`, `CassonGordon.CornerData.IsCornerAction.action`.
-/

open Set Function Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open _root_.CassonGordon
open FurtherProofs.RationalSurgery

/-- The bases of the ends at points indexed by `ι`. -/
@[reducible] def CornerLink (ι : Type) : Type :=
  Sheets ι (RotSphere (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))))

/-- The polar coordinates on a base. -/
@[reducible] def linkBall {r : ℝ} (hr : 0 < r) :
    RotSphere (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) × ℝ ≃ₜ
      puncturedBall r :=
  polarBall hr

namespace CornerData

variable {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [T2Space P] [MulAction Γ P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [Finite ι] (C : CornerData Γ P ι)

/-- The cylinders at the points. -/
def sphereEnd (p : CornerLink ι × ℝ) : C.Punctured :=
  C.coord (Sheets.index p.1) (linkBall C.radius_pos (Sheets.proj p.1, -p.2))

/-- A cylinder at a point of the base. -/
theorem sphereEnd_mk (q : ι)
    (u : RotSphere (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))))
    (t : ℝ) : C.sphereEnd (Sheets.mk q u, t) = C.coord q (linkBall C.radius_pos (u, -t)) := rfl

/-- The cylinders are injective. -/
theorem injective_sphereEnd : Injective C.sphereEnd := by
  rintro ⟨l, t⟩ ⟨l', t'⟩ e
  obtain ⟨hq, hw⟩ := C.coord_eq_coord_iff.1 e
  have h := Prod.ext_iff.1 ((linkBall C.radius_pos).injective hw)
  refine Prod.ext ?_ (neg_injective h.2)
  show l = l'
  rw [← Sheets.mk_index_proj l, ← Sheets.mk_index_proj l', hq]
  exact congrArg _ h.1

/-- The cylinders are openly embedded. -/
theorem isOpenEmbedding_sphereEnd : IsOpenEmbedding C.sphereEnd := by
  have hs : ∀ q : ι, IsOpenEmbedding (Prod.map (Sheets.mk q) id :
      RotSphere (1 : Unit →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) × ℝ →
        CornerLink ι × ℝ) :=
    fun q => (Sheets.isOpenEmbedding_mk q).prodMap IsOpenEmbedding.id
  have hc : ∀ q : ι, IsOpenEmbedding fun p : RotSphere (1 : Unit →*
      (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) × ℝ => C.coord q
        (linkBall C.radius_pos (p.1, -p.2)) :=
    fun q => (C.isOpenEmbedding_coord q).comp ((linkBall C.radius_pos).isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (Homeomorph.neg ℝ).isOpenEmbedding))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.2 fun ⟨l, t⟩ => ?_) C.injective_sphereEnd fun S hS => ?_
  · refine ((hs (Sheets.index l)).continuousAt_iff (x := (Sheets.proj l, t))).1 ?_
    exact (hc _).continuous.continuousAt
  · have himg : C.sphereEnd '' S = ⋃ q,
        (fun p => C.coord q (linkBall C.radius_pos (p.1, -p.2))) ''
          (Prod.map (Sheets.mk q) id ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨⟨l, t⟩, hp, rfl⟩
        exact mem_iUnion.2 ⟨Sheets.index l, (Sheets.proj l, t), hp, rfl⟩
      · intro hy
        obtain ⟨q, ⟨u, t⟩, hp, rfl⟩ := mem_iUnion.1 hy
        exact ⟨_, hp, rfl⟩
    rw [himg]
    exact isOpen_iUnion fun q => (hc q).isOpenMap _ (hS.preimage (hs q).continuous)

/-- **The cylinders at times in `s`.** -/
theorem mem_sphereEnd_iff (x : C.Punctured) (s : Set ℝ) :
    x ∈ C.sphereEnd '' (univ ×ˢ s) ↔ (x : P) ∈ C.shell s := by
  constructor
  · rintro ⟨⟨l, t⟩, ⟨-, ht⟩, rfl⟩
    exact mem_iUnion.2 ⟨_, _, ⟨t, ht, norm_polarBall C.radius_pos _⟩, rfl⟩
  · intro hx
    obtain ⟨q, w, ⟨t, ht, hw⟩, hwx⟩ := mem_iUnion.1 hx
    have h := radiusAt_mem_Ioo C.radius_pos (-t)
    have hwm : w ∈ puncturedBall C.radius :=
      mem_puncturedBall.2 ⟨hw.trans_lt h.2, norm_pos_iff.1 (hw ▸ h.1)⟩
    obtain ⟨⟨u, t'⟩, he⟩ := (linkBall C.radius_pos).surjective ⟨w, hwm⟩
    have he' : (linkBall C.radius_pos (u, t') : EuclideanSpace ℝ (Fin 4)) = w :=
      congrArg Subtype.val he
    obtain rfl : t' = -t := (strictMono_radiusAt C.radius_pos).injective <| by
      rw [← hw, ← he', norm_polarBall]
    refine ⟨(Sheets.mk q u, t), ⟨trivial, ht⟩, Subtype.ext ?_⟩
    rw [sphereEnd_mk, he]
    exact hwx

/-- **The marked points give ends.** -/
theorem isCylinderEnd_sphereEnd [CompactSpace P] : IsCylinderEnd C.sphereEnd := by
  refine ⟨C.isOpenEmbedding_sphereEnd, fun t => ?_, fun t => ?_⟩
  · have e : C.sphereEnd '' (univ ×ˢ Ici t) =
        Subtype.val ⁻¹' ⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius (-t)) := by
      ext x
      rw [C.mem_sphereEnd_iff, C.mem_shell_Ici_iff t x.2]
      rfl
    rw [e]
    refine IsClosed.preimage continuous_subtype_val (isClosed_iUnion_of_finite fun q => ?_)
    exact ((isCompact_closedBall 0 _).image_of_continuousOn ((C.chart q).continuousOn_symm.mono
      ((closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos (-t)).2.le).trans
        (C.closedBall_subset q)))).isClosed
  · set B := ⋃ q, (C.chart q).symm '' ball 0 (radiusAt C.radius (-t))
    have hB : IsOpen B := isOpen_iUnion fun q => (C.chart q).isOpen_image_symm_of_subset_target
      isOpen_ball ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos (-t)).2.le)).trans
          (C.closedBall_subset q))
    have himg : (C.sphereEnd '' (univ ×ˢ Ioi t))ᶜ = (Subtype.val ⁻¹' Bᶜ : Set C.Punctured) := by
      ext x
      rw [mem_compl_iff, C.mem_sphereEnd_iff, mem_preimage, mem_compl_iff]
      refine not_congr ⟨fun hx => ?_, fun hx => C.shell_Ioi_subset t x.2 hx⟩
      obtain ⟨q, w, ⟨s, hs, hw⟩, e⟩ := mem_iUnion.1 hx
      refine mem_iUnion.2 ⟨q, w, mem_ball_zero_iff.2 (hw.trans_lt ?_), e⟩
      exact strictMono_radiusAt C.radius_pos (neg_lt_neg hs)
    rw [himg]
    refine Subtype.isCompact_iff.2 ?_
    rw [image_preimage_eq_of_subset]
    · exact hB.isClosed_compl.isCompact
    · intro x hx
      rw [Subtype.range_coe]
      rintro ⟨q, rfl⟩
      refine hx (mem_iUnion.2 ⟨q, 0, mem_ball_self (radiusAt_mem_Ioo C.radius_pos (-t)).1, ?_⟩)
      rw [← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]

/-- The middle level cuts off the core. -/
theorem compl_sphereEnd_eq_core :
    (C.sphereEnd '' (univ ×ˢ Ici 0))ᶜ = (Subtype.val ⁻¹' C.core : Set C.Punctured) := by
  ext x
  rw [mem_compl_iff, C.mem_sphereEnd_iff, C.mem_shell_Ici_iff 0 x.2, neg_zero]
  exact Iff.rfl

section Action

variable {G : Type} [CommGroup G] [MulAction G P]

/-- An action fixing the marked points, orthogonal in their charts and free away from them. -/
structure IsCornerAction (C : CornerData Γ P ι)
    (R : ι → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))) : Prop where
  /-- The domains of the charts are invariant. -/
  smul_mem : ∀ (g : G) (q : ι), ∀ x ∈ (C.chart q).source, g • x ∈ (C.chart q).source
  /-- The action in the charts. -/
  chart_smul : ∀ (g : G) (q : ι), ∀ x ∈ (C.chart q).source,
    C.chart q (g • x) = R q g (C.chart q x)
  /-- Off the points the action is free. -/
  free : ∀ (g : G) (x : P), x ∉ range C.centre → g • x = x → g = 1

variable {C} {R : ι → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hC : C.IsCornerAction R)

include hC

omit [T2Space P] [Finite ι] in
/-- The points are fixed. -/
theorem IsCornerAction.smul_centre (g : G) (q : ι) : g • C.centre q = C.centre q :=
  (C.chart q).injOn (hC.smul_mem g q _ (C.centre_mem q)) (C.centre_mem q)
    (by rw [hC.chart_smul g q _ (C.centre_mem q), C.chart_centre, map_zero])

/-- The action on the complement of the points. -/
@[reducible]
def IsCornerAction.action : MulAction G C.Punctured where
  smul g x := ⟨g • (x : P), fun ⟨q, e⟩ => x.2 ⟨q, by
    have h1 : g⁻¹ • C.centre q = (x : P) := by rw [e, inv_smul_smul]
    rwa [hC.smul_centre] at h1⟩⟩
  one_smul x := Subtype.ext (one_smul G (x : P))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : P))

/-- The action on the balls. -/
theorem IsCornerAction.smul_coord (g : G) (q : ι) {w w' : puncturedBall C.radius}
    (e : (w' : EuclideanSpace ℝ (Fin 4)) = R q g w) :
    g • ((C.coord q w : C.Punctured) : P) = (C.coord q w' : C.Punctured) :=
  (C.chart q).injOn (hC.smul_mem g q _ (C.coord_mem q w)) (C.coord_mem q w')
    (by rw [hC.chart_smul g q _ (C.coord_mem q w), C.chart_coord, C.chart_coord, e])

omit [T2Space P] [Finite ι] in
/-- The core is invariant. -/
theorem IsCornerAction.smul_mem_core (g : G) {x : P} (hx : x ∈ C.core) : g • x ∈ C.core :=
  fun hc => hx <| by
  obtain ⟨q, w, hw, e⟩ := mem_iUnion.1 hc
  have hwt : w ∈ (C.chart q).target := C.closedBall_subset q
    (closedBall_subset_closedBall (radiusAt_mem_Ioo C.radius_pos 0).2.le hw)
  have hx' : g⁻¹ • (C.chart q).symm w = x := by rw [e, inv_smul_smul]
  have hs := hC.smul_mem g⁻¹ q _ ((C.chart q).map_target hwt)
  refine mem_iUnion.2 ⟨q, R q g⁻¹ w, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 hw
  · rw [← hx', ← (C.chart q).left_inv hs, hC.chart_smul g⁻¹ q _ ((C.chart q).map_target hwt),
      (C.chart q).right_inv hwt]

end Action

end CornerData

end FurtherProofs.RationalSurgery.CassonGordon
