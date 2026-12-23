/-
Analytic data of a fixed long neck for the paths that look like those of longer necks.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.FixedNeck
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.MarkedData

/-!
# Analytic data of a fixed long neck

The path of a model of a long neck is the complex structure where a point is in a band of the neck.
So the tuples with a point in the band may be added to the open set of its data, and a closed set of
tuples without repeated and marked points may be taken out.  This applies to the tuples at which the
path is changed to look like that of a longer neck.

## Main results

* `FurtherTheory.FloerNaturality.exists_analyticData_isNeckModel`: the data.
* `FurtherTheory.FloerNaturality.notMem_modelMarked_of_mem_untwistCore`: the tuples at which the
  path is changed have no marked points.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend

section Core

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c c₀ : BoundaryCoordinates X 1} {l r : ℝ} {m : ℕ} {K₃ : Set (SymmetricProductSpace X m)}

/-- **The tuples at which the path is changed have no marked points**, when none is in the annulus
of the cut-off. -/
theorem notMem_modelMarked_of_mem_untwistCore (hc : IsShrunkCoordinate c c₀ l) (hlr : 8 * l ≤ r)
    (hr : 3 * r ≤ 1) {Mk : Set X} (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀ ∧ a ∉ Mk)
    (hann : ∀ a ∈ Mk, a ∈ (c₀.coord 0).source →
      ‖c₀.coord 0 a‖ < 3 * r / 4 ∨ 9 * r / 4 < ‖c₀.coord 0 a‖)
    {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} (hq : q ∈ untwistCore r K₃)
    {z : ModelSurface c} (hz : z ∈ points (neckZoneChart c c₀ r q)) : z ∉ modelMarked c Mk := by
  have hqs := untwistCore_subset hc hlr hr (fun x hx a ha => (hfar x hx a ha).1) hq
  have he := ((mem_neckZoneChart_source_iff hc hlr hr).1 hqs).2.2
  obtain ⟨hU, hζ, hfζ, ⟨hes, -⟩, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hqs
  obtain ⟨hxq, ⟨hr1, hr2⟩, -⟩ := hq
  set a := (neckAnnulus c₀ r).symm q.2.1 with hadef
  have ha₀ : a ∈ (c₀.coord 0).source := (c₀.coord 0).map_target hζ.2
  have hval : c₀.coord 0 a = q.2.1 := (c₀.coord 0).right_inv hζ.2
  have has : a ∈ (oldMap c).source := oldPiece_source_subset c hfζ
  have hold : ∀ b ∈ points q.1, b ∈ (oldMap c).source := fun b hb =>
    oldPiece_source_subset c (hU b hb).2
  have hpts : points (neckZoneChart c c₀ r q) =
      newMap c q.2.2 ::ₘ oldMap c a ::ₘ (points q.1).map (oldMap c) :=
    points_zoneChart _ _ _ _ _ _ _ q
  obtain ⟨⟨hns, hnc⟩, hnv⟩ := neck_coord c hc.target
  have hn₀ := ((hc.mem_source _).1 hnc).1
  have hnl : ‖c₀.coord 0 ((c.coord 0).symm (3 / 4))‖ = 3 / 4 * l := by
    rw [hc.coord_eq _ hnc, hnv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.pos.le]
    norm_num
    ring
  rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hz
  rintro (rfl | ⟨b, ⟨hbM, hbc⟩, rfl⟩)
  · rcases hz with hz | hz | hz
    · obtain ⟨-, -, hys, hyv⟩ := coord_of_oldMap_eq_newMap c hns hes hz
      refine he ⟨torusCoordinates.coord 0 q.2.2, mem_closedBall_zero_iff.2 ?_,
        (torusCoordinates.coord 0).left_inv hys⟩
      rw [hyv, hnv, norm_inv]
      norm_num
    · have h := (oldMap c).injOn hns has hz
      rw [h, hval] at hnl
      linarith [hc.pos]
    · obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.1 hz
      have h := (oldMap c).injOn (hold x hx) hns hxe
      have := norm_coord_of_mem_farSide (hfar _ hxq x hx).1 (h ▸ hn₀)
      rw [h, hnl] at this
      linarith [hc.le_one]
  · have hbs : b ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c hbc
    rcases hz with hz | hz | hz
    · exact hbc (coord_of_oldMap_eq_newMap c hbs hes hz).1
    · obtain rfl := (oldMap c).injOn hbs has hz
      rcases hann _ hbM ha₀ with h | h <;> rw [hval] at h <;> linarith
    · obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.1 hz
      obtain rfl := (oldMap c).injOn (hold x hx) hbs hxe
      exact (hfar _ hxq _ hx).2 hbM

end Core

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **Data of a long neck with a band of the neck**, without a closed set of tuples. -/
theorem exists_analyticData_isNeckModel (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
    {C : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))} (hC : IsClosed C)
    (hnd : ∀ y ∈ C, (points y).Nodup) (hCB : ∀ y ∈ C, ∀ a ∈ points y, a ∉ A'.marked) :
    IsNearlySymmetricPathFor
        (X := SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d)
        SymmetricProductSpace.mk
        (A'.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ neckBand c S.coord (t ^ 4) 2}) A'.metric J' ∧
      ∃ A₂ : AnalyticData (modelDiagram D c hc hdis), A₂.metric = A'.metric ∧
        A₂.nearDiagonal =
          (A'.nearDiagonal ∪ {y | ∃ a ∈ points y, a ∈ neckBand c S.coord (t ^ 4) 2}) \ C ∧
        A₂.IsPath J' := by
  have hpath := isNearlySymmetricPathFor_union hM.isPath
    (V' := {y : SymmetricProductSpace (modelDiagram D c hc hdis).Surface
      (modelDiagram D c hc hdis).d | ∃ a ∈ points y, a ∈ neckBand c S.coord (t ^ 4) 2})
    fun s hs y ⟨a, ha, hab⟩ v => hM.eq_I_band s hs y ⟨a, ha, Or.inr hab⟩ v
  refine ⟨hpath, ?_⟩
  have hl4 : 4 * t ^ 20 < t ^ 4 := by
    have h := hM.radii
    have := pow_pos hM.pos 20
    have := pow_pos hM.pos 5
    linarith
  -- the closed band
  set R : Set D.Surface := (S.coord.coord 0).symm '' {ζ | t ^ 4 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2} with hR
  have hRt : {ζ : ℂ | t ^ 4 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2} ⊆ (S.coord.coord 0).target := fun ζ hζ => by
    rw [S.target, mem_ball_zero_iff]
    linarith [hζ.2]
  have hRc : IsCompact R := by
    refine IsCompact.image_of_continuousOn ?_ ((S.coord.coord 0).continuousOn_symm.mono hRt)
    exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun ζ hζ => mem_closedBall_zero_iff.2 hζ.2
  have hRs : ∀ a ∈ R, a ∈ (S.coord.coord 0).source ∧ a ∉ (c.coord 0).source := by
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨(S.coord.coord 0).map_target (hRt hζ), fun h => ?_⟩
    have := ((hM.shrunk.mem_source _).1 h).2
    rw [(S.coord.coord 0).right_inv (hRt hζ)] at this
    linarith [hζ.1]
  have hRo : ∀ a ∈ R, a ∈ (oldPiece c).source := fun a ha => mem_oldPiece_source c hc (hRs a ha).2
  have hUo : IsOpen (neckBand c S.coord (t ^ 4) 2) :=
    (oldMap c).isOpen_image_of_subset_source ((oldMap c).open_source.inter
      ((S.coord.coord 0).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))) inter_subset_left
  have hF : IsClosed (oldMap c '' R) :=
    (hRc.image_of_continuousOn ((oldMap c).continuousOn.mono fun a ha =>
      oldPiece_source_subset c (hRo a ha))).isClosed
  have hUF : neckBand c S.coord (t ^ 4) 2 ⊆ oldMap c '' R := by
    rintro _ ⟨a, ⟨-, ha₀, h1, h2⟩, rfl⟩
    exact mem_image_of_mem _ ⟨_, ⟨h1.le, h2.le⟩, (S.coord.coord 0).left_inv ha₀⟩
  obtain ⟨A₂, hm, hn⟩ := exists_analyticData_of_subset_union A' hUo hF hUF
    (disjoint_left.2 fun z hz hcirc => by
      obtain ⟨a, ha, rfl⟩ := hz
      have hoff : oldPiece c a ∈ modelOff D c :=
        (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) (hRo a ha)).2
          fun h => (circles_subset (hc := S.target) (hdis := S.disjoint) h).2 (hRs a ha).1
      obtain ⟨k, hk⟩ := mem_iUnion.1 hcirc
      exact hoff (hk.elim (fun h => Or.inl (mem_iUnion.2 ⟨k, h⟩))
        fun h => Or.inr (mem_iUnion.2 ⟨k, h⟩)))
    A'.isData.1 subset_union_right A'.w_mem A'.meetsEveryRegion hC hnd hCB
  refine ⟨A₂, hm, hn, ?_⟩
  show IsNearlySymmetricPathFor SymmetricProductSpace.mk A₂.nearDiagonal A₂.metric J'
  rw [hm, hn]
  exact isNearlySymmetricPathFor_sdiff A'.isData.2.2.2.2.2.2 hpath hnd

end FurtherTheory.FloerNaturality

end
