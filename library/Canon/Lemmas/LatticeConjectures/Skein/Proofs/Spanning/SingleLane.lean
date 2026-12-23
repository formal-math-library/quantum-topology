/-
One straight ribbon along every edge, out of coupons joined by ribbons in the boxes of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.BandBox
import Canon.Lemmas.LatticeConjectures.Skein.Spanning.LaneExpr

/-!
# One lane along every edge

Where each edge carries, in a box, two coupons joined by one ribbon over the centre, and the
further data stay near the vertices, the graph has a single straight lane along the middle of
every edge and lies otherwise in the low pieces at the vertices. It then runs straight through
every box over the centre of the middle part of an edge.

## Main definitions

* `LatticeConjectures.Skein.laneAcross`: the fixed position across an edge of a place in a row.
* `LatticeConjectures.Skein.laneProfile`: the profiles with this position across.
* `LatticeConjectures.Skein.middleLines`: the middle lines of the middle parts of the edges.
* `LatticeConjectures.Skein.lowPieces`: the part below the content boxes' middle height.
* `LatticeConjectures.Skein.IsSingleLanes`: one lane along every edge.

## Main results

* `LatticeConjectures.Skein.isSingleLanes_of_figure_eq`: coupons joined in boxes give one lane.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v w u

noncomputable section

namespace LatticeConjectures.Skein

/-- The position across an edge of a place in a row. -/
def laneAcross (r : ℝ) : ℝ :=
  Real.arctan (r - 1 / 2) / 4

/-- The centre of a row is over the middle of the edge. -/
theorem laneAcross_half : laneAcross (1 / 2) = 0 := by
  simp [laneAcross]

/-- The profile with the given position along the edge and the fixed position across it. -/
def laneProfile (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (ha' : ∀ h, 0 < deriv a h)
    (ham : ∀ h, a h ∈ Ioo (0 : ℝ) 1) : BandProfile where
  along := a
  across := laneAcross
  contDiff_along := ha
  contDiff_across := (Real.contDiff_arctan.comp (contDiff_id.sub contDiff_const)).div_const _
  deriv_along_pos := ha'
  deriv_across_pos r := by
    rw [show deriv laneAcross r = _ from
      (((hasDerivAt_id r).sub_const (1 / 2)).arctan.div_const 4).deriv]
    positivity
  along_mem := ham
  across_mem r := by
    have h1 := Real.neg_pi_div_two_lt_arctan (r - 1 / 2)
    have h2 := Real.arctan_lt_pi_div_two (r - 1 / 2)
    have h4 := Real.pi_lt_four
    constructor <;> simp only [laneAcross] <;> linarith

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ)

/-- The middle lines of the edges between the levels `3 / 64` and `61 / 64`. -/
def middleLines : Set (ℝ × ℝ × ℝ) :=
  ⋃ e, (fun t => G.bandMap e (t, 0, 0)) '' Icc (3 / 64 : ℝ) (61 / 64)

/-- The vertex pieces below the level `19 / 16`. -/
def lowPieces : Set (ℝ × ℝ × ℝ) :=
  ⋃ v, G.vertexMap v '' (vertexCoreDom ∩ {p | p.2.1 < 19 / 16})

/-- A point of an edge near one of its ends lies in the low pieces. -/
theorem bandMap_mem_lowPieces {e : E} {q : ℝ × ℝ × ℝ} (hq : q ∈ bandCoreDom)
    (ht : q.1 < 3 / 64 ∨ 61 / 64 < q.1) : G.bandMap e q ∈ lowPieces G := by
  obtain ⟨v, p, hp, he, hy, hz, hx⟩ := G.exists_vertexMap_eq (bandCoreDom_subset hq)
    (ht.imp (fun h => by linarith) fun h => by linarith)
  have h0 : 0 < min q.1 (1 - q.1) := lt_min hq.1.1 (by linarith [hq.1.2])
  have h1 : min q.1 (1 - q.1) < 3 / 64 :=
    ht.elim min_lt_of_left_lt fun h => min_lt_of_right_lt (by linarith)
  refine mem_iUnion.2 ⟨v, p, ⟨⟨hx (abs_lt.2 hq.2.1), ⟨?_, ?_⟩, hz ▸ hq.2.2⟩, ?_⟩, he.symm⟩
  · linarith
  · linarith
  · change p.2.1 < 19 / 16
    linarith

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coordinates of a box over the middle of the cube. -/
theorem BandProfile.coords_middle (P : BandProfile) (h0 : P.across (1 / 2) = 0) (h : ℝ) :
    P.coords (1 / 2, 1 / 2, h) = (P.along h, 0, 0) := by
  simp only [BandProfile.coords, h0, bandDepth_half, neg_zero]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The column over the centre is carried by two boxes over the middle line to the same points. -/
theorem exists_column_bandBox_eq (e : E) {P P' : BandProfile} (h0 : P.across (1 / 2) = 0)
    (h0' : P'.across (1 / 2) = 0) {a : C × Bool}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (boundary (FreeMonoidalCategory.of a)).column) {h' : ℝ}
    (hh : P'.along h' = P.along z.1.2.2) :
    ∃ z' ∈ (boundary (FreeMonoidalCategory.of a)).column, z'.1 = (1 / 2, 1 / 2, h') ∧
      (P'.bandBox G e z'.1, fderiv ℝ (P'.bandBox G e) z'.1 z'.2.1,
          fderiv ℝ (P'.bandBox G e) z'.1 z'.2.2.1, z'.2.2.2) =
        (P.bandBox G e z.1, fderiv ℝ (P.bandBox G e) z.1 z.2.1,
          fderiv ℝ (P.bandBox G e) z.1 z.2.2.1, z.2.2.2) := by
  obtain ⟨b, hb, x, hx, y, hy, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hz
  obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb
  obtain ⟨hj1, hj2⟩ := rowY_single j
  simp only [hj1, hj2, mul_one, mul_zero] at e1 e2 e5 e6 e7 e8
  obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, col⟩ := z
  dsimp only at e1 e2 e3 e4 e5 e6 e7 e8 hh ⊢
  subst e1 e2 e3 e4 e5 e6 e7 e8
  set k := deriv P.along p3 / deriv P'.along h' with hk
  have hk0 : 0 < k := div_pos (P.deriv_along_pos _) (P'.deriv_along_pos _)
  have hka : deriv P'.along h' * k = deriv P.along p3 :=
    mul_div_cancel₀ _ (P'.deriv_along_pos h').ne'
  refine ⟨((1 / 2, 1 / 2, h'), (0, 0, k * x * outward a.2), (n1, 0, k * n3), a.1),
    ⟨_, (mem_boundary_pts_iff _).2 ⟨j, rfl⟩, k * x, by positivity, n1, hy, ?_⟩, rfl, ?_⟩
  · simp [hj1, hj2]
  have hc : P'.coords (1 / 2, 1 / 2, h') = P.coords (1 / 2, 1 / 2, p3) := by
    rw [P.coords_middle h0, P'.coords_middle h0', hh]
  refine Prod.ext (congrArg (G.bandMap e) hc) (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    simp only [BandProfile.fderiv_bandBox, BandProfile.fderiv_coords, hc, mul_zero, neg_zero] <;>
    refine congrArg (fderiv ℝ (G.bandMap e) (P.coords (1 / 2, 1 / 2, p3))) ?_
  · simp only [← hka, mul_assoc]
  · simp only [← hka, mul_assoc]

/-- **One lane along every edge**: the data run straight through the boxes over the middle parts
of the edges, over one signed colour. -/
structure IsSingleLanes (c : E → C × Bool) (S : Shape C) : Prop where
  isLoose : S.IsLoose
  straight : ∀ e (P : BandProfile) (η : ℝ), P.across (1 / 2) = 0 →
    MapsTo P.along (Icc (-η) (1 + η)) (Icc (3 / 64) (61 / 64)) →
    IsStraightThrough (P.bandBox G e) (boundary (FreeMonoidalCategory.of (c e))) η (shapeFigure S)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The parts of a figure joined with images of figures. -/
theorem mem_sup_iSup_map {ι : Type*} {R : Figure C} {g : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {A : ι → Figure C} {B : Figure C} (hB : B = R ⊔ ⨆ i, (A i).map (g i)) :
    (∀ z ∈ B.1, z ∈ R.1 ∨ ∃ i, ∃ w ∈ (A i).1, z = (g i w.1, fderiv ℝ (g i) w.1 w.2.1,
        fderiv ℝ (g i) w.1 w.2.2.1, w.2.2.2)) ∧
      ∀ w ∈ B.2, w ∈ R.2 ∨ ∃ i, ∃ w₀ ∈ (A i).2, w = (g i ∘ w₀.1, w₀.2) := by
  subst hB
  constructor
  · intro z hz
    simp only [Prod.fst_sup, Prod.fst_iSup, Figure.map, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion, mem_image] at hz
    exact hz.imp id fun ⟨i, w, hw, he⟩ => ⟨i, w, hw, he.symm⟩
  · intro w hw
    simp only [Prod.snd_sup, Prod.snd_iSup, Figure.map, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion, mem_image] at hw
    exact hw.imp id fun ⟨i, w₀, hw₀, he⟩ => ⟨i, w₀, hw₀, he.symm⟩

/-- The coupons of a lane in a box that reaches beyond the middle part of an edge lie outside
that part. -/
theorem along_of_mem_figure_laneExpr_snd {X Y : FreeMonoidalCategory (C × Bool)} {a : C × Bool}
    {p : obj X ⟶ signedObj a} {q : signedObj a ⟶ obj Y} {P : BandProfile}
    (hlo : P.along (1 / 3) < 3 / 64) (hhi : 61 / 64 < P.along (5 / 6))
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ (laneExpr a p q).figure.2)
    (s : unitSquare) : P.along (w.1 s).2.2 < 3 / 64 ∨ 61 / 64 < P.along (w.1 s).2.2 := by
  have hmono := (strictMono_of_deriv_pos P.deriv_along_pos)
  rcases height_of_mem_figure_laneExpr_snd hw s with h | h
  · exact Or.inl ((hmono.monotone h.2).trans_lt hlo)
  · exact Or.inr (hhi.trans_le (hmono.monotone h.1))

/-- Coupons joined in boxes and data near the vertices lie in the low pieces and on the middle
lines. -/
theorem shapePoints_subset_of_laneFigure_eq {c : E → C × Bool} {S P₀ : Shape C} {ι : Type}
    {f : ι → E} {X : ι → FreeMonoidalCategory (C × Bool)}
    (p : ∀ i, obj (X i) ⟶ signedObj (c (f i))) (q : ∀ i, signedObj (c (f i)) ⟶ obj (X i))
    {P : BandProfile} (h0 : P.across (1 / 2) = 0)
    (hlo : P.along (1 / 3) < 3 / 64) (hhi : 61 / 64 < P.along (5 / 6))
    (hfig : shapeFigure S = shapeFigure P₀ ⊔
      ⨆ i, (laneExpr (c (f i)) (p i) (q i)).figure.map (P.bandBox G (f i)))
    (hP₀ : shapePoints P₀ ⊆ lowPieces G) :
    shapePoints S ⊆ lowPieces G ∪ middleLines G := by
  have hmono := (strictMono_of_deriv_pos P.deriv_along_pos)
  obtain ⟨hdec, hdec'⟩ := mem_sup_iSup_map hfig
  rw [shapePoints_eq_figure]
  refine union_subset ?_ (iUnion₂_subset ?_)
  · rintro _ ⟨z, hz, rfl⟩
    rcases hdec z hz with hz | ⟨i, w, hw, rfl⟩
    · exact Or.inl (hP₀ (fst_mem_shapePoints hz))
    by_cases ht : P.along w.1.2.2 ∈ Icc (3 / 64 : ℝ) (61 / 64)
    · obtain ⟨b, hb, x, -, y, -, e1, e2, -⟩ := (mem_figure_laneExpr_iff _ _
        (show w.1.2.2 ∈ Icc (1 / 3 : ℝ) (5 / 6) from
          ⟨hmono.le_iff_le.1 (hlo.le.trans ht.1), hmono.le_iff_le.1 (ht.2.trans hhi.le)⟩)).1 hw
      obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff _).1 hb
      rw [(rowY_single j).1] at e2
      refine Or.inr (mem_iUnion.2 ⟨f i, _, ht, congrArg (G.bandMap (f i)) ?_⟩)
      simp only [BandProfile.coords] at e1 e2 ⊢
      rw [e1, e2, h0, bandDepth_half, neg_zero]
    · refine Or.inl (bandMap_mem_lowPieces G (P.coords_mem _) ?_)
      rcases not_and_or.1 ht with h | h
      · exact Or.inl (not_le.1 h)
      · exact Or.inr (not_le.1 h)
  · intro w hw
    rcases hdec' w hw with hw | ⟨i, w₀, hw₀, rfl⟩
    · refine fun x hx => Or.inl (hP₀ ?_)
      rw [shapePoints_eq_figure]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, hx⟩)
    · rintro _ ⟨s, rfl⟩
      exact Or.inl (bandMap_mem_lowPieces G (P.coords_mem _)
        (along_of_mem_figure_laneExpr_snd hlo hhi hw₀ s))

/-- **Coupons joined in boxes give one lane.** -/
theorem isSingleLanes_of_figure_eq {c : E → C × Bool} {S P₀ : Shape C} (hS : S.IsLoose)
    {ι : Type} {f : ι → E} (hf : Function.Bijective f) {X : ι → FreeMonoidalCategory (C × Bool)}
    (p : ∀ i, obj (X i) ⟶ signedObj (c (f i))) (q : ∀ i, signedObj (c (f i)) ⟶ obj (X i))
    {P : BandProfile} (h0 : P.across (1 / 2) = 0)
    (hlo : P.along (1 / 3) < 3 / 64) (hhi : 61 / 64 < P.along (5 / 6))
    (hfig : shapeFigure S = shapeFigure P₀ ⊔
      ⨆ i, (laneExpr (c (f i)) (p i) (q i)).figure.map (P.bandBox G (f i)))
    (hP₀ : shapePoints P₀ ⊆ lowPieces G)
    (hoff : ∀ e, ∀ x ∈ shapePoints P₀,
      x ∉ G.bandMap e '' (Icc (3 / 64) (61 / 64) ×ˢ crossSection)) :
    IsSingleLanes G c S ∧ shapePoints S ⊆ lowPieces G ∪ middleLines G := by
  have hmono := (strictMono_of_deriv_pos P.deriv_along_pos)
  have hrange : ∀ {h : ℝ}, P.along h ∈ Icc (3 / 64 : ℝ) (61 / 64) → h ∈ Ioo (1 / 3 : ℝ) (5 / 6) :=
    fun {h} hh => ⟨hmono.lt_iff_lt.1 (hlo.trans_le hh.1), hmono.lt_iff_lt.1 (hh.2.trans_lt hhi)⟩
  obtain ⟨hdec, hdec'⟩ := mem_sup_iSup_map hfig
  have hlow := shapePoints_subset_of_laneFigure_eq G p q h0 hlo hhi hfig hP₀
  refine ⟨⟨hS, fun e P' η h0' hη => ?_⟩, hlow⟩
  have hbox : ∀ x ∈ collaredCube η, P'.coords x ∈ Icc (3 / 64 : ℝ) (61 / 64) ×ˢ crossSection :=
    fun x hx => ⟨hη hx.2.2, (P'.coords_mem x).2⟩
  have hnot : ∀ x ∈ shapePoints P₀, x ∉ P'.bandBox G e '' collaredCube η := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hoff e _ hx ⟨_, hbox y hy, rfl⟩
  have hsame : ∀ {i : ι} {x y : ℝ × ℝ × ℝ}, P'.bandBox G e y = P.bandBox G (f i) x →
      e = f i ∧ P'.along y.2.2 = P.along x.2.2 := fun {i x y} h => by
    obtain ⟨he, hc⟩ := G.bandMap_inj (bandCoreDom_subset (P'.coords_mem y))
      (bandCoreDom_subset (P.coords_mem x)) h
    exact ⟨he, congrArg Prod.fst hc⟩
  refine ⟨fun w hw s => ?_, Subset.antisymm ?_ ?_⟩
  · rcases hdec' w hw with hw | ⟨i, w₀, hw₀, rfl⟩
    · refine hnot _ ?_
      rw [shapePoints_eq_figure]
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self s⟩)
    · rintro ⟨y, hy, he⟩
      have := hη hy.2.2
      rcases along_of_mem_figure_laneExpr_snd hlo hhi hw₀ s with h | h <;>
        rw [← (hsame he).2] at h
      · linarith [this.1]
      · linarith [this.2]
  · rintro z ⟨hz, y, hy, he⟩
    rcases hdec z hz with hz | ⟨i, w, hw, rfl⟩
    · exact absurd ⟨y, hy, he⟩ (hnot _ (fst_mem_shapePoints hz))
    obtain ⟨rfl, ht⟩ := hsame he
    have hcol := (mem_figure_laneExpr_iff _ _
      (Ioo_subset_Icc_self (hrange (ht ▸ hη hy.2.2)))).1 hw
    obtain ⟨z', hz', hz'1, heq⟩ := exists_column_bandBox_eq G (f i) h0 h0' hcol ht
    refine ⟨z', ⟨hz', ?_⟩, heq⟩
    rw [hz'1]
    exact ⟨by norm_num, by norm_num, hy.2.2⟩
  · rintro _ ⟨z, ⟨hz, hzc⟩, rfl⟩
    obtain ⟨i, rfl⟩ := hf.2 e
    have ht : P'.along z.1.2.2 ∈ Icc (P.along (1 / 3)) (P.along (5 / 6)) :=
      ⟨hlo.le.trans (hη hzc.2.2).1, (hη hzc.2.2).2.trans hhi.le⟩
    obtain ⟨h, hh, hht⟩ :=
      intermediate_value_Icc (by norm_num) P.contDiff_along.continuous.continuousOn ht
    obtain ⟨z', hz', hz'1, heq⟩ := exists_column_bandBox_eq G (f i) h0' h0 hz hht
    refine ⟨?_, mem_image_of_mem _ hzc⟩
    rw [hfig]
    simp only [Prod.fst_sup, Prod.fst_iSup, Figure.map, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion, mem_image]
    exact Or.inr ⟨i, z', (mem_figure_laneExpr_iff _ _ (by rw [hz'1]; exact hh)).2 hz', heq⟩

end LatticeConjectures.Skein
