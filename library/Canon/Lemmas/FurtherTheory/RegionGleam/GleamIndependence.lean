/-
The gleam does not depend on the line field.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.JoinNear
import Canon.Lemmas.FurtherTheory.RegionGleam.PullBack
import Canon.Lemmas.FurtherTheory.RegionGleam.TriangleTurns

/-!
# Independence of the gleam

Two line fields of a region, put on one cut-open surface, are compared on the sides of a fine
triangulation: closed up by bridges to common points their turnings have differences that cancel
across every side, so the exponents at the singular points have the same sum.

## Main results

* `FurtherTheory.RegionGleam.sum_exponents_eq`: two systems of pairs have the same exponents in
  all.
* `FurtherTheory.RegionGleam.gleam_eq`: two line fields of a region have the same gleam.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Complex (segTurn)
open scoped Real

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {P : Bool → (Fin k → ℝ) → ℝ → Sym2 E} {S : Finset (Fin k → ℝ)} {c : Bool → (Fin k → ℝ) → ℝ}
  {v w y y' : Fin k → ℝ} {s : ℝ} {p q : Bool → (Fin k → ℝ) → unitInterval → E}

/-- Bridges from the two pairs at `v` are given where `v` is interior and not exceptional. -/
def HasBridges (X : Set E) (C : SimplicialComplex ℝ (Fin k → ℝ)) (S : Finset (Fin k → ℝ))
    (P : Bool → (Fin k → ℝ) → ℝ → Sym2 E) (s : ℝ) (U : Set E) (ctr : (Fin k → ℝ) → E)
    (p q : Bool → (Fin k → ℝ) → unitInterval → E) (v : Fin k → ℝ) : Prop :=
  v ∉ (C.boundary 2).space → v ∉ S → ∀ j, IsBridge U X (P j v s) (ctr v) (p j v) (q j v)

namespace TriangleCharts

variable (TC : TriangleCharts ω X C f P S c)

open scoped Classical in
/-- The turning of the bridges at a vertex in the chart of a triangle, where there are bridges. -/
def bridgeAt (p q : Bool → (Fin k → ℝ) → unitInterval → E) (t : Finset (Fin k → ℝ)) (j : Bool)
    (v : Fin k → ℝ) : ℝ :=
  if v ∈ (C.boundary 2).space ∨ v ∈ S then 0 else bridgeTurn (TC.chart t) (p j v) (q j v)

open scoped Classical in
/-- The turning of the pairs along a side, which is not read at exceptional points. -/
def sideTurning (s : ℝ) (t : Finset (Fin k → ℝ)) (j : Bool) (v w : Fin k → ℝ) : ℝ :=
  if v ∈ S ∨ w ∈ S then 0 else segTurn (TC.product j t s) v w

/-- The signed difference of the two systems on the side `v w` of the triangle `v w y`. -/
def sideValueDiff (s : ℝ) (p q : Bool → (Fin k → ℝ) → unitInterval → E) (v w y : Fin k → ℝ) : ℝ :=
  Real.sign (paramDet (TC.chart {v, w, y}) f v w y) *
    (TC.sideTurning s {v, w, y} true v w + TC.bridgeAt p q {v, w, y} true w -
        TC.bridgeAt p q {v, w, y} true v -
      (TC.sideTurning s {v, w, y} false v w + TC.bridgeAt p q {v, w, y} false w -
        TC.bridgeAt p q {v, w, y} false v))

/-- What the short times must satisfy at a triangle: reversing a side reverses the turning, sides
on the boundary do not turn, and neither does the whole of a regular triangle. -/
def IsSmoothAt (s : ℝ) (v w y : Fin k → ℝ) : Prop :=
  (v ∉ S → w ∉ S → ∀ j,
    segTurn (TC.product j {v, w, y} s) w v = -segTurn (TC.product j {v, w, y} s) v w ∧
      (segment ℝ v w ⊆ (C.boundary 2).space → segTurn (TC.product j {v, w, y} s) v w = 0)) ∧
  (v ∉ S → w ∉ S → y ∉ S → ∀ j,
    segTurn (TC.product j {v, w, y} s) v w + segTurn (TC.product j {v, w, y} s) w y +
      segTurn (TC.product j {v, w, y} s) y v = 0)

/-- Short times are smooth at each triangle. -/
theorem eventually_isSmoothAt (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ z ∈ C.space, z ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), TC.IsSmoothAt s v w y := by
  classical
  by_cases hvw : v ∈ S ∨ w ∈ S
  · exact Eventually.of_forall fun s =>
      ⟨fun hv hw => hvw.elim (absurd · hv) (absurd · hw),
        fun hv hw => hvw.elim (absurd · hv) (absurd · hw)⟩
  push Not at hvw
  by_cases hy : y ∈ S
  · obtain ⟨hf, hc, hN, hC⟩ := TC.spec ht
    have hseg : segment ℝ v w ⊆ convexHull ℝ {v, w, y} :=
      segment_subset_convexHull (by simp) (by simp)
    have hedge : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
      TC.K.down_closed hf (by intro z; simp; tauto) (Finset.insert_nonempty _ _)
    have hB : ∀ z ∈ segment ℝ v w, z ∉ (C.boundary 2).space := fun z hz =>
      TC.notMem_boundary hf (by simp) hy (by simpa using hseg hz)
    have hcase : ¬∃ u ∈ ({v, w, y} : Finset (Fin k → ℝ)), u ∈ (C.boundary 2).space :=
      fun ⟨u, hu, huB⟩ => (TC.apart _ hf y (by simp) hy u hu).2 huB
    have hvs : IsCompact (segment ℝ v w) := by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    have hev : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        segTurn (TC.product j {v, w, y} s) w v = -segTurn (TC.product j {v, w, y} s) v w := by
      intro j
      filter_upwards [hc.eventually_pairProduct h hvs (hseg.trans hN) (disjoint_left.2 hB)
        (fun z hz => hP j z (hC (hseg hz)) (TC.notMem_exceptional hedge (by simp [hvw.1, hvw.2])
          (by rwa [Finset.coe_pair, convexHull_pair]))) (U := W.space)
        fun z _ => self_mem_nhdsWithin] with s ⟨_, hcont, hne, _⟩
      rw [product, if_neg hcase]
      exact Complex.segTurn_symm hcont hne
    filter_upwards [eventually_all.2 hev] with s hs
    exact ⟨fun _ _ j => ⟨hs j, fun hB' =>
      absurd (hB' (left_mem_segment ℝ v w)) (hB v (left_mem_segment ℝ v w))⟩,
      fun _ _ hy' => absurd hy hy'⟩
  · filter_upwards [TC.eventually_loop h hP ht hvw.1 hvw.2 hy] with s hs
    exact ⟨fun _ _ j => (hs j).2, fun _ _ _ j => (hs j).1⟩

/-- A triangle with an exceptional corner: the differences round it are those of its rim. -/
theorem loop_exceptional (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h2 : w ≠ y)
    (h3 : y ≠ v) (hy : y ∈ S) :
    TC.sideValueDiff s p q v w y + TC.sideValueDiff s p q w y v +
        TC.sideValueDiff s p q y v w =
      Real.sign (paramDet (TC.chart {v, w, y}) f v w y) *
        (segTurn (TC.product true {v, w, y} s) v w -
          segTurn (TC.product false {v, w, y} s) v w) := by
  classical
  obtain ⟨hf, -⟩ := TC.spec ht
  have hnS : v ∉ S ∧ w ∉ S :=
    ⟨fun hv => h3 ((TC.apart _ hf y (by simp) hy v (by simp)).1 hv).symm,
      fun hw => h2 ((TC.apart _ hf y (by simp) hy w (by simp)).1 hw)⟩
  have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r1 : paramDet (TC.chart {v, w, y}) f w y v = paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_rotate _ _ _
  have r2 : paramDet (TC.chart {v, w, y}) f y v w = paramDet (TC.chart {v, w, y}) f v w y :=
    (Complex.triangleDet_rotate _ _ _).symm
  simp only [sideValueDiff, e1, e2, r1, r2, sideTurning, bridgeAt, hy, hnS.1, hnS.2,
    or_true, true_or, or_self, if_true, if_false]
  ring

/-- A triangle without exceptional corners has no differences round it. -/
theorem loop_regular (hs : TC.IsSmoothAt s v w y) (hv : v ∉ S) (hw : w ∉ S) (hy : y ∉ S) :
    TC.sideValueDiff s p q v w y + TC.sideValueDiff s p q w y v +
        TC.sideValueDiff s p q y v w = 0 := by
  classical
  have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r1 : paramDet (TC.chart {v, w, y}) f w y v = paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_rotate _ _ _
  have r2 : paramDet (TC.chart {v, w, y}) f y v w = paramDet (TC.chart {v, w, y}) f v w y :=
    (Complex.triangleDet_rotate _ _ _).symm
  simp only [sideValueDiff, e1, e2, r1, r2, sideTurning, hv, hw, hy, or_self, if_false]
  linear_combination (Real.sign (paramDet (TC.chart {v, w, y}) f v w y)) * hs.2 hv hw hy true -
    (Real.sign (paramDet (TC.chart {v, w, y}) f v w y)) * hs.2 hv hw hy false

/-- The differences do not depend on the direction of the side. -/
theorem sideValueDiff_comm (hs : TC.IsSmoothAt s v w y) :
    TC.sideValueDiff s p q w v y = TC.sideValueDiff s p q v w y := by
  classical
  have e : ({w, v, y} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
  have r : paramDet (TC.chart {v, w, y}) f w v y = -paramDet (TC.chart {v, w, y}) f v w y :=
    Complex.triangleDet_swap _ _ _
  have key : ∀ j, TC.sideTurning s {v, w, y} j w v = -TC.sideTurning s {v, w, y} j v w := by
    intro j
    by_cases hS : v ∈ S ∨ w ∈ S
    · simp [sideTurning, hS, Or.comm.1 hS]
    · push Not at hS
      simp only [sideTurning, hS.1, hS.2, or_self, if_false]
      exact (hs.1 hS.1 hS.2 j).1
  simp only [sideValueDiff, e, r, Real.sign_neg, key]
  ring

/-- A side on the boundary has no difference. -/
theorem sideValueDiff_boundary (hs : TC.IsSmoothAt s v w y) (hv : v ∈ (C.boundary 2).space)
    (hw : w ∈ (C.boundary 2).space) (hseg : segment ℝ v w ⊆ (C.boundary 2).space)
    (hvS : v ∉ S) (hwS : w ∉ S) : TC.sideValueDiff s p q v w y = 0 := by
  simp only [sideValueDiff, sideTurning, bridgeAt, hv, hw, hvS, hwS, true_or, or_self, if_true,
    if_false, (hs.1 hvS hwS true).2 hseg, (hs.1 hvS hwS false).2 hseg]
  ring

/-- **Cancellation across an interior side.** -/
theorem exists_cancel (h : IsCutSurface X (regionAt X x₀) C f)
    (hP : ∀ j, ∀ z ∈ C.space, z ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z)
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ TC.triangles)
    (ht' : ({v, w, y'} : Finset (Fin k → ℝ)) ∈ TC.triangles) (h1 : v ≠ w) (h2 : w ≠ y)
    (h3 : y ≠ v) (h2' : w ≠ y') (h3' : y' ≠ v) (hne : y ≠ y')
    (hw : w ∉ (C.boundary 2).space) :
    ∃ U : Set E, (v ∉ (C.boundary 2).space → U ∈ 𝓝[W.space] f v) ∧ U ∈ 𝓝[W.space] f w ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (ctr : (Fin k → ℝ) → E)
        (p q : Bool → (Fin k → ℝ) → unitInterval → E),
        HasBridges X C S P s U ctr p q v → HasBridges X C S P s U ctr p q w →
          TC.sideValueDiff s p q v w y + TC.sideValueDiff s p q v w y' = 0 := by
  classical
  obtain ⟨hf, hc, hN, hC⟩ := TC.spec ht
  obtain ⟨hf', hc', hN', -⟩ := TC.spec ht'
  set t : Finset (Fin k → ℝ) := {v, w, y}
  set t' : Finset (Fin k → ℝ) := {v, w, y'}
  have h30 := (TC.mem_triangles.1 ht).2
  have h30' := (TC.mem_triangles.1 ht').2
  obtain ⟨hNt', a, ha⟩ := TC.near t hf h30 t' hf' h30' ⟨v, by simp [t], by simp [t']⟩
  obtain ⟨-, b, hb⟩ := TC.near t hf h30 t hf h30 ⟨v, by simp [t], by simp [t]⟩
  obtain ⟨-, a', ha'⟩ := TC.near t' hf' h30' t' hf' h30' ⟨v, by simp [t'], by simp [t']⟩
  simp only [t, t', Finset.coe_insert, Finset.coe_singleton] at hNt' ha hb ha'
  have hneg := paramDet_mul_neg hc hf hf' h1 h2 h3 h2' h3' hne hN hNt' hb ha
  have hopp : Real.sign (paramDet (TC.chart t) f v w y) =
      -Real.sign (paramDet (TC.chart t) f v w y') := by
    rcases mul_neg_iff.1 hneg with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      simp [Real.sign_of_pos, Real.sign_of_neg, e1, e2]
  by_cases hS : v ∈ S ∨ w ∈ S
  · -- a spoke
    refine ⟨W.space, fun _ => self_mem_nhdsWithin, self_mem_nhdsWithin,
      Eventually.of_forall fun s ctr p q _ _ => ?_⟩
    have hchart : TC.chart t' = TC.chart t := by
      rcases hS with hS | hS
      · exact (TC.centre t' hf' h30' t hf h30 v hS (by simp [t']) (by simp [t])).1
      · exact (TC.centre t' hf' h30' t hf h30 w hS (by simp [t']) (by simp [t])).1
    simp only [sideValueDiff, sideTurning, bridgeAt, hS, if_true, t, t'] at hopp hchart ⊢
    rw [hchart, hopp]
    ring
  push Not at hS
  have hind := affineIndependent_triangle hf' h1 h2' h3'
  have hsub : convexHull ℝ ({v, w, y'} : Set (Fin k → ℝ)) ⊆ TC.domain t ∩ TC.domain t' :=
    subset_inter hNt' hN'
  have hedge : ({v, w} : Finset (Fin k → ℝ)) ∈ TC.K.faces :=
    TC.K.down_closed hf (by intro z; simp [t]; tauto) (Finset.insert_nonempty _ _)
  have hseg : segment ℝ v w ⊆ convexHull ℝ {v, w, y} :=
    segment_subset_convexHull (by simp) (by simp)
  have hPseg : ∀ j, ∀ z ∈ segment ℝ v w,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z := fun j z hz =>
    hP j z (hC (hseg hz)) (TC.notMem_exceptional hedge (by simp [hS.1, hS.2])
      (by rwa [Finset.coe_pair, convexHull_pair]))
  have hbound := TC.side_inter_boundary ht' h1 h2' h3' hw
  by_cases hv : v ∈ (C.boundary 2).space
  · have hl := TC.lift t hf h30 ⟨v, by simp [t], hv⟩
    have hl' := TC.lift t' hf' h30' ⟨v, by simp [t'], hv⟩
    have hε : ∀ j, IsSideLift C f (P j) (TC.chart t) (TC.kind t) (TC.domain t)
        (min (TC.time true t) (TC.time false t)) (TC.fst j t) (TC.snd j t) := fun j =>
      (hl j).mono subset_rfl (lt_min (hl true).pos (hl false).pos)
        (by cases j; exacts [min_le_right _ _, min_le_left _ _])
    have hε' : ∀ j, IsSideLift C f (P j) (TC.chart t') (TC.kind t') (TC.domain t')
        (min (TC.time true t') (TC.time false t')) (TC.fst j t') (TC.snd j t') := fun j =>
      (hl' j).mono subset_rfl (lt_min (hl' true).pos (hl' false).pos)
        (by cases j; exacts [min_le_right _ _, min_le_left _ _])
    have hvN : v ∈ TC.domain t ∧ v ∈ TC.domain t' :=
      ⟨hN (subset_convexHull ℝ _ (by simp)), hN' (subset_convexHull ℝ _ (by simp))⟩
    obtain ⟨U, hU, hev⟩ := hc.exists_side_boundary hc' h hind hsub ha ha' hv hbound.1 h1.symm
      hPseg (hc.mem_nhds v hvN.1) (hc'.mem_nhds v hvN.2) (hseg.trans hN)
      ((segment_subset_convexHull (by simp) (by simp) :
        segment ℝ v w ⊆ convexHull ℝ {v, w, y'}).trans hN') hε hε'
    refine ⟨U, fun h' => absurd hv h', hU, ?_⟩
    filter_upwards [hev] with s hs ctr p q _ hpw
    have e := hs (ctr w) (fun j => p j w) (fun j => q j w) (fun j => hpw hw hS.2 j)
    have hp : ∀ j, TC.product j t s = liftProduct (TC.kind t) (TC.fst j t) (TC.snd j t) s ∧
        TC.product j t' s = liftProduct (TC.kind t') (TC.fst j t') (TC.snd j t') s := fun j =>
      ⟨by rw [product, if_pos ⟨v, by simp [t], hv⟩],
        by rw [product, if_pos ⟨v, by simp [t'], hv⟩]⟩
    simp only [sideValueDiff, sideTurning, bridgeAt, hS.1, hS.2, hv, hw, or_self, true_or,
      if_true, if_false, sub_zero]
    rw [(hp true).1, (hp false).1, (hp true).2, (hp false).2, e, hopp]
    ring
  · obtain ⟨U, hUv, hUw, hev⟩ := hc.exists_side_interior hc' h hind hsub ha ha'
      (hbound.2 hv) hPseg
    refine ⟨U, fun _ => hUv, hUw, ?_⟩
    filter_upwards [hev, TC.eventually_product_side h hP ht h1 h2 h3 hv hw hS.1 hS.2,
      TC.eventually_product_side h hP ht' h1 h2' h3' hv hw hS.1 hS.2]
      with s hs hpr hpr' ctr p q hpv hpw
    have e := hs (ctr v) (ctr w) (fun j => p j v) (fun j => q j v) (fun j => p j w)
      (fun j => q j w) (fun j => hpv hv hS.1 j) (fun j => hpw hw hS.2 j)
    simp only [bridgedTurn] at e
    simp only [sideValueDiff, sideTurning, bridgeAt, hS.1, hS.2, hv, hw, or_self, if_false]
    rw [hpr true, hpr false, hpr' true, hpr' false, e, hopp]
    ring

end TriangleCharts

/-- **Equal exponents.**  Two systems of pairs on a cut-open surface of a region, pushes off the
sheet away from finitely many interior points, have the same exponents there in all. -/
theorem sum_exponents_eq (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (h : IsCutSurface X (regionAt X x₀) C f)
    (hS : ↑S ⊆ C.space \ (C.boundary 2).space)
    (hP : ∀ j, ∀ z ∈ C.space, z ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z)
    (hexp : ∀ j, ∀ x ∈ S, HasExponentAt ω X C f (P j) x (c j x)) :
    ∑ x ∈ S, c true x = ∑ x ∈ S, c false x := by
  classical
  obtain ⟨TC⟩ := exists_triangleCharts hW hX h hS hP hexp
  set B := (C.boundary 2).space
  set T := TC.triangles
  set V₀ : Finset (Fin k → ℝ) := T.biUnion id
  set I : Finset ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) := V₀ ×ˢ V₀ ×ˢ V₀
  -- the sets the bridges must lie in
  have hcancel : ∀ v w y y', ({v, w, y} : Finset (Fin k → ℝ)) ∈ T →
      ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ y → y ≠ v → w ≠ y' → y' ≠ v → y ≠ y' →
      w ∉ B → ∃ U : Set E, (v ∉ B → U ∈ 𝓝[W.space] f v) ∧ U ∈ 𝓝[W.space] f w ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (ctr : (Fin k → ℝ) → E)
          (p q : Bool → (Fin k → ℝ) → unitInterval → E),
          HasBridges X C S P s U ctr p q v → HasBridges X C S P s U ctr p q w →
            TC.sideValueDiff s p q v w y + TC.sideValueDiff s p q v w y' = 0 :=
    fun v w y y' ht ht' h1 h2 h3 h2' h3' hne hw =>
      TC.exists_cancel h hP ht ht' h1 h2 h3 h2' h3' hne hw
  choose! U hUv hUw hUev using hcancel
  let good : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → Prop := fun v w y y' =>
    ({v, w, y} : Finset (Fin k → ℝ)) ∈ T ∧ ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T ∧ v ≠ w ∧
      w ≠ y ∧ y ≠ v ∧ w ≠ y' ∧ y' ≠ v ∧ y ≠ y' ∧ w ∉ B
  let Ufull : (Fin k → ℝ) → Set E := fun z => ⋂ i ∈ (↑(V₀ ×ˢ I) :
      Set ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ))),
    {e | good i.1 i.2.1 i.2.2.1 i.2.2.2 → (z = i.1 ∧ z ∉ B ∨ z = i.2.1) →
      e ∈ U i.1 i.2.1 i.2.2.1 i.2.2.2}
  have hUfull : ∀ z, Ufull z ∈ 𝓝[W.space] f z := fun z => by
    refine (biInter_mem (V₀ ×ˢ I).finite_toSet).2 fun ⟨v, w, y, y'⟩ _ => ?_
    by_cases hg : good v w y y' ∧ (z = v ∧ z ∉ B ∨ z = w)
    · obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, hz⟩ := hg
      rcases hz with ⟨rfl, hzB⟩ | rfl
      · exact mem_of_superset (hUv z w y y' g1 g2 g3 g4 g5 g6 g7 g8 g9 hzB) fun e he _ _ => he
      · exact mem_of_superset (hUw v z y y' g1 g2 g3 g4 g5 g6 g7 g8 g9) fun e he _ _ => he
    · exact univ_mem' fun e hg' hz => absurd ⟨hg', hz⟩ hg
  -- where the pairs are joined
  have hjoin : ∀ z ∈ V₀, z ∉ B → ∃ U' ∈ 𝓝[W.space] f z,
      ∀ e ∈ U' \ X, ∀ e' ∈ U' \ X, JoinedIn {a | a ∈ Ufull z ∧ a ∉ X} e e' := fun z hz hzB => by
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨hf, h30⟩ := TC.mem_triangles.1 ht
    obtain ⟨hN, -⟩ := TC.near t hf h30 t hf h30 ⟨z, hzt, hzt⟩
    exact (TC.isChart t hf h30).exists_joined_off h (hN (subset_convexHull ℝ _ hzt)) hzB (hUfull z)
  choose! U' hU' hjoined using hjoin
  have hVC : ∀ z ∈ V₀, z ∈ C.space := fun z hz => by
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.1 hz
    exact TC.space_eq ▸ mem_space_iff.2
      ⟨t, (TC.mem_triangles.1 ht).1, subset_convexHull ℝ _ hzt⟩
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ V₀, z ∉ B → z ∉ S → ∀ j, ∀ e ∈ P j z s,
      e ∈ U' z \ X := by
    refine V₀.eventually_all.2 fun z hz => ?_
    by_cases hzB : z ∈ B
    · exact Eventually.of_forall fun s h' => absurd hzB h'
    by_cases hzS : z ∈ S
    · exact Eventually.of_forall fun s _ h' => absurd hzS h'
    filter_upwards [eventually_all.2 fun j => eventually_pair_forall isCompact_singleton
      (singleton_subset_iff.2 (hVC z hz))
      (fun z' hz' => mem_singleton_iff.1 hz' ▸ hP j z (hVC z hz) hzS) (p := fun _ e => e ∈ U' z)
      fun z' hz' => tendsto_snd.eventually (mem_singleton_iff.1 hz' ▸ hU' z hz hzB)]
      with s hs _ _ j e he
    obtain ⟨h1, -, h2⟩ := hs j z rfl e he
    exact ⟨h1, fun hX => hzB (h2.1 hX)⟩
  have hsmooth : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ I,
      ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ T → TC.IsSmoothAt s i.1 i.2.1 i.2.2 := by
    refine I.eventually_all.2 fun i _ => ?_
    by_cases hi : ({i.1, i.2.1, i.2.2} : Finset (Fin k → ℝ)) ∈ T
    · exact (TC.eventually_isSmoothAt h hP hi).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' hi
  have hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i ∈ V₀ ×ˢ I, good i.1 i.2.1 i.2.2.1 i.2.2.2 →
      ∀ (ctr : (Fin k → ℝ) → E) (p q : Bool → (Fin k → ℝ) → unitInterval → E),
        HasBridges X C S P s (U i.1 i.2.1 i.2.2.1 i.2.2.2) ctr p q i.1 →
        HasBridges X C S P s (U i.1 i.2.1 i.2.2.1 i.2.2.2) ctr p q i.2.1 →
          TC.sideValueDiff s p q i.1 i.2.1 i.2.2.1 +
            TC.sideValueDiff s p q i.1 i.2.1 i.2.2.2 = 0 := by
    refine (V₀ ×ˢ I).eventually_all.2 fun i _ => ?_
    by_cases hg : good i.1 i.2.1 i.2.2.1 i.2.2.2
    · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hg
      exact (hUev _ _ _ _ g1 g2 g3 g4 g5 g6 g7 g8 g9).mono fun s hs _ => hs
    · exact Eventually.of_forall fun s h' => absurd h' hg
  obtain ⟨s, hnear, hsmooth, hside, hstar⟩ := (hnear.and (hsmooth.and (hside.and
    (S.eventually_all.2 fun x hx => TC.eventually_star h hx)))).exists
  -- the bridges
  have hbr : ∀ z, ∃ (e : E) (p q : Bool → unitInterval → E), z ∈ V₀ → z ∉ B → z ∉ S →
      ∀ j, IsBridge (Ufull z) X (P j z s) e (p j) (q j) := fun z => by
    obtain ⟨e, e', he⟩ := Sym2.exists.1 ⟨P true z s, rfl⟩
    by_cases hz : z ∈ V₀ ∧ z ∉ B ∧ z ∉ S
    · obtain ⟨hz0, hzB, hzS⟩ := hz
      have hm : e ∈ U' z \ X := hnear z hz0 hzB hzS true e (he ▸ Sym2.mem_mk_left _ _)
      have hex : ∀ j, ∃ p q, IsBridge (Ufull z) X (P j z s) e p q := fun j => by
        obtain ⟨a, b, hab⟩ := Sym2.exists.1 ⟨P j z s, rfl⟩
        have ha : a ∈ U' z \ X := hnear z hz0 hzB hzS j a (hab ▸ Sym2.mem_mk_left _ _)
        have hb : b ∈ U' z \ X := hnear z hz0 hzB hzS j b (hab ▸ Sym2.mem_mk_right _ _)
        have j1 := hjoined z hz0 hzB a ha e hm
        have j2 := hjoined z hz0 hzB b hb e hm
        refine ⟨j1.somePath, j2.somePath, j1.somePath.continuous, j2.somePath.continuous,
          fun t => ⟨j1.somePath_mem t, j2.somePath_mem t⟩, ?_, ?_, ?_⟩
        · rw [j1.somePath.source, j2.somePath.source, hab]
        · exact j1.somePath.target
        · exact j2.somePath.target
      choose p q hpq using hex
      exact ⟨e, p, q, fun _ _ _ => hpq⟩
    · exact ⟨e, fun _ _ => e, fun _ _ => e, fun a b c' => absurd ⟨a, b, c'⟩ hz⟩
  choose ctr p q hpq using hbr
  let p' : Bool → (Fin k → ℝ) → unitInterval → E := fun j z => p z j
  let q' : Bool → (Fin k → ℝ) → unitInterval → E := fun j z => q z j
  set D := TC.sideValueDiff s p' q'
  have hV : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → v ∈ V₀ ∧ w ∈ V₀ ∧ y ∈ V₀ :=
    fun {v w y} ht => ⟨Finset.mem_biUnion.2 ⟨_, ht, by simp⟩,
      Finset.mem_biUnion.2 ⟨_, ht, by simp⟩, Finset.mem_biUnion.2 ⟨_, ht, by simp⟩⟩
  have hsm : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → TC.IsSmoothAt s v w y :=
    fun {v w y} ht => hsmooth (v, w, y) (by simp [I, hV ht]) ht
  have hperm : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T →
      ({w, v, y} : Finset (Fin k → ℝ)) ∈ T := fun {v w y} ht => by
    rwa [show ({w, v, y} : Finset (Fin k → ℝ)) = {v, w, y} by ext z; simp; tauto]
  -- all sides cancel
  have hzero : ∀ v w y, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ y → y ≠ v →
      (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}} ∧ D v w y = 0 ∨
        ∃ y', y' ≠ y ∧ y' ≠ v ∧ y' ≠ w ∧
          (T.filter fun t => v ∈ t ∧ w ∈ t) = {{v, w, y}, {v, w, y'}} ∧
          D v w y + D v w y' = 0 := by
    intro v w y ht h1 h2 h3
    rcases TC.side_cases ht h1 with ⟨hv, hw, hseg, he⟩ | ⟨hint, y', n1, n2, n3, ht', he⟩
    · exact Or.inl ⟨he, TC.sideValueDiff_boundary (hsm ht) hv hw hseg (fun hvS => (hS hvS).2 hv)
        fun hwS => (hS hwS).2 hw⟩
    refine Or.inr ⟨y', n1, n2, n3, he, ?_⟩
    have key : ∀ a b, ({a, b, y} : Finset (Fin k → ℝ)) ∈ T →
        ({a, b, y'} : Finset (Fin k → ℝ)) ∈ T → a ≠ b → b ≠ y → y ≠ a → b ≠ y' → y' ≠ a →
        b ∉ B → D a b y + D a b y' = 0 := by
      intro a b hta htb g3 g4 g5 g6 g7 g9
      have hg : good a b y y' := ⟨hta, htb, g3, g4, g5, g6, g7, n1.symm, g9⟩
      obtain ⟨ha, hb, hy⟩ := hV hta
      have hi : (a, b, y, y') ∈ V₀ ×ˢ I := by simp [I, ha, hb, hy, (hV htb).2.2]
      refine hside _ hi hg ctr p' q' (fun hB' hS' j => (hpq a ha hB' hS' j).mono fun e he => ?_)
        fun hB' hS' j => (hpq b hb hB' hS' j).mono fun e he => ?_
      · exact mem_iInter₂.1 he _ (Finset.mem_coe.2 hi) hg (Or.inl ⟨rfl, hB'⟩)
      · exact mem_iInter₂.1 he _ (Finset.mem_coe.2 hi) hg (Or.inr rfl)
    by_cases hw : w ∈ B
    · have hv : v ∉ B := hint.resolve_right (not_not.2 hw)
      have := key w v (hperm ht) (hperm ht') h1.symm h3.symm h2.symm n2.symm n3 hv
      simp only [D] at this ⊢
      rwa [TC.sideValueDiff_comm (hsm ht), TC.sideValueDiff_comm (hsm ht')] at this
    · exact key v w ht ht' h1 h2 h3 n3.symm n2 hw
  -- the sum over the triangles
  let h' : (Fin k → ℝ) → Finset (Fin k → ℝ) → Bool → (Fin k → ℝ) → (Fin k → ℝ) → ℝ :=
    fun x t j v w => Real.sign (paramDet (TC.chart t) f v w x) * segTurn (TC.product j t s) v w
  let Ψ : Finset (Fin k → ℝ) → ℝ := fun t => ∑ x ∈ S, if x ∈ t then
    rimSum x (h' x t true) t - rimSum x (h' x t false) t else 0
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun v w y =>
    (1 / 2 : ℝ) * (D v w y + D w v y)
  have hΦ : ∀ {v w y}, ({v, w, y} : Finset (Fin k → ℝ)) ∈ T → Φ v w y = D v w y :=
    fun {v w y} ht => by
      simp only [Φ, D, TC.sideValueDiff_comm (hsm ht)]; ring
  have hsum := sum_triangles_eq_zero (T := T) (fun t ht => (TC.mem_triangles.1 ht).2)
    (Φ := Φ) (Ψ := Ψ) (fun v w y => by simp only [Φ]; ring) ?_ ?_
  · have hswap : ∑ t ∈ T, Ψ t = ∑ x ∈ S, (4 * π * c true x - 4 * π * c false x) := by
      simp only [Ψ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.sum_filter, Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·) (hstar x hx true) (hstar x hx false)
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub] at hswap
    rcases mul_eq_zero.1 hswap.symm with e | e
    · exact absurd e (by positivity)
    · linarith
  · intro v w y ht h1 h2 h3
    have e1 : ({w, y, v} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
    have e2 : ({y, v, w} : Finset (Fin k → ℝ)) = {v, w, y} := by ext z; simp; tauto
    have ht1 : ({w, y, v} : Finset (Fin k → ℝ)) ∈ T := e1 ▸ ht
    have ht2 : ({y, v, w} : Finset (Fin k → ℝ)) ∈ T := e2 ▸ ht
    rw [hΦ ht, hΦ ht1, hΦ ht2]
    have hf := (TC.mem_triangles.1 ht).1
    have hexc : ∀ a b x, ({a, b, x} : Finset (Fin k → ℝ)) ∈ T → a ≠ b → b ≠ x → x ≠ a → x ∈ S →
        Ψ {a, b, x} = D a b x + D b x a + D x a b := by
      intro a b x hta g1 g2 g3 hx
      have hta' := hperm hta
      have i1 := TC.loop_exceptional (s := s) (p := p') (q := q') hta g2 g3 hx
      have i2 := TC.loop_exceptional (s := s) (p := p') (q := q') hta' g3.symm g2.symm hx
      have c1 := TC.sideValueDiff_comm (p := p') (q := q') (hsm hta)
      have hbx : ({b, x, a} : Finset (Fin k → ℝ)) ∈ T := by
        rwa [show ({b, x, a} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto]
      have hxa : ({x, a, b} : Finset (Fin k → ℝ)) ∈ T := by
        rwa [show ({x, a, b} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto]
      have c2 := TC.sideValueDiff_comm (p := p') (q := q') (hsm hbx)
      have c3 := TC.sideValueDiff_comm (p := p') (q := q') (hsm hxa)
      simp only [Ψ]
      rw [Finset.sum_eq_single x (fun z hz hzx => if_neg fun hzt => hzx
        ((TC.apart _ (TC.mem_triangles.1 hta).1 x (by simp) hx z hzt).1 hz))
        (fun hn => absurd hx hn), if_pos (by simp : x ∈ ({a, b, x} : Finset (Fin k → ℝ))),
        rimSum_triangle g1 g2 g3, rimSum_triangle g1 g2 g3]
      rw [show ({b, a, x} : Finset (Fin k → ℝ)) = {a, b, x} by ext z; simp; tauto] at i2
      simp only [h', D]
      linear_combination -(1 / 2 : ℝ) * i1 - (1 / 2 : ℝ) * i2 + (1 / 2 : ℝ) * c1 +
        (1 / 2 : ℝ) * c2 + (1 / 2 : ℝ) * c3
    by_cases hy : y ∈ S
    · exact hexc v w y ht h1 h2 h3 hy
    by_cases hv : v ∈ S
    · have := hexc w y v ht1 h2 h3 h1 hv
      rw [e1] at this
      linarith
    by_cases hw : w ∈ S
    · have := hexc y v w ht2 h3 h1 h2 hw
      rw [e2] at this
      linarith
    rw [TC.loop_regular (hsm ht) hv hw hy]
    refine Finset.sum_eq_zero fun x hx => if_neg fun hxt => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxt
    rcases hxt with rfl | rfl | rfl <;> contradiction
  · intro v w y ht h1 h2 h3
    rw [hΦ ht]
    rcases hzero v w y ht h1 h2 h3 with h' | ⟨y', n1, n2, n3, he, h0⟩
    · exact Or.inl h'
    · have ht' : ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T :=
        (Finset.mem_filter.1 (he.symm ▸ by simp :
          ({v, w, y'} : Finset (Fin k → ℝ)) ∈ T.filter fun t => v ∈ t ∧ w ∈ t)).1
      exact Or.inr ⟨y', n1, n2, n3, he, by rw [hΦ ht']; exact h0⟩

open scoped Classical in
/-- The index at a singular point, and zero elsewhere, is the exponent of the pairs there. -/
theorem hasExponentAt_ite (h : IsCutSurface X (regionAt X x₀) C f)
    {P : (Fin k → ℝ) → ℝ → Sym2 E} {i : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hP : ∀ z ∈ C.space, z ∉ S →
      IsPushOffAt W.space X C.space (C.boundary 2).space f P z)
    (hi : ∀ z ∈ S, HasIndexAt ω X C.space (C.boundary 2).space f P S z (i z))
    (hxB : x ∉ (C.boundary 2).space) :
    HasExponentAt ω X C f P x (if x ∈ S then i x else 0) := by
  by_cases hx : x ∈ S
  · obtain ⟨g₀, N₀, r, hg₀, hpos, hr, hfree, hdisc, hev⟩ := hi x hx
    rw [if_pos hx]
    exact hasExponentAt_of_hev h hxB hg₀ hpos hr hfree hdisc hev hP
  · rw [if_neg hx]
    refine hasExponentAt_zero h hxB ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)]
      with z hz hz' using hP z hz hz'

/-- Two line fields given on one cut-open surface have the same indices in all. -/
theorem sum_index_eq (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (h : IsCutSurface X (regionAt X x₀) C f)
    {P₁ P₂ : (Fin k → ℝ) → ℝ → Sym2 E} {S₁ S₂ : Finset (Fin k → ℝ)} {i₁ i₂ : (Fin k → ℝ) → ℝ}
    (hS₁ : ↑S₁ ⊆ C.space \ (C.boundary 2).space) (hS₂ : ↑S₂ ⊆ C.space \ (C.boundary 2).space)
    (hP₁ : ∀ z ∈ C.space, z ∉ S₁ →
      IsPushOffAt W.space X C.space (C.boundary 2).space f P₁ z)
    (hP₂ : ∀ z ∈ C.space, z ∉ S₂ →
      IsPushOffAt W.space X C.space (C.boundary 2).space f P₂ z)
    (hi₁ : ∀ z ∈ S₁, HasIndexAt ω X C.space (C.boundary 2).space f P₁ S₁ z (i₁ z))
    (hi₂ : ∀ z ∈ S₂, HasIndexAt ω X C.space (C.boundary 2).space f P₂ S₂ z (i₂ z)) :
    ∑ z ∈ S₁, i₁ z = ∑ z ∈ S₂, i₂ z := by
  classical
  have key := sum_exponents_eq (ω := ω) (S := S₁ ∪ S₂) (P := fun j => if j then P₁ else P₂)
    (c := fun j x => if j then (if x ∈ S₁ then i₁ x else 0) else if x ∈ S₂ then i₂ x else 0)
    hW hX h (by simpa using And.intro hS₁ hS₂) (fun j z hz hzS => by
      rw [Finset.mem_union, not_or] at hzS
      cases j
      · exact hP₂ z hz hzS.2
      · exact hP₁ z hz hzS.1) (fun j x hx => by
      have hxB : x ∉ (C.boundary 2).space :=
        (Finset.mem_union.1 hx).elim (fun h' => (hS₁ h').2) fun h' => (hS₂ h').2
      cases j
      · exact hasExponentAt_ite h hP₂ hi₂ hxB
      · exact hasExponentAt_ite h hP₁ hi₁ hxB)
  simp only [if_true, Bool.false_eq_true, if_false, Finset.sum_ite_mem] at key
  rwa [Finset.inter_eq_right.2 Finset.subset_union_left,
    Finset.inter_eq_right.2 Finset.subset_union_right] at key

/-- **The gleam does not depend on the line field.** -/
theorem gleam_eq (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hX : IsFlatSimpleSubpolyhedron X W.space) (L L' : RegionLineField ω X (regionAt X x₀)) :
    L.gleam = L'.gleam := by
  obtain ⟨φ, ψ, ho⟩ := exists_over regionAt_subset L L'
  rw [← gleam_pullBack ho]
  exact sum_index_eq hW hX (isCutSurface L) L.singular_interior (pullBack ho).singular_interior
    L.isPushOffAt (pullBack ho).isPushOffAt L.hasIndexAt (pullBack ho).hasIndexAt

end FurtherTheory.RegionGleam

end
