/-
Marks erased from ribbon diagrams, coupons inserted at cuts, and official stabilizations.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ErasureDiamond
import Canon.Published2.RibbonStabilization

/-!
# Coupons inserted at cuts

In the proofs a mark, a coupon coloured by an identity with one ribbon through it, is erased from a
ribbon diagram (`RibbonGraphB.Diagram.IsErasure`).  The official stabilizations are the inverses of
these erasures.

The proofs insert a coupon in a ribbon diagram at a cut, a square that an arc of a ribbon crosses
(`RibbonGraphB.Diagram.Cut.diagram`).  In official stabilizations the ribbon is straight on the
square of the new coupon.

## Main results

* `Published2.Links.RibbonStabilization.isStabilization_iff`: a diagram is a stabilization of
  another one exactly when the other one is its erasure at a mark.
* `Published2.Links.RibbonStabilization.isStabilization_diagram_iff`: the diagram of a cut is a
  stabilization exactly when the arc of the cut is a chord of its square.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set

namespace Published2.Links.RibbonStabilization

open Published2.RibbonStabilization (IsStabilization)

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D D' : Diagram A B}

/-- A chord of the unit square is a straight line. -/
private theorem image_chord_Icc (x₀ x₁ : ℝ) :
    chord x₀ x₁ '' Icc 0 1 = segment ℝ (x₀, 0) (x₁, 1) := by
  rw [segment_eq_image_lineMap]
  congr 1
  ext v <;> simp [chord, AffineMap.lineMap_apply, add_comm]

/-- The inner points of a chord of the unit square. -/
private theorem image_chord_Ioo (x₀ x₁ : ℝ) :
    chord x₀ x₁ '' Ioo 0 1 = openSegment ℝ (x₀, 0) (x₁, 1) := by
  rw [openSegment_eq_image_lineMap]
  congr 1
  ext v <;> simp [chord, AffineMap.lineMap_apply, add_comm]

/-- The chord between the points at which the arc of a cut meets the bases of its square begins and
ends where the arc does. -/
private theorem square_chord_level (x : D.Cut) :
    x.square (chord x.xbot x.xtop (level !x.up)) = D.strand x.r x.lo ∧
      x.square (chord x.xbot x.xtop (level x.up)) = D.strand x.r x.hi := by
  rw [← x.square_entry, ← x.square_exit, chord_level, chord_level]
  cases h : x.up <;> simp [Cut.xbot, Cut.xtop, h]

/-- A diagram from which a coupon coloured by an identity can be erased is a stabilization. -/
private theorem isStabilization_of_isErasure {c : Fin D'.graph.coupons} {x₀ x₁ : ℝ}
    (h : D'.IsErasure c x₀ x₁ D) : IsStabilization D D' := by
  obtain ⟨X, up, hch, harr⟩ := h.hasChord
  have hmeets := hch.meets
  rw [image_chord_Icc] at hmeets
  refine ⟨c, if up then X else Xᘁ, x₀, x₁, Subset.antisymm ?_ ?_, fun z hz q hq e => ?_, ?_, ?_⟩
  · rintro q ⟨hq, z, hz, e⟩
    exact hmeets z hz q hq e
  · rw [← image_chord_Icc]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hch.chord_mem_unitSquare hv, hch.chord_mem v hv⟩
  · obtain ⟨v, hv, rfl⟩ := hch.meets z hz q hq e
    exact hch.front z hz v hv e
  · rw [← image_chord_Ioo, image_image]
    exact h.ribbons
  · rw [← harr, show D.couponFigure = D'.couponFigure \ _ from h.coupons, insert_sdiff_singleton]
    exact (insert_eq_of_mem (mem_range_self c)).symm

/-- The coupon of a stabilization is a mark, if no annulus starts on its square. -/
private theorem isMark_of_seam {c : Fin D'.graph.coupons} {X : C} {x₀ x₁ : ℝ}
    (hseg : {q ∈ unitSquare | ∃ z ∈ D.figure.1, z.1 = D'.plaque c q} = chord x₀ x₁ '' Icc 0 1)
    (hD : D'.figure.1 =
      {z ∈ D.figure.1 | z.1 ∉ (fun q => D'.plaque c (chord x₀ x₁ q)) '' Ioo 0 1})
    (hX : Arrow.mk (D'.colouring.coupon c) = Arrow.mk (𝟙 X))
    (hpl : ∀ q ∈ unitSquare, ∀ d, ∀ q' ∈ unitSquare, D'.plaque c q ≠ D.plaque d q')
    (hseam : ∀ r, D.graph.annular r = true → D.strand r 0 ∉ D'.plaque c '' unitSquare) :
    D'.IsMark c x₀ x₁ := by
  have hinj : InjOn (D'.plaque c) unitSquare := fun q hq q' hq' e =>
    (D'.plaque_injective c c q q' hq hq' e).2
  have hsq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : chord x₀ x₁ u ∈ unitSquare :=
    (hseg.superset (mem_image_of_mem _ hu)).1
  -- the ribbons at the ends of the chord are not changed
  have hend (top : Bool) {z} (hz : z ∈ D.figure.1)
      (e : z.1 = D'.plaque c (chord x₀ x₁ (level top))) : z ∈ D'.figure.1 := by
    rw [hD]
    refine ⟨hz, ?_⟩
    rintro ⟨u, hu, e'⟩
    have h2 : u = level top := congrArg Prod.snd
      (hinj (hsq (Ioo_subset_Icc_self hu)) (hsq (level_mem_Icc top)) (e'.trans e))
    cases top <;> simp [h2, level] at hu
  have hfoot (top : Bool) : ∃ z ∈ D'.figure.1, z.1 = D'.plaque c (chord x₀ x₁ (level top)) := by
    obtain ⟨z, hz, e⟩ := (hseg.superset (mem_image_of_mem _ (level_mem_Icc top))).2
    exact ⟨z, hend top hz e, e⟩
  -- a ribbon is attached to the coupon at each end of the chord
  have hleg (top : Bool) {z} (hz : z ∈ D'.figure.1)
      (e : z.1 = D'.plaque c (chord x₀ x₁ (level top))) : (if top then x₁ else x₀) ∈ Ioo (0 : ℝ) 1 ∧
        (∃ a b : ℝ, b ≠ 0 ∧ z.2.1 = a • fderiv ℝ (D'.plaque c) (chord x₀ x₁ (level top)) (1, 0) +
          b • fderiv ℝ (D'.plaque c) (chord x₀ x₁ (level top)) (0, 1)) ∧
        0 < det3 (fderiv ℝ (D'.plaque c) (chord x₀ x₁ (level top)) (1, 0))
          (fderiv ℝ (D'.plaque c) (chord x₀ x₁ (level top)) (0, 1)) z.2.2.1 := by
    rw [chord_level] at e ⊢
    obtain ⟨r, s, hs, α, -, β, -, γ, rfl⟩ := id hz
    have hq := hsq (level_mem_Icc top)
    rw [chord_level] at hq
    obtain ⟨e', top', hb, rfl, htop⟩ := D'.strand_plaque r c s _ hs hq e
    obtain rfl : top' = top := (level_inj htop).symm
    obtain ⟨x, hx, hl⟩ := D'.exists_isLegAt hb
    obtain rfl : x = if top' then x₁ else x₀ :=
      congrArg Prod.fst (hinj (mem_unitSquare_level hx top') hq (hl.1.symm.trans e))
    obtain ⟨-, ⟨a, b, hb', hv⟩, hf⟩ := D'.figure_of_isLegAt hb hl hz e
    refine ⟨hx, ⟨a, _, mul_ne_zero hb'.ne' ?_, hv⟩, hf⟩
    cases D'.graph.upward (r, e') !top' <;> simp [outward]
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨z, hz, e⟩ := hfoot false
    exact (hleg false hz e).1
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨z, hz, e⟩ := hfoot true
    exact (hleg true hz e).1
  have hc0 : chord x₀ x₁ 0 = (x₀, 0) := by simp [chord]
  have hc1 : chord x₀ x₁ 1 = (x₁, 1) := by simp [chord]
  -- the square is the square of a cut
  obtain ⟨x, hx1, hx2, hx3⟩ := D.exists_cut_of_arc (D'.plaque_contDiff c) (D'.plaque_upward c)
    (D'.plaque_immersion c) hinj (D'.plaque_mem_openCube c) hpl hx₀ hx₁
    (continuous_chord x₀ x₁).continuousOn (chord_injective x₀ x₁).injOn (fun u hu => hsq hu)
    hc0 hc1 (hasDerivAt_chord x₀ x₁ 0).hasDerivWithinAt (v₀ := (x₁ - x₀, 1)) one_pos
    (hasDerivAt_chord x₀ x₁ 1).hasDerivWithinAt (v₁ := (x₁ - x₀, 1)) one_pos
    (fun q hq => by
      rw [← hseg]
      constructor
      · rintro ⟨r, s, hs, e⟩
        exact ⟨hq, _, D.mem_figure_fst r hs 0, e⟩
      · rintro ⟨-, z, ⟨r, s, hs, α, -, β, -, γ, rfl⟩, e⟩
        exact ⟨r, s, hs, e⟩) hseam
    (fun q hq r s hs e => by
      obtain ⟨top, rfl⟩ : ∃ top, q = chord x₀ x₁ (level top) := by
        rcases hq with rfl | rfl
        exacts [⟨false, hc0.symm⟩, ⟨true, hc1.symm⟩]
      obtain ⟨-, ⟨a, b, hb, hv⟩, hf⟩ := hleg top (hend top (D.mem_figure_fst r hs 0) e) e
      have ho := outward_mul_self (D.graph.dir r)
      refine ⟨⟨outward (D.graph.dir r) * a, outward (D.graph.dir r) * b,
        mul_ne_zero (left_ne_zero_of_mul_eq_one ho) hb, ?_⟩, by simpa using hf⟩
      rw [mul_smul, mul_smul, ← smul_add, ← hv, smul_smul, one_mul, ho, one_smul])
  have hbot : x.xbot = x₀ := by
    unfold Cut.xbot
    rcases hx3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> simp [h3, h4, h5]
  have htop : x.xtop = x₁ := by
    unfold Cut.xtop
    rcases hx3 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩ <;> simp [h3, h4, h5]
  -- the diagram of the cut has the same ribbons and a mark with the same square
  have hfig : x.diagram.figure.1 = D'.figure.1 := by rw [x.figure_diagram_fst, hx2, hD]
  have hm := x.isMark_diagram
  rw [hbot, htop] at hm
  obtain ⟨Y, up, -, h₀, h₁, h⟩ := hm.exists_figure
  rw [hfig, x.plaque_coupon, hx1] at h₀ h₁ h
  refine isMark_of_figure hx₀ hx₁ (fun z hz q hq e => ?_) h₀ h₁
    (fun z hz top e => ⟨(h z hz top e).1, (h z hz top e).2.1⟩) ⟨X, hX⟩
  rw [← hfig] at hz
  obtain ⟨r, s, hs, α, -, β, -, γ, rfl⟩ := hz
  exact hm.eq_of_strand_eq_plaque hs hq (by rwa [x.plaque_coupon, hx1])

/-- **Stabilizations are the inverses of erasures.**  A coloured ribbon graph in the cube is an
official stabilization of another one exactly when the other one is obtained from it by the erasure
of a mark, in the sense of the proofs. -/
theorem isStabilization_iff :
    IsStabilization D D' ↔ ∃ c x₀ x₁, D'.IsErasure c x₀ x₁ D := by
  refine ⟨?_, fun ⟨c, x₀, x₁, h⟩ => isStabilization_of_isErasure h⟩
  rintro ⟨c, X, x₀, x₁, hseg, hfront, hD, hC⟩
  rw [← image_chord_Icc] at hseg
  rw [← image_chord_Ioo, image_image] at hD
  have hinj : InjOn (D'.plaque c) unitSquare := fun q hq q' hq' e =>
    (D'.plaque_injective c c q q' hq hq' e).2
  have hsq {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : chord x₀ x₁ u ∈ unitSquare :=
    (hseg.superset (mem_image_of_mem _ hu)).1
  -- the coupon and its square are new
  have hpl : ∀ q ∈ unitSquare, ∀ d, ∀ q' ∈ unitSquare, D'.plaque c q ≠ D.plaque d q' := by
    intro q hq d q' hq' e
    obtain ⟨d', hd'⟩ : (unitSquare.domRestrict (D.plaque d), Arrow.mk (D.colouring.coupon d)) ∈
      D'.couponFigure := hC ▸ mem_insert_of_mem _ (mem_range_self d)
    have h1 {p} (hp : p ∈ unitSquare) : D'.plaque d' p = D.plaque d p :=
      congrFun (congrArg Prod.fst hd') ⟨p, hp⟩
    obtain rfl := (D'.plaque_injective _ _ _ _ hq hq' (e.trans (h1 hq').symm)).1
    have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨-, z, ⟨r, s, hs, α, -, β, -, γ, rfl⟩, e'⟩ := hseg.superset (mem_image_of_mem _ hu)
    obtain ⟨-, top, -, -, h2⟩ := D.strand_plaque r d s _ hs (hsq hu) (e'.trans (h1 (hsq hu)))
    cases top <;> norm_num [chord, level] at h2
  have hX : Arrow.mk (D'.colouring.coupon c) = Arrow.mk (𝟙 X) := by
    obtain ⟨d, hd⟩ : (unitSquare.domRestrict (D'.plaque c), Arrow.mk (𝟙 X)) ∈ D'.couponFigure :=
      hC ▸ mem_insert _ _
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    obtain rfl := (D'.plaque_injective _ _ _ _ h0 h0
      (congrFun (congrArg Prod.fst hd) ⟨(0, 0), h0⟩)).1
    exact congrArg Prod.snd hd
  refine ⟨c, x₀, x₁, ?_, ?_, hD, fun q hq =>
    (hseg.superset (mem_image_of_mem _ (Ioo_subset_Icc_self hq))).2,
    fun z hz q hq e => hfront z hz _ (hsq hq) e⟩
  · -- move the starting points of the annuli off the square
    have hann (r) (hr : D.graph.annular r = true) :
        ∃ s, D.strand r s ∉ D'.plaque c '' unitSquare := by
      by_contra! hcon
      refine not_range_subset_image_Icc (c := fun u => D'.plaque c (chord x₀ x₁ u))
        ((D'.plaque_contDiff c).continuous.comp (continuous_chord x₀ x₁)).continuousOn
        (fun u hu u' hu' e => chord_injective x₀ x₁ (hinj (hsq hu) (hsq hu') e))
        (D.strand_contDiff r).continuous (D.annular_periodic r hr).1
        (fun s s' e => D.exists_int_of_strand_eq hr e) ?_
      rintro _ ⟨s, rfl⟩
      obtain ⟨q, hq, e⟩ := hcon s
      obtain ⟨n, hn⟩ := exists_fract_eq s
      obtain ⟨u, hu, rfl⟩ := hseg.subset ⟨hq, _, D.mem_figure_fst r ⟨hn.1, hn.2.le⟩ 0,
        (D.strand_add_intCast hr s n).trans e.symm⟩
      exact ⟨u, hu, e⟩
    choose! t ht using hann
    let t' (r) : ℝ := if D.graph.annular r then t r else 0
    have ht' : ∀ r, D.graph.annular r = false → t' r = 0 := fun r hr => by simp [t', hr]
    have hfig := D.figure_rotate t' ht'
    refine isMark_of_seam (D := D.rotate t' ht') (X := X) (by rwa [hfig]) (by rwa [hfig]) hX hpl
      fun r hr => ?_
    change D.strand r (0 + t' r) ∉ _
    rw [zero_add, show t' r = t r from if_pos hr]
    exact ht r hr
  · rw [hX]
    change D.couponFigure = D'.couponFigure \ _
    rw [hC, insert_sdiff_of_mem _ (mem_singleton _), sdiff_singleton_eq_self]
    rintro ⟨d, hd⟩
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    exact hpl _ h0 d _ h0 (congrFun (congrArg Prod.fst hd) ⟨(0, 0), h0⟩).symm

/-- **The diagrams of cuts are stabilizations.**  The diagram with a coupon inserted at a cut is an
official stabilization exactly when the arc of the cut is a chord of its square, along which the
ribbon is tangent to the square, with its framing in front. -/
theorem isStabilization_diagram_iff (x : D.Cut) : IsStabilization D x.diagram ↔ x.IsChord := by
  refine ⟨?_, fun h => isStabilization_of_isErasure (x.isErasure_diagram h)⟩
  rintro ⟨c, X, x₀, x₁, hseg, hfront, -, hC⟩
  -- the coupon is the new one
  obtain rfl : c = x.coupon := by
    have h1 : x.diagram.couponFigure = _ := x.figure_diagram_snd
    have h2 : (unitSquare.domRestrict x.square, Arrow.mk (𝟙 x.obj)) ∈ x.diagram.couponFigure :=
      h1 ▸ mem_insert _ _
    rw [hC] at h2
    have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
    rcases h2 with h2 | ⟨d, h2⟩
    · have h3 := congrFun (congrArg Prod.fst h2) ⟨(0, 0), h0⟩
      refine (x.diagram.plaque_injective _ _ (0, 0) (0, 0) h0 h0 ?_).1.symm
      rw [x.plaque_coupon]
      exact h3
    · exact absurd (congrFun (congrArg Prod.fst h2) ⟨(0, 0), h0⟩).symm
        (x.square_ne_plaque _ h0 d _ h0)
  rw [x.plaque_coupon] at hseg hfront
  rw [← image_chord_Icc] at hseg
  have hIcc {s} (hs : s ∈ Icc x.lo x.hi) : s ∈ Icc (0 : ℝ) 1 :=
    ⟨x.lo_pos.le.trans hs.1, hs.2.trans x.hi_lt_one.le⟩
  -- the points of the arc lie on the straight line
  have hmem {s} (hs : s ∈ Icc x.lo x.hi) {q} (hq : q ∈ unitSquare)
      (e : x.square q = D.strand x.r s) : ∃ u ∈ Icc (0 : ℝ) 1, chord x₀ x₁ u = q :=
    hseg.subset ⟨hq, _, D.mem_figure_fst x.r (hIcc hs) 0, e.symm⟩
  have hunit {u} (hu : u ∈ Icc (0 : ℝ) 1) : chord x.xbot x.xtop u ∈ unitSquare :=
    Cut.chord_mem_unitSquare x.xbot_mem x.xtop_mem hu
  have hlo := left_mem_Icc.2 x.lo_lt_hi.le
  have hhi := right_mem_Icc.2 x.lo_lt_hi.le
  obtain ⟨hin, hout⟩ := square_chord_level x
  -- the feet of the two chords agree
  have hfoot (top : Bool) : chord x₀ x₁ (level top) = chord x.xbot x.xtop (level top) := by
    have h1 : ∃ s ∈ Icc x.lo x.hi, x.square (chord x.xbot x.xtop (level top)) = D.strand x.r s := by
      rcases Bool.eq_or_eq_not top x.up with rfl | rfl
      exacts [⟨x.hi, hhi, hout⟩, ⟨x.lo, hlo, hin⟩]
    obtain ⟨s, hs, h1⟩ := h1
    obtain ⟨u, -, h2⟩ := hmem hs (hunit (level_mem_Icc top)) h1
    obtain rfl : u = level top := congrArg Prod.snd h2
    exact h2
  obtain rfl : x₀ = x.xbot := by simpa [chord, level] using congrArg Prod.fst (hfoot false)
  obtain rfl : x₁ = x.xtop := by simpa [chord, level] using congrArg Prod.fst (hfoot true)
  -- the inner points agree
  have hstrand {s s'} (hs : s ∈ Icc x.lo x.hi) (hs' : s' ∈ Icc x.lo x.hi)
      (e : D.strand x.r s = D.strand x.r s') : s = s' := by
    refine (D.strand_injective _ _ _ _ (hIcc hs) (hIcc hs') e).2.resolve_right fun h => ?_
    refine (abs_sub_lt_iff.2 ⟨?_, ?_⟩).ne h.2 <;>
      linarith [hs.1, hs.2, hs'.1, hs'.2, x.lo_pos, x.hi_lt_one]
  have hchord {u u'} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
      (e : x.square (chord x.xbot x.xtop u) = x.square (chord x.xbot x.xtop u')) : u = u' :=
    chord_injective _ _ (x.square_injOn (hunit hu) (hunit hu') e)
  have hinner {s u} (hs : s ∈ Icc x.lo x.hi) (hu : u ∈ Icc (0 : ℝ) 1)
      (e : x.square (chord x.xbot x.xtop u) = D.strand x.r s) :
      s ∈ Ioo x.lo x.hi ↔ u ∈ Ioo (0 : ℝ) 1 := by
    have h1 : x.lo = s ↔ level (!x.up) = u :=
      ⟨fun h => hchord (level_mem_Icc _) hu (by rw [e, ← h, hin]),
        fun h => hstrand hlo hs (by rw [← e, ← h, hin])⟩
    have h2 : s = x.hi ↔ u = level x.up :=
      ⟨fun h => hchord hu (level_mem_Icc _) (by rw [e, h, hout]),
        fun h => hstrand hs hhi (by rw [← e, h, hout])⟩
    rw [mem_Ioo, mem_Ioo, hs.1.lt_iff_ne, hs.2.lt_iff_ne, hu.1.lt_iff_ne, hu.2.lt_iff_ne, Ne, Ne,
      h1, h2]
    cases x.up <;> simp [level, eq_comm, and_comm]
  refine ⟨Subset.antisymm ?_ ?_, fun s hs q hq e => ?_, fun s hs q hq e => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨q, hq, e⟩ := x.arc_subset s hs'
    obtain ⟨u, hu, rfl⟩ := hmem hs' hq e
    exact ⟨u, (hinner hs' hu e).1 hs, e⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hu' := Ioo_subset_Icc_self hu
    obtain ⟨-, z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, e⟩ := hseg.symm.subset (mem_image_of_mem _ hu')
    obtain ⟨rfl, hs'⟩ := x.meets _ (hunit hu') _ _ hs e
    exact ⟨s, (hinner hs' hu' e.symm).2 hu, e⟩
  · have key (c : ℝ) : 0 < det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1))
        (D.framing x.r s) + c * det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1))
          (deriv (D.strand x.r) s) := by
      simpa [det3_add_right, det3_smul_right] using
        hfront _ (D.mem_figure_fst x.r (hIcc hs) c) q hq e.symm
    by_contra h
    have := key (-(det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1))
      (D.framing x.r s)) / det3 (fderiv ℝ x.square q (1, 0)) (fderiv ℝ x.square q (0, 1))
        (deriv (D.strand x.r) s))
    rw [div_mul_cancel₀ _ h] at this
    linarith
  · simpa using hfront _ (D.mem_figure_fst x.r (hIcc hs) 0) q hq e.symm

end Published2.Links.RibbonStabilization
