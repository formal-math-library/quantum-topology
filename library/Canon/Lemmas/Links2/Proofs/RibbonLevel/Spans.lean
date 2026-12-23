import Canon.Lemmas.Links2.Proofs.RibbonGraph.FreeEnds
import Canon.Lemmas.Links2.Proofs.RibbonLevel.CutCircles
import Canon.Lemmas.RibbonGraph.Straighten
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Faces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve

/-!
# Spans of a slab and ribbon diagrams over the square

In the proofs an arrangement of framed arcs and squares of space may span the slab between two
heights (`Canon.Skein.RibbonLevel.IsSpan`): it leads from a row of ends on the bottom face to one on
the top face, all inner ends of arcs are attached or go on as arcs, and near the faces it consists
of vertical lines.  Joined up and read in the cube such an arrangement is a ribbon diagram over the
square (`RibbonGraphB.Diagram`), and every ribbon diagram between rows of ends arises in this way.
The official notion asks in addition that every coupon has a parametrisation for which the height
grows from its bottom to its top base.

## Main definitions and results

* `Published2.Links.RibbonLevel.ShowsDiagram`: the arrangement is the diagram.
* `Published2.Links.RibbonLevel.exists_showsDiagram_iff`: the spans that are ribbon diagrams.
* `Published2.Links.RibbonLevel.exists_isSpan`: every ribbon diagram is a span.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonLevel

open Canon (CouponColour TangleEnd)
open Canon.Skein (RibbonPicture RibbonArrangement RibbonPoint)
open Canon.Skein.RibbonExamples (framedPoint)
open Canon.Skein.RibbonLevel (IsSpan IsLineEnd lineFraming lineRibbons bottomEnd topEnd)
open Canon.Skein.RibbonTangle (Tangle Space speed framing IsFreeEnd hasDerivWithinAt_coord
  continuousOn_coord)
open RibbonGraphB (det3 level outward unitSquare openCube dirParam toEnd IsStraightEnd IsSameCoupon)
open RibbonGraph (SlabMatch IsSlabGraph IsEndAt slabVector slabPieces slabMatch isValid_slabPieces)
open RibbonSkein.OtherBridge (slabChart slabLinear slabInv)

variable {V : Type u}

/-- The points of the square for the ends `s` at the places `P`: they lie on a line through the
centre and are framed across it. -/
def linePoint (s : List (TangleEnd V)) (P : Fin s.length → ℝ) (i : Fin s.length) :
    (ℝ × ℝ) × (ℝ × ℝ) × V × Bool :=
  ((1 / 2, (P i + 1) / 2), (1, 0), s.get i)

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {s t : List (TangleEnd V)} {P : Fin s.length → ℝ} {Q : Fin t.length → ℝ} {a b : ℝ}

/-! ### Spans are ribbon diagrams -/

/-- Where the picture of a graph consists of vertical lines, its strands run along them. -/
theorem exists_of_restrict_eq {G : Tangle V (CouponColour V)} {h ε : ℝ} {J : Set ℝ}
    (hpic : (RibbonPicture.ofGraph G).restrict {z | |z 1 - h| ≤ ε} = (lineRibbons s P J, ∅))
    {e : G.Strand} {u : ℝ} (hu : u ∈ G.domain e) (hz : |G.curve e u 1 - h| ≤ ε) :
    ∃ i, ∃ r > (0 : ℝ), G.curve e u = !₂[P i, G.curve e u 1, 0] ∧
      framing G e u = lineFraming (s.get i).2 ∧
      speed G e u = (bif (s.get i).2 then r else -r) • EuclideanSpace.single 1 1 ∧
      G.strandColour e = (s.get i).1 := by
  have hm : ((G.band e u, ⟨G.curve e u, (1 : ℝ) • G.velocity e u⟩, G.strandColour e) :
      RibbonPoint V (𝓡 3) Space) ∈
        ((RibbonPicture.ofGraph G).restrict {z | |z 1 - h| ≤ ε}).1 :=
    ⟨⟨e, u, hu, 1, one_pos, rfl⟩, hz⟩
  rw [hpic] at hm
  obtain ⟨i, y, -, r, hr, hd⟩ := hm
  have h1 : G.curve e u = !₂[P i, y, 0] :=
    congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.1.proj) hd
  have h2 : framing G e u = lineFraming (s.get i).2 :=
    congrArg (fun d : RibbonPoint V (𝓡 3) Space => (d.1.2 : Space)) hd
  have h3 : (1 : ℝ) • speed G e u = (bif (s.get i).2 then r else -r) • EuclideanSpace.single 1 1 :=
    congrArg (fun d : RibbonPoint V (𝓡 3) Space => (d.2.1.2 : Space)) hd
  have h4 : G.strandColour e = (s.get i).1 :=
    congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.2.2) hd
  refine ⟨i, r, hr, ?_, h2, by rwa [one_smul] at h3, h4⟩
  have h5 : G.curve e u 1 = y := by rw [h1]; rfl
  rw [h5, h1]

/-- The derivative of a function at the end of the unit interval where it is least. -/
theorem deriv_end_nonneg {f : ℝ → ℝ} {f' : ℝ} {k : Fin 2}
    (hf : HasDerivWithinAt f f' (Icc 0 1) ((k : ℕ) : ℝ))
    (hmin : ∀ u ∈ Icc (0 : ℝ) 1, f ((k : ℕ) : ℝ) ≤ f u) : 0 ≤ if k = 1 then -f' else f' := by
  have hm : IsLocalMinOn f (Icc 0 1) ((k : ℕ) : ℝ) :=
    eventually_nhdsWithin_of_forall hmin
  have key : ∀ y : ℝ, segment ℝ ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + y) ⊆ Icc 0 1 → 0 ≤ y * f' :=
    fun y hy => by
      simpa using hm.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt
        (mem_posTangentConeAt_of_segment_subset hy)
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · simpa using key 1 (by simp [segment_eq_Icc])
  · simpa using key (-1) (by simp [segment_symm, segment_eq_Icc])

/-- A strand that ends at a face near which the picture consists of vertical lines ends vertically
at the place of one of them, with its colour, direction and framing. -/
theorem exists_isEndAt (h : a < b) {G : Tangle V (CouponColour V)} {top : Bool} {ε : ℝ}
    (hε : 0 < ε) {J : Set ℝ}
    (hpic : (RibbonPicture.ofGraph G).restrict {z | |z 1 - (if top then b else a)| ≤ ε} =
      (lineRibbons s P J, ∅))
    (hmem : ∀ e, ∀ u ∈ G.domain e, G.curve e u 1 ∈ Icc a b) {i : Fin G.numEdges} {k : Fin 2}
    (hk : G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 = if top then b else a) :
    ∃ j, IsEndAt a b G i k top (linePoint s P j) := by
  have hkm : ((k : ℕ) : ℝ) ∈ G.domain (Sum.inr i) := Canon.arcEnd_mem_Icc k
  obtain ⟨j, r, hr, hc, hf, hs, hcol⟩ := exists_of_restrict_eq hpic hkm (by simp [hk, hε.le])
  have hba : 0 < b - a := sub_pos.2 h
  refine ⟨j, hcol, ?_, ?_, ?_, ?_⟩
  · have hd := hasDerivWithinAt_coord G (Sum.inr i) 1 hkm
    have hs1 : speed G (Sum.inr i) ((k : ℕ) : ℝ) 1 = bif (s.get j).2 then r else -r := by simp [hs]
    rw [hs1] at hd
    have h1 : ∀ u ∈ Icc (0 : ℝ) 1, G.curve (Sum.inr i) u 1 ∈ Icc a b := fun u hu => hmem _ u hu
    show (s.get j).2 = _
    cases top
    · have h2 := deriv_end_nonneg hd fun u hu => by simpa [hk] using (h1 u hu).1
      by_cases hk1 : k = 1 <;> cases hj : (s.get j).2 <;> rw [hj] at h2 <;>
        simp [hk1] at h2 ⊢ <;> linarith
    · have h2 := deriv_end_nonneg hd.neg fun u hu => by simpa [hk] using (h1 u hu).2
      by_cases hk1 : k = 1 <;> cases hj : (s.get j).2 <;> rw [hj] at h2 <;>
        simp [hk1] at h2 ⊢ <;> linarith
  · rw [hc, hk]
    cases top <;> simp [slabInv, linePoint, level, hba.ne']
  · have hcont : ∀ c : Fin 3, Tendsto (fun u => G.curve (Sum.inr i) u c)
        (𝓝[Icc (0 : ℝ) 1] ((k : ℕ) : ℝ)) (𝓝 (G.curve (Sum.inr i) ((k : ℕ) : ℝ) c)) := fun c =>
      continuousOn_coord G (Sum.inr i) c _ hkm
    have h0 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((k : ℕ) : ℝ), |G.curve (Sum.inr i) u 1 -
        (if top then b else a)| ≤ ε := by
      have h1 := ((hcont 1).sub_const (if top then b else a)).abs
      rw [hk, sub_self, abs_zero] at h1
      exact (h1.eventually (gt_mem_nhds hε)).mono fun u hu => hu.le
    have h1 : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] ((k : ℕ) : ℝ),
        G.curve (Sum.inr i) u 0 ∉ range P \ {P j} := by
      refine (hcont 0).eventually
        (((Set.finite_range P).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds ?_)
      rw [hc]
      simp
    filter_upwards [h0, h1, self_mem_nhdsWithin] with u hu hu1 hum
    obtain ⟨j', -, -, hc', -⟩ := exists_of_restrict_eq hpic (e := Sum.inr i) hum hu
    have h2 : P j' = P j := by
      by_contra hne
      refine hu1 ⟨⟨j', ?_⟩, ?_⟩ <;> rw [hc'] <;> simp [hne]
    rw [hc', h2]
    simp [slabInv, linePoint]
  · rw [hs, hf]
    have h1 := div_pos hr hba
    cases hj : (s.get j).2 <;> simp [linePoint, slabVector, lineFraming, det3]
    · rw [neg_div]
      linarith
    · rw [← div_eq_mul_inv]
      linarith

/-- A strand meets a face near which the picture consists of vertical lines only at a free end. -/
theorem exists_isFreeEnd {G : Tangle V (CouponColour V)} {top : Bool} {ε : ℝ}
    (hε : 0 < ε) {J : Set ℝ}
    (hpic : (RibbonPicture.ofGraph G).restrict {z | |z 1 - (if top then b else a)| ≤ ε} =
      (lineRibbons s P J, ∅))
    (hmem : ∀ e, ∀ u ∈ G.domain e, G.curve e u 1 ∈ Icc a b)
    (hsq : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q 1 ∈ Ioo a b) {e : G.Strand} {u : ℝ}
    (hu : u ∈ G.domain e) (hz : G.curve e u 1 = if top then b else a) :
    ∃ i k, IsFreeEnd G i k ∧ e = Sum.inr i ∧ u = ((k : ℕ) : ℝ) := by
  obtain ⟨j, r, hr, -, -, hs, -⟩ := exists_of_restrict_eq hpic hu (by simp [hz, hε.le])
  have hs1 : speed G e u 1 ≠ 0 := by
    rw [hs]
    cases (s.get j).2 <;> simp [hr.ne']
  have hint : G.domain e ∉ 𝓝 u := fun hn => by
    refine hs1 (IsLocalExtr.hasDerivAt_eq_zero ?_ ((hasDerivWithinAt_coord G e 1 hu).hasDerivAt hn))
    cases top
    · exact .inl (by filter_upwards [hn] with w hw using by simpa [hz] using (hmem e w hw).1)
    · exact .inr (by filter_upwards [hn] with w hw using by simpa [hz] using (hmem e w hw).2)
  rcases e with i | i
  · exact absurd univ_mem hint
  obtain ⟨k, rfl⟩ : ∃ k : Fin 2, u = ((k : ℕ) : ℝ) := by
    by_contra! hne
    have h0 : u ≠ 0 := by simpa using hne 0
    have h1 : u ≠ 1 := by simpa using hne 1
    exact hint (Icc_mem_nhds (lt_of_le_of_ne hu.1 h0.symm) (lt_of_le_of_ne hu.2 h1))
  refine ⟨i, k, ?_, rfl, rfl⟩
  cases hx : G.endpoint (i, k) with
  | inr x => exact ⟨x, hx⟩
  | inl x =>
    have h1 := hsq x.1 _ ((G.label x.1).portPoint_mem x.2)
    rw [← (G.attached i k x.1 x.2 hx).2.2.1] at h1
    change G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 ∈ Ioo a b at h1
    rw [hz] at h1
    cases top
    · exact absurd h1.1 (lt_irrefl _)
    · exact absurd h1.2 (lt_irrefl _)

/-- The square `κ`, read in the cube, has a parametrisation for which the height grows from the
bottom to the top base. -/
def IsUpward (a b : ℝ) (κ : ℝ × ℝ → Space) : Prop :=
  ∃ K : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
    (∀ q ∈ unitSquare, Function.Injective (fderiv ℝ K q) ∧ 0 < (fderiv ℝ K q (0, 1)).2.2) ∧
      IsSameCoupon (fun q : unitSquare => slabInv a b (κ q)) (unitSquare.domRestrict K)

variable {A : RibbonArrangement V (CouponColour V) (𝓡 3) Space} {X Y : RibbonGraphB.Boundary V}

/-- Near each face the picture of a span consists of the vertical lines of that face. -/
theorem exists_restrict_eq (hA : IsSpan A s t P Q a b) :
    (∃ ε > 0, A.picture.restrict {z | |z 1 - a| ≤ ε} =
      (lineRibbons s P {y | |y - a| ≤ ε ∧ y ∈ Icc a b}, ∅)) ∧
    ∃ ε > 0, A.picture.restrict {z | |z 1 - b| ≤ ε} =
      (lineRibbons t Q {y | |y - b| ≤ ε ∧ y ∈ Icc a b}, ∅) := by
  constructor
  · have hbot := hA.eventually_restrict_face bottomEnd (.inl rfl) hA.bottom hA.exists_bottom
      fun e y c hy hc hle => by
        have h1 : (y - a) / c ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hy.1]) hc.le, (div_le_one hc).2 (le_of_abs_le hle)⟩
        obtain ⟨h0, h1⟩ := h1
        cases he : e.2 <;> simp [bottomEnd, he, div_neg] <;> constructor <;> linarith
    exact ((hbot.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      |>.exists).imp fun ε hε => ⟨hε.2, hε.1⟩
  · have htop := hA.eventually_restrict_face topEnd (.inr rfl) hA.top hA.exists_top
      fun e y c hy hc hle => by
        have h1 : (b - y) / c ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hy.2]) hc.le,
            (div_le_one hc).2 (by linarith [neg_abs_le (y - b)])⟩
        have h2 : (y - b) / c = -((b - y) / c) := by ring
        obtain ⟨h0, h1⟩ := h1
        cases he : e.2 <;> simp [topEnd, he, div_neg] <;> constructor <;> linarith
    exact ((htop.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))
      |>.exists).imp fun ε hε => ⟨hε.2, hε.1⟩

/-- Every vertical line of a picture of a graph is met by a strand. -/
theorem exists_curve_eq {G : Tangle V (CouponColour V)} {h ε : ℝ} {J : Set ℝ}
    (hpic : (RibbonPicture.ofGraph G).restrict {z | |z 1 - h| ≤ ε} = (lineRibbons s P J, ∅))
    (hJ : h ∈ J) (j : Fin s.length) : ∃ e, ∃ u ∈ G.domain e, G.curve e u = !₂[P j, h, 0] := by
  have hm := hpic.symm ▸ (show _ ∈ ((lineRibbons s P J, ∅) : RibbonPicture V (CouponColour V) (𝓡 3)
    Space).1 from ⟨j, h, hJ, 1, one_pos, rfl⟩)
  obtain ⟨⟨e, u, hu, r, -, he⟩, -⟩ := hm
  exact ⟨e, u, hu, (congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.1.proj) he).symm⟩

/-- A point inside the slab lies in the open cube. -/
theorem slabInv_mem_openCube {z : Space} (h : a < b) (h0 : |z 0| < 1) (h1 : z 1 ∈ Ioo a b)
    (h2 : |z 2| < 1) : slabInv a b z ∈ openCube := by
  rw [abs_lt] at h0 h2
  have hba := sub_pos.2 h
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, div_pos (sub_pos.2 h1.1) hba, (div_lt_one hba).2 (by linarith [h1.2])⟩
  all_goals
    simp only [slabInv]
    linarith

/-- A graph with the picture of a span runs through the slab. -/
theorem isSlabGraph_of_isSpan (h : a < b) (hA : IsSpan A s t P Q a b)
    (hX : X.pts = range (linePoint s P)) (hY : Y.pts = range (linePoint t Q))
    (hup : ∀ c, IsUpward a b (A.square c)) {G : Tangle V (CouponColour V)}
    (hG : RibbonPicture.ofGraph G = A.picture)
    (hfree : ∀ i k e, G.endpoint (i, k) = Sum.inr e →
      (G.edge i ((k : ℕ) : ℝ)).proj ∉ {z : Space | z 1 ∈ Ioo a b}) :
    IsSlabGraph a b G X Y := by
  have hmem : ∀ z ∈ (RibbonPicture.ofGraph G).points, |z 0| < 1 ∧ z 1 ∈ Icc a b ∧ |z 2| < 1 :=
    fun z hz => hA.points_mem (hG ▸ hz)
  have hcurve : ∀ e, ∀ u ∈ G.domain e, G.curve e u ∈ (RibbonPicture.ofGraph G).points :=
    fun e u hu => .inl ⟨_, ⟨e, u, hu, 1, one_pos, rfl⟩, rfl⟩
  have hsq : ∀ c, ∃ c', ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q = A.square c' q := fun c => by
    have h1 : ((fun p : Icc (0 : ℝ × ℝ) 1 => G.coupon c p), G.label c) ∈ A.picture.2 := by
      rw [← hG]
      exact ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := h1
    exact ⟨c', fun q hq => (congrFun (congrArg Prod.fst hc') ⟨q, hq⟩).symm⟩
  have hheight : ∀ e, ∀ u ∈ G.domain e, G.curve e u 1 ∈ Icc a b := fun e u hu =>
    (hmem _ (hcurve e u hu)).2.1
  have hcoupon : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      |G.coupon c q 0| < 1 ∧ G.coupon c q 1 ∈ Ioo a b ∧ |G.coupon c q 2| < 1 := fun c q hq => by
    obtain ⟨c', hc'⟩ := hsq c
    rw [hc' q hq]
    exact hA.square_mem c' q hq
  have hheight' : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, G.coupon c q 1 ∈ Ioo a b := fun c q hq =>
    (hcoupon c q hq).2.1
  obtain ⟨⟨ε, hε, hbot⟩, δ, hδ, htop⟩ := exists_restrict_eq hA
  rw [← hG] at hbot htop
  have hface : ∀ top : Bool, ∀ e, ∀ u ∈ G.domain e, G.curve e u 1 = (if top then b else a) →
      ∃ i k, IsFreeEnd G i k ∧ e = Sum.inr i ∧ u = ((k : ℕ) : ℝ) := fun top e u hu hz => by
    cases top
    · exact exists_isFreeEnd hε (top := false) hbot hheight hheight' hu hz
    · exact exists_isFreeEnd hδ (top := true) htop hheight hheight' hu hz
  have hend : ∀ (top : Bool) i (k : Fin 2),
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 = (if top then b else a) →
        ∃ p ∈ (if top then Y else X).pts, IsEndAt a b G i k top p := fun top i k hz => by
    cases top
    · obtain ⟨j, hj⟩ := exists_isEndAt h (top := false) hε hbot hheight hz
      exact ⟨_, hX ▸ mem_range_self j, hj⟩
    · obtain ⟨j, hj⟩ := exists_isEndAt h (top := true) hδ htop hheight hz
      exact ⟨_, hY ▸ mem_range_self j, hj⟩
  refine ⟨fun e u hu hnot => ?_, fun c q hq => ?_, fun c => ?_, fun i k hik => ?_,
    fun top p hp => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hmem _ (hcurve e u hu)
    refine slabInv_mem_openCube h h0 ⟨lt_of_le_of_ne h1.1 fun he => ?_,
      lt_of_le_of_ne h1.2 fun he => ?_⟩ h2
    · obtain ⟨i, k, hik, rfl, rfl⟩ := hface false e u hu he.symm
      exact hnot i k hik rfl rfl
    · obtain ⟨i, k, hik, rfl, rfl⟩ := hface true e u hu he
      exact hnot i k hik rfl rfl
  · obtain ⟨h0, h1, h2⟩ := hcoupon c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq)
    exact slabInv_mem_openCube h h0 h1 h2
  · obtain ⟨c', hc'⟩ := hsq c
    obtain ⟨K, hK, hKu, hKs⟩ := hup c'
    refine ⟨K, hK, hKu, ?_⟩
    convert hKs using 3 with q
    exact hc' q (RibbonSkein.OtherBridge.unitSquare_eq ▸ q.2)
  · obtain ⟨x, hx⟩ := hik
    have h1 := hheight (Sum.inr i) _ (Canon.arcEnd_mem_Icc k)
    have h2 := hfree i k x hx
    rcases h1.1.eq_or_lt with he | he
    · exact ⟨false, hend false i k he.symm⟩
    · rcases h1.2.eq_or_lt with he' | he'
      · exact ⟨true, hend true i k he'⟩
      · exact absurd ⟨he, he'⟩ h2
  · have hex : ∃ e, ∃ u ∈ G.domain e, G.curve e u 1 = (if top then b else a) ∧
        slabInv a b (G.curve e u) = (p.1.1, p.1.2, level top) := by
      have hba := (sub_pos.2 h).ne'
      cases top
      · obtain ⟨j, rfl⟩ := hX ▸ hp
        obtain ⟨e, u, hu, he⟩ := exists_curve_eq hbot ⟨by simp [hε.le], le_rfl, h.le⟩ j
        exact ⟨e, u, hu, by simp [he], by simp [he, slabInv, linePoint, level]⟩
      · obtain ⟨j, rfl⟩ := hY ▸ hp
        obtain ⟨e, u, hu, he⟩ := exists_curve_eq htop ⟨by simp [hδ.le], h.le, le_rfl⟩ j
        exact ⟨e, u, hu, by simp [he], by simp [he, slabInv, linePoint, level, hba]⟩
    obtain ⟨e, u, hu, hz, he⟩ := hex
    obtain ⟨i, k, hik, rfl, rfl⟩ := hface top e u hu hz
    exact ⟨i, k, hik, he⟩

/-! ### Ribbon diagrams are spans -/

/-- A straight end is a vertical line near the end. -/
theorem eventually_of_isStraightEnd {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsStraightEnd γ ν e top p v) : ∀ᶠ s in 𝓝 (level e),
      γ s = (p.1, p.2, level top + outward top * toEnd e s) ∧ ν s = (v.1, v.2, 0) := by
  have ht : Tendsto (toEnd e) (𝓝 (level e)) (𝓝 0) :=
    (RibbonGraphB.continuous_toEnd e).tendsto' _ _ (RibbonGraphB.toEnd_level e)
  filter_upwards [ht.eventually h] with s hs
  rwa [RibbonGraphB.fromEnd_toEnd] at hs

/-- The velocity of a curve at a straight end. -/
theorem deriv_of_isStraightEnd {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsStraightEnd γ ν e top p v) : deriv γ (level e) = (0, 0, outward top * outward e) := by
  have h1 : HasDerivAt (fun s => (p.1, p.2, level top + outward top * toEnd e s))
      (0, 0, outward top * outward e) (level e) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (((RibbonGraphB.hasDerivAt_toEnd e _).const_mul _).const_add _))
  exact (h1.congr_of_eventuallyEq
    ((eventually_of_isStraightEnd h).mono fun s hs => hs.1)).deriv

/-- The vector along a row for a ribbon that points up or down. -/
def rowVector (up : Bool) : ℝ × ℝ × ℝ := (0, -(outward up / 2), 0)

/-- In a diagram with straight ends at points framed along the first coordinate the side vectors
can be chosen to point along the second coordinate near the free ends. -/
theorem exists_straight_realisation {D : RibbonGraphB.Diagram X Y} (hD : D.IsStraight)
    (hv : ∀ top : Bool, ∀ p ∈ (if top then Y else X).pts, p.2.1 = ((1 : ℝ), (0 : ℝ))) :
    ∃ R : D.Realisation, ∀ b, D.graph.IsFree b →
      ∃ top : Bool, ∃ p ∈ (if top then Y else X).pts, D.colouring.ribbon b.1 = p.2.2.1 ∧
        p.2.2.2 = D.graph.upward b top ∧
          IsStraightEnd (D.strand b.1) (D.framing b.1) b.2 top p.1 p.2.1 ∧
            ∀ᶠ s in 𝓝 (level b.2), R.side b.1 s = rowVector p.2.2.2 := by
  classical
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation D
  choose top p hp hcol hdir hstr using hD
  let w : Fin D.graph.ribbons → Bool → ℝ × ℝ × ℝ := fun r e =>
    if h : D.graph.IsFree (r, e) then rowVector (p (r, e) h).2.2.2 else R.side r (level e)
  have hw : ∀ r e, 0 < det3 (D.framing r (level e)) (D.dirVel r (level e)) (w r e) := fun r e => by
    by_cases h : D.graph.IsFree (r, e)
    · have h1 := hstr (r, e) h
      have h2 : D.framing r (level e) = (1, 0, 0) := by
        have h3 := (eventually_of_isStraightEnd h1).self_of_nhds.2
        rwa [hv _ _ (hp (r, e) h)] at h3
      simp only [w, dif_pos h, h2, RibbonGraphB.Diagram.dirVel, deriv_of_isStraightEnd h1, hdir,
        rowVector, RibbonGraphB.upward]
      cases e <;> cases D.graph.dir r <;> cases top (r, _) h <;> norm_num [outward, det3]
    · simp only [w, dif_neg h]
      have h1 := R.side_pos r (level e) (RibbonGraphB.level_mem_Icc e)
      rwa [show det3 (D.framing r (level e)) (D.dirVel r (level e)) (R.side r (level e)) =
        det3 (D.dirVel r (level e)) (R.side r (level e)) (D.framing r (level e)) by
          simp only [det3]; ring]
  have hex := fun r => RibbonGraph.exists_normal (D.framing_contDiff r)
    (β := D.dirVel r) ((contDiff_infty_iff_deriv.1 (D.strand_contDiff r)).2.const_smul _)
    (fun s hs => (LinearIndependent.pair_symm_iff).1 (D.linearIndependent_dirVel r hs)) (w r) (hw r)
  choose n hn hpos hend using hex
  refine ⟨⟨R.g, fun r => if D.graph.annular r then R.side r else n r, R.isSquareShear, fun r => ?_,
    fun r hr => ?_, fun r s hs => ?_, fun ℓ => ?_⟩, fun b hb => ⟨top b hb, p b hb, hp b hb,
      hcol b hb, hdir b hb, hstr b hb, ?_⟩⟩
  · split_ifs
    exacts [R.side_contDiff r, hn r]
  · simp only [hr, if_true]
    exact R.side_periodic r hr
  · split_ifs
    · exact R.side_pos r s hs
    · rw [show det3 (D.dirVel r s) (n r s) (D.framing r s) =
        det3 (D.framing r s) (D.dirVel r s) (n r s) by simp only [det3]; ring]
      exact hpos r s hs
  · have h1 : ¬D.graph.IsFree (D.graph.legEnd ℓ) := fun h => h.2 _ _ (D.graph.legEnd_mem ℓ)
    simp only [D.graph.annular_legEnd ℓ, Bool.false_eq_true, if_false]
    rw [(hend _ _).self_of_nhds]
    simp only [w, dif_neg h1]
    exact R.side_leg ℓ
  · simp only [hb.1, Bool.false_eq_true, if_false]
    refine (hend b.1 b.2).mono fun s hs => hs.trans ?_
    simp only [w]
    rw [dif_pos hb]

/-- A ribbon with a straight end and side vectors along the row is there framed as in a drawing. -/
theorem isLineEnd_band (h : a < b) {D : RibbonGraphB.Diagram X Y} (R : D.Realisation)
    {r : Fin D.graph.ribbons} {k : Fin 2} {top : Bool} {j : Fin s.length} {v : ℝ × ℝ}
    (hcol : D.colouring.ribbon r = (s.get j).1)
    (hdir : (s.get j).2 = D.graph.upward (r, decide (k = 1) == D.graph.dir r) top)
    (hstr : IsStraightEnd (D.strand r) (D.framing r) (decide (k = 1) == D.graph.dir r) top
      (linePoint s P j).1 v)
    (hside : ∀ᶠ u in 𝓝 (level (decide (k = 1) == D.graph.dir r)),
      R.side r u = rowVector (s.get j).2) :
    IsLineEnd (R.band (𝓡 3) (slabChart a b) r) (D.colouring.ribbon r) (s.get j) (P j)
      (if top then b else a) k := by
  refine ⟨hcol, b - a, sub_pos.2 h, ?_⟩
  have hk : dirParam (D.graph.dir r) ((k : ℕ) : ℝ) = level (decide (k = 1) == D.graph.dir r) := by
    rw [RibbonGraphB.dirParam_end]
    fin_cases k <;> rfl
  have hlim : Tendsto (dirParam (D.graph.dir r)) (𝓝[Icc 0 1] ((k : ℕ) : ℝ))
      (𝓝 (level (decide (k = 1) == D.graph.dir r))) := by
    rw [← hk]
    exact (RibbonGraphB.contDiff_dirParam _).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [hlim.eventually (eventually_of_isStraightEnd hstr), hlim.eventually hside]
    with u hu hu'
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · have key : ∀ d top : Bool, a + (level top + outward top *
        toEnd (decide (k = 1) == d) (dirParam d u)) * (b - a) = (if top then b else a) +
          (bif ((decide (k = 1) == d) == d) == top then b - a else -(b - a)) * (u - (k : ℕ)) := by
      intro d top
      fin_cases k <;> cases d <;> cases top <;> simp [toEnd, level, outward, dirParam] <;> ring
    show slabChart a b (D.strand r (dirParam (D.graph.dir r) u)) = _
    rw [hu.1, hdir]
    ext n
    fin_cases n
    · simp only [slabChart, linePoint, framedPoint]
      simp
      ring
    · exact key _ _
    · simp [slabChart, linePoint, framedPoint]
  · refine (RibbonGraph.mfderiv_slabChart _ _).trans ?_
    rw [hu']
    show slabLinear a b (rowVector (s.get j).2) = lineFraming (s.get j).2
    ext n
    cases (s.get j).2 <;> fin_cases n <;> norm_num [rowVector, lineFraming, outward]

/-- Only points inside the slab lie in the open cube. -/
theorem of_slabInv_mem_openCube {z : Space} (h : a < b) (hz : slabInv a b z ∈ openCube) :
    |z 0| < 1 ∧ z 1 ∈ Ioo a b ∧ |z 2| < 1 := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hz
  have hba := sub_pos.2 h
  simp only [slabInv] at h1 h2 h3 h4 h5 h6
  have h7 := (div_lt_one hba).1 h6
  have h8 := (div_pos_iff_of_pos_right hba).1 h5
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- Every diagram with straight ends is a span. -/
theorem exists_isSpan_of_isStraight (h : a < b) (hX : X.pts = range (linePoint s P))
    (hY : Y.pts = range (linePoint t Q)) {D : RibbonGraphB.Diagram X Y} (hD : D.IsStraight) :
    ∃ (A : RibbonArrangement V (CouponColour V) (𝓡 3) Space) (G : Tangle V (CouponColour V)),
      IsSpan A s t P Q a b ∧ RibbonPicture.ofGraph G = A.picture ∧
        Nonempty (SlabMatch a b G D) := by
  obtain ⟨R, hR⟩ := exists_straight_realisation hD fun top p hp => by
    cases top
    · obtain ⟨j, rfl⟩ := hX ▸ hp
      rfl
    · obtain ⟨j, rfl⟩ := hY ▸ hp
      rfl
  set G := (isValid_slabPieces h R).toGraph with hG
  set m : SlabMatch a b G D := slabMatch h R
  have hS := m.isSlabGraph h
  have hJ := G.isJoinable_arrangement
  have hba := sub_pos.2 h
  have hface : ∀ i k, IsFreeEnd G i k → ∃ top : Bool,
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 = (if top then b else a) ∧
        |G.curve (Sum.inr i) ((k : ℕ) : ℝ) 0| < 1 ∧ |G.curve (Sum.inr i) ((k : ℕ) : ℝ) 2| < 1 ∧
        (top = false → ∃ j, k = bottomEnd (s.get j) ∧
          IsLineEnd (G.edge i) (G.edgeColour i) (s.get j) (P j) a (bottomEnd (s.get j))) ∧
        (top = true → ∃ j, k = topEnd (t.get j) ∧
          IsLineEnd (G.edge i) (G.edgeColour i) (t.get j) (Q j) b (topEnd (t.get j))) := by
    intro i k hik
    obtain ⟨top, p, hp, hcol, hdir, hstr, hside⟩ := hR _ ((m.isFree_base_iff h i k).2 hik)
    have hplace : ∀ x : ℝ, (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 → |x| < 1 := fun x hx =>
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    cases top
    · obtain ⟨j, rfl⟩ := hX ▸ hp
      have hl : IsLineEnd (G.edge i) (G.edgeColour i) (s.get j) (P j) a k :=
        isLineEnd_band h R (top := false) hcol hdir hstr hside
      have hk : k = bottomEnd (s.get j) := by
        have hd : (s.get j).2 = (((decide (k = 1) == D.graph.dir (m.base i k).1) ==
          D.graph.dir (m.base i k).1) == false) := hdir
        rw [bottomEnd, hd]
        generalize D.graph.dir (m.base i k).1 = d
        clear * -
        fin_cases k <;> cases d <;> rfl
      have he : G.curve (Sum.inr i) ((k : ℕ) : ℝ) = !₂[P j, a, 0] := hl.proj_eq
      refine ⟨false, by simp [he], ?_, by simp [he], fun _ => ⟨j, hk, hk ▸ hl⟩, by simp⟩
      simpa [he] using hplace _ (X.mem_openSquare _ hp).2
    · obtain ⟨j, rfl⟩ := hY ▸ hp
      have hl : IsLineEnd (G.edge i) (G.edgeColour i) (t.get j) (Q j) b k :=
        isLineEnd_band h R (top := true) hcol hdir hstr hside
      have hk : k = topEnd (t.get j) := by
        have hd : (t.get j).2 = (((decide (k = 1) == D.graph.dir (m.base i k).1) ==
          D.graph.dir (m.base i k).1) == true) := hdir
        rw [topEnd, hd]
        generalize D.graph.dir (m.base i k).1 = d
        clear * -
        fin_cases k <;> cases d <;> rfl
      have he : G.curve (Sum.inr i) ((k : ℕ) : ℝ) = !₂[Q j, b, 0] := hl.proj_eq
      refine ⟨true, by simp [he], ?_, by simp [he], by simp, fun _ => ⟨j, hk, hk ▸ hl⟩⟩
      simpa [he] using hplace _ (Y.mem_openSquare _ hp).2
  have hinner : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, (∃ i k, IsFreeEnd G i k ∧ e = Sum.inr i ∧
      u = ((k : ℕ) : ℝ)) ∨ |G.curve e u 0| < 1 ∧ G.curve e u 1 ∈ Ioo a b ∧ |G.curve e u 2| < 1 := by
    intro e u hu
    by_contra! hnot
    have h1 := hS.curve_mem e u (by rcases e with i | i; exacts [mem_univ _, hu])
      fun i k hik he hk => hnot.1 i k hik he hk
    obtain ⟨h1, h2, h3⟩ := of_slabInv_mem_openCube h h1
    exact (hnot.2 h1 h2).not_gt h3
  have hends : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, ∀ top : Bool, G.curve e u 1 = (if top then b else a) →
      ∃ i k, IsFreeEnd G i k ∧ e = Sum.inr i ∧ u = ((k : ℕ) : ℝ) := by
    intro e u hu top hz
    refine (hinner e u hu).resolve_right fun h1 => ?_
    rw [hz] at h1
    cases top
    exacts [lt_irrefl _ h1.2.1.1, lt_irrefl _ h1.2.1.2]
  refine ⟨cutCircles G.arrangement, G, ⟨inferInstanceAs (IsEmpty Empty), isJoinable_cutCircles hJ,
    fun e u hu => ?_, fun c q hq => ?_, fun e u hu hz => ?_, fun j => ?_, fun e u hu hz => ?_,
    fun j => ?_, isPairedIn_cutCircles hJ (G.isPairedIn_arrangement fun i k x hx hm => ?_)⟩,
    (G.picture_arrangement.symm.trans (picture_cutCircles hJ).symm), ⟨m⟩⟩
  · rcases hinner e u hu with ⟨i, k, hik, rfl, rfl⟩ | ⟨h0, h1, h2⟩
    · obtain ⟨top, hz, h0, h2, -⟩ := hface i k hik
      refine ⟨h0, ?_, h2⟩
      change G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 ∈ Icc a b
      rw [hz]
      cases top
      exacts [⟨le_rfl, h.le⟩, ⟨h.le, le_rfl⟩]
    · exact ⟨h0, Ioo_subset_Icc_self h1, h2⟩
  · exact of_slabInv_mem_openCube h
      (hS.coupon_mem c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq))
  · obtain ⟨i, k, hik, rfl, rfl⟩ := hends e u hu false hz
    obtain ⟨top, hz', -, -, hb, -⟩ := hface i k hik
    obtain rfl : top = false := by
      by_contra ht
      rw [Bool.not_eq_false] at ht
      subst ht
      exact h.ne (hz.symm.trans hz')
    obtain ⟨j, hk, hl⟩ := hb rfl
    exact ⟨j, by rw [hk], hl⟩
  · obtain ⟨i, k, hik, he⟩ := hS.exists_free_end false (linePoint s P j) (hX ▸ mem_range_self j)
    obtain ⟨top, hz, -, -, hb, -⟩ := hface i k hik
    obtain rfl : top = false := by
      by_contra ht
      rw [Bool.not_eq_false] at ht
      have h1 : (G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 - a) / (b - a) = 0 :=
        congrArg (fun p => p.2.2) he
      rw [hz, ht, if_pos rfl, div_self hba.ne'] at h1
      exact one_ne_zero h1
    obtain ⟨j', hk, hl⟩ := hb rfl
    have h1 : (G.curve (Sum.inr i) ((k : ℕ) : ℝ) 0 + 1) / 2 = (P j + 1) / 2 :=
      congrArg (fun p => p.2.1) he
    have h2 : G.curve (Sum.inr i) ((k : ℕ) : ℝ) = !₂[P j', a, 0] := hk ▸ hl.proj_eq
    have h3 : P j' = P j := by
      rw [h2] at h1
      simpa using h1
    have h4 : s.get j' = s.get j := congrArg (fun p => p.2.2) (X.position_injective
      (linePoint s P j') (hX ▸ mem_range_self j') (linePoint s P j) (hX ▸ mem_range_self j)
      (by simp [linePoint, h3]))
    rw [h4, h3] at hl
    exact ⟨.inr i, hl⟩
  · obtain ⟨i, k, hik, rfl, rfl⟩ := hends e u hu true hz
    obtain ⟨top, hz', -, -, -, hb⟩ := hface i k hik
    obtain rfl : top = true := by
      by_contra ht
      rw [Bool.not_eq_true] at ht
      subst ht
      exact h.ne (hz'.symm.trans hz)
    obtain ⟨j, hk, hl⟩ := hb rfl
    exact ⟨j, by rw [hk], hl⟩
  · obtain ⟨i, k, hik, he⟩ := hS.exists_free_end true (linePoint t Q j) (hY ▸ mem_range_self j)
    obtain ⟨top, hz, -, -, -, hb⟩ := hface i k hik
    obtain rfl : top = true := by
      by_contra ht
      rw [Bool.not_eq_true] at ht
      have h1 : (G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 - a) / (b - a) = 1 :=
        congrArg (fun p => p.2.2) he
      simp [hz, ht] at h1
    obtain ⟨j', hk, hl⟩ := hb rfl
    have h1 : (G.curve (Sum.inr i) ((k : ℕ) : ℝ) 0 + 1) / 2 = (Q j + 1) / 2 :=
      congrArg (fun p => p.2.1) he
    have h2 : G.curve (Sum.inr i) ((k : ℕ) : ℝ) = !₂[Q j', b, 0] := hk ▸ hl.proj_eq
    have h3 : Q j' = Q j := by
      rw [h2] at h1
      simpa using h1
    have h4 : t.get j' = t.get j := congrArg (fun p => p.2.2) (Y.position_injective
      (linePoint t Q j') (hY ▸ mem_range_self j') (linePoint t Q j) (hY ▸ mem_range_self j)
      (by simp [linePoint, h3]))
    rw [h4, h3] at hl
    exact ⟨.inr i, hl⟩
  · obtain ⟨top, hz, -⟩ := hface i k ⟨x, hx⟩
    change G.curve (Sum.inr i) ((k : ℕ) : ℝ) 1 ∈ Ioo a b at hm
    rw [hz] at hm
    cases top
    exacts [lt_irrefl _ hm.1, lt_irrefl _ hm.2]

/-! ### The two notions agree -/

/-- The arrangement `A`, joined to a ribbon graph and read in the cube, **is the ribbon diagram**
`D`, up to the parametrisation of the ribbons. -/
def ShowsDiagram (a b : ℝ) (A : RibbonArrangement V (CouponColour V) (𝓡 3) Space)
    (D : RibbonGraphB.Diagram X Y) : Prop :=
  ∃ (G : Tangle V (CouponColour V)) (D' : RibbonGraphB.Diagram X Y),
    RibbonPicture.ofGraph G = A.picture ∧ D'.figure = D.figure ∧ Nonempty (SlabMatch a b G D')

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- Different places between `-1` and `1` are those of a boundary. -/
theorem exists_boundary (hP : Function.Injective P) (hPm : ∀ i, P i ∈ Ioo (-1 : ℝ) 1) :
    ∃ X : RibbonGraphB.Boundary V, X.pts = range (linePoint s P) := by
  refine ⟨⟨range (linePoint s P), finite_range _, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := hPm i
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [linePoint] <;> linarith
  · rintro _ ⟨i, rfl⟩
    simp [linePoint]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have h1 : (P i + 1) / 2 = (P j + 1) / 2 := congrArg Prod.snd h
    rw [hP (show P i = P j by linarith)]

/-- **A span of a slab is a ribbon diagram over the square** between the rows of its ends, exactly
when its squares have parametrisations for which the height grows from bottom to top. -/
theorem exists_showsDiagram_iff (h : a < b) (hA : IsSpan A s t P Q a b)
    (hX : X.pts = range (linePoint s P)) (hY : Y.pts = range (linePoint t Q)) :
    (∃ D : RibbonGraphB.Diagram X Y, ShowsDiagram a b A D) ↔ ∀ c, IsUpward a b (A.square c) := by
  constructor
  · rintro ⟨-, G, D, hG, -, ⟨m⟩⟩ c
    have h1 : ((fun p : Icc (0 : ℝ × ℝ) 1 => A.square c p), A.label c) ∈
        (RibbonPicture.ofGraph G).2 := by
      rw [hG]
      exact ⟨c, rfl⟩
    obtain ⟨c', hc'⟩ := h1
    obtain ⟨K, hK, hKu, hKs⟩ := (m.isSlabGraph h).exists_upward c'
    refine ⟨K, hK, hKu, ?_⟩
    convert hKs using 3 with q
    exact (congrFun (congrArg Prod.fst hc')
      ⟨q, RibbonSkein.OtherBridge.unitSquare_eq ▸ q.2⟩).symm
  · intro hup
    obtain ⟨G, hG, hfree⟩ := hA.joinable.exists_graph hA.paired
    obtain ⟨D, hD⟩ := (isSlabGraph_of_isSpan h hA hX hY hup hG hfree).exists_diagram h
    exact ⟨D, G, D, hG, rfl, hD⟩

/-- **Every ribbon diagram over the square between two rows of ends is a span** of every slab. -/
theorem exists_isSpan (h : a < b) (hX : X.pts = range (linePoint s P))
    (hY : Y.pts = range (linePoint t Q)) (D : RibbonGraphB.Diagram X Y) :
    ∃ A : RibbonArrangement V (CouponColour V) (𝓡 3) Space,
      IsSpan A s t P Q a b ∧ ShowsDiagram a b A D := by
  obtain ⟨D', hD', hs⟩ := D.exists_isStraight
  obtain ⟨A, G, hA, hG, hm⟩ := exists_isSpan_of_isStraight h hX hY hs
  exact ⟨A, hA, G, D', hG, hD', hm⟩

end Published2.Links.RibbonLevel

end
