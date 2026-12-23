/-
The value of the picture of a row of feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.RowDiagram
import Canon.Lemmas.FurtherNotions.KirbyStack.RowLegs
import Canon.Lemmas.FurtherNotions.KirbyStack.SlabCut

/-!
# The value of a row of feet

In a slab whose middle is a row of feet of 1-handles, the ribbons of the picture follow the legs of
these feet.  The value of the picture is the row of the coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.FollowsRow.arrow_presentedVal_eq`
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open FurtherNotions.KirbyStack (Column IsRow)
open FurtherNotions.KirbyPlug (IsStrict arrowMonoid)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The column over the foot `e` of the handle `i` of a row. -/
def rowColumn (r i : ℕ) (e : Bool) : Column where
  place := footPlace i e
  reach top := 1 - outward top * rowLift r i
  lt_reach top := by
    rw [rowLift]
    cases top <;> split_ifs <;> norm_num [outward]

/-- The slab of a column over a foot of a row has the height two. -/
theorem size_rowColumn (r i : ℕ) (e : Bool) : (rowColumn r i e).size = 2 := by
  simp [Column.size, rowColumn, outward]
  ring

/-- The height over the foot, in the coordinates of the slab. -/
theorem elevation_rowColumn (r i : ℕ) (e : Bool) (z x : ℝ) :
    (rowColumn r i e).elevation ((x - (z - 1)) / 2) = x - z - rowLift r i := by
  rw [Column.elevation, size_rowColumn]
  simp [rowColumn, outward]
  ring

/-- The coupon of a foot in the coordinates of the slab. -/
theorem toSlab_couponSquare (r i : ℕ) (e : Bool) (z : ℝ) (q : ℝ × ℝ) :
    toSlab (z - 1) 2 (rowHandle r z i e (couponSquare 1 e q)) = (rowColumn r i e).disc q := by
  have h : rowHandle r z i e (couponSquare 1 e q) = !₂[footPlace i e +
      Real.sin (KirbyStack.angle q.1) / 8, 0,
        z + rowLift r i + (2 * q.2 - 1) * Real.cos (KirbyStack.angle q.1) / 8] := by
    ext l
    cases e <;> fin_cases l <;>
      simp [rowHandle, standardFoot, couponSquare, mirror, footPlace, KirbyStack.angle]
    all_goals ring
  rw [h, toSlab, Column.disc, size_rowColumn]
  refine Prod.ext (by simp [toUnitInterval]) (Prod.ext rfl ?_)
  simp [rowColumn, outward]
  ring

variable {r m i : ℕ} {e top : Bool} {z o : ℝ} {p : Space}

/-- The legs of a foot in the coordinates of the slab. -/
theorem leg_rowColumn (h1 : p 1 = 0)
    (h0 : p 0 = footPlace i e + o * spread (outward top * (p 2 - z - rowLift r i))) :
    (rowColumn r i e).leg top (toUnitInterval (footPlace i e + o)) ((p 2 - (z - 1)) / 2) =
      toSlab (z - 1) 2 p := by
  rw [Column.leg, elevation_rowColumn, ofUnitInterval_toUnitInterval, toSlab, h1, h0]
  simp [toUnitInterval, rowColumn]

/-- The heights at which such a leg runs outside the foot. -/
theorem mem_legTimes_rowColumn (h1 : p 1 = 0)
    (h0 : p 0 = footPlace i e + o * spread (outward top * (p 2 - z - rowLift r i))) :
    (p 2 - (z - 1)) / 2 ∈ (rowColumn r i e).legTimes top (toUnitInterval (footPlace i e + o)) ↔
      |p 2 - z| ≤ 1 ∧ 0 < outward top * (p 2 - z - rowLift r i) ∧
        p ∉ rowHandle r z i e '' ball 0 1 := by
  have h2 : (p 2 - (z - 1)) / 2 ∈ Icc (0 : ℝ) 1 ↔ |p 2 - z| ≤ 1 := by
    rw [mem_Icc, abs_le, le_div_iff₀ two_pos, div_le_iff₀ two_pos]
    exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩
  rw [Column.legTimes, mem_ofPred_eq, elevation_rowColumn, ofUnitInterval_toUnitInterval, h2,
    rowHandle, mem_standardFoot_image_ball_iff, not_lt, h1, h0]
  have h3 : footPlace i e + o - (rowColumn r i e).place = o := add_sub_cancel_left _ _
  have h4 : footPlace i e + o * spread (outward top * (p 2 - z - rowLift r i)) - footPlace i e =
      o * spread (outward top * (p 2 - z - rowLift r i)) := add_sub_cancel_left _ _
  rw [h3, h4, sub_sub, zero_pow two_ne_zero, add_zero]

/-- Different feet have a distance of at least `1`. -/
theorem eq_of_abs_footPlace_sub_lt {i' : ℕ} {e' : Bool}
    (h : |footPlace i' e' - footPlace i e| < 1) : i' = i ∧ e' = e := by
  have h1 : 2 * i' + e'.toNat = 2 * i + e.toNat := by
    by_contra hne
    refine absurd h (not_lt.2 ?_)
    rw [footPlace, footPlace, add_sub_add_right_eq_sub]
    have h2 : ((2 * i' + e'.toNat : ℕ) : ℤ) - (2 * i + e.toNat : ℕ) ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs h2
  cases e <;> cases e' <;> simp at h1 ⊢ <;> omega

/-- Over a foot of a row there are no points of other feet. -/
theorem notMem_rowFeet_iff {n : ℕ} (hi : i < r + n) (hp : |p 0 - footPlace i e| < 3 / 8) :
    (∀ φ ∈ rowFeet r n z, ∀ e, p ∉ φ e '' ball 0 1) ↔ p ∉ rowHandle r z i e '' ball 0 1 := by
  refine ⟨fun h => h _ (mem_rowFeet_iff.2 ⟨i, hi, rfl⟩) e, fun h φ hφ e' => ?_⟩
  obtain ⟨i', -, rfl⟩ := mem_rowFeet_iff.1 hφ
  rcases lt_or_ge |footPlace i' e' - footPlace i e| 1 with h1 | h1
  · obtain ⟨rfl, rfl⟩ := eq_of_abs_footPlace_sub_lt h1
    exact h
  · rw [rowHandle, mem_standardFoot_image_ball_iff, not_lt]
    have h2 : 5 / 8 ≤ |p 0 - footPlace i' e'| := by
      have h3 := abs_sub_le (footPlace i' e') (p 0) (footPlace i e)
      rw [abs_sub_comm (footPlace i' e') (p 0)] at h3
      linarith
    have h3 : (5 / 8 : ℝ) ^ 2 ≤ (p 0 - footPlace i' e') ^ 2 := by
      rw [← sq_abs (p 0 - _)]
      exact pow_le_pow_left₀ (by norm_num) h2 2
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2 - (z + rowLift r i'))]

variable {C : Type u} [Category.{v} C]

/-- The columns over the feet of a row, with the colours `u` of their coupons. -/
def rowList (r m : ℕ) (u : ℕ → Bool → Arrow C) : List (Column × Arrow C) :=
  (List.range (r + m)).flatMap fun i =>
    [(rowColumn r i false, u i false), (rowColumn r i true, u i true)]

/-- The list `rowList` contains exactly the columns over the feet of the first `r + m` handles, with
the colours of their coupons. -/
theorem mem_rowList_iff {u : ℕ → Bool → Arrow C} {x : Column × Arrow C} :
    x ∈ rowList r m u ↔ ∃ i < r + m, ∃ e, x = (rowColumn r i e, u i e) := by
  simp [rowList]

/-- The columns of a row stand from left to right, at least one apart. -/
theorem pairwise_rowList (r m : ℕ) (u : ℕ → Bool → Arrow C) :
    (rowList r m u).Pairwise fun x y => x.1.place + 1 ≤ y.1.place := by
  refine List.pairwise_flatMap.2 ⟨fun i _ => ?_, ?_⟩
  · simp [rowColumn, footPlace]
    linarith
  · refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    simp [rowColumn, footPlace]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {P : Space → Space → Space → Prop} {k : ℕ → ℕ} {X : C} {F : Set ((ℝ × ℝ → Space) × Arrow C)}
  {u : ℕ → Bool → Arrow C} {T : Diagram A B}

/-- The point of a leg at some height. -/
theorem exists_leg_point (r i : ℕ) (e top : Bool) (z o t : ℝ) : ∃ p : Space, p 1 = 0 ∧
    p 0 = footPlace i e + o * spread (outward top * (p 2 - z - rowLift r i)) ∧
      (p 2 - (z - 1)) / 2 = t :=
  ⟨!₂[footPlace i e + o * spread (outward top * (z - 1 + 2 * t - z - rowLift r i)), 0,
    z - 1 + 2 * t], rfl, rfl, by
      show (z - 1 + 2 * t - (z - 1)) / 2 = t
      ring⟩

/-- The legs of a row run all the way. -/
theorem FollowsRow.exists_mem_figure (h : FollowsRow P r m k z)
    (hT : T.figure = slabFigure (z - 1) 2 P X F) (hi : i < r + m) {j : ℕ}
    (hj : j < legNumber r k i top) {t : ℝ} (ht : t ∈ (rowColumn r i e).legTimes top
      (toUnitInterval (footPlace i e + legPlace (legNumber r k i top) e j))) :
    ∃ z' ∈ T.figure.1, z'.1 = (rowColumn r i e).leg top
      (toUnitInterval (footPlace i e + legPlace (legNumber r k i top) e j)) t := by
  have ho := abs_legPlace_lt e hj
  obtain ⟨p, h1, h0, rfl⟩ := exists_leg_point r i e top z (legPlace (legNumber r k i top) e j) t
  obtain ⟨hz, h3, h2⟩ := (mem_legTimes_rowColumn h1 h0).1 ht
  have h4 : |p 0 - footPlace i e| < 3 / 8 := by
    rw [h0, add_sub_cancel_left, abs_mul, abs_of_pos (spread_pos h3)]
    nlinarith [abs_nonneg (legPlace (legNumber r k i top) e j),
      spread_le_one (outward top * (p 2 - z - rowLift r i)), spread_pos h3]
  obtain ⟨τ, ν, hp⟩ := h.exists_point p ((mem_rowLegs_iff hz).2
    ⟨i, hi, e, top, j, hj, h1, h3, h0⟩) ((notMem_rowFeet_iff hi h4).2 h2)
  rw [hT]
  refine ⟨_, ⟨p, τ, ν, hp, ?_, 1, one_pos, 1, one_pos, 0, rfl⟩, (leg_rowColumn h1 h0).symm⟩
  rw [abs_le] at hz
  constructor <;> linarith

/-- The ribbons of the picture of a row of feet follow the legs of their columns. -/
theorem FollowsRow.isRow (h : FollowsRow P r m k z) (hT : T.figure = slabFigure (z - 1) 2 P X F)
    (hF : ∀ x, (x ∈ F ∧ ∃ q ∈ unitSquare, x.1 q 2 ∈ Icc (z - 1) (z - 1 + 2)) ↔
      ∃ i < r + m, ∃ e, x = (fun q => rowHandle r z i e (couponSquare 1 e q), u i e)) :
    IsRow T (rowList r m u) where
  snd_eq := by
    rw [hT]
    ext w
    constructor
    · rintro ⟨x, hx, hq, rfl⟩
      obtain ⟨i, hi, e, rfl⟩ := (hF x).1 ⟨hx, hq⟩
      refine ⟨_, mem_rowList_iff.2 ⟨i, hi, e, rfl⟩, ?_⟩
      simp only [toSlab_couponSquare]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, e, rfl⟩ := mem_rowList_iff.1 hx
      obtain ⟨h1, h2⟩ := (hF _).2 ⟨i, hi, e, rfl⟩
      refine ⟨_, h1, h2, ?_⟩
      simp only [toSlab_couponSquare]
  exists_leg z' hz := by
    rw [hT] at hz
    obtain ⟨p, τ, ν, hp, hpz, c, hc, b, hb, a, rfl⟩ := hz
    have hz1 : |p 2 - z| ≤ 1 := abs_le.2 ⟨by linarith [hpz.1], by linarith [hpz.2]⟩
    obtain ⟨h1, h2, x, y, hy, rfl⟩ := h.of_point p τ ν hp hz1
    obtain ⟨i, hi, e, top, j, hj, h3, h4, h5⟩ := (mem_rowLegs_iff hz1).1 h1
    have ho := abs_lt.1 (abs_legPlace_lt e hj)
    refine ⟨_, mem_rowList_iff.2 ⟨i, hi, e, rfl⟩, top, _, ⟨_, ⟨?_, ?_⟩, rfl⟩,
      (mem_legTimes_rowColumn h3 h5).2 ⟨hz1, h4, h2 _ (mem_rowFeet_iff.2 ⟨i, hi, rfl⟩) e⟩,
      (leg_rowColumn h3 h5).symm, fun t ht => h.exists_mem_figure hT hi hj ht,
      exists_framing_eq _ _ h3 x hy hb hc.ne' a⟩
    all_goals
      simp only [rowColumn]
      linarith

/-- A centred boundary with `n` points of a colour that is its own dual. -/
theorem evalObj_eq_replicate {Q : Boundary C} (hQ : Q.IsCentred) (hX : Xᘁ = X)
    (hcol : ∀ a ∈ Q.pts, a.2.2.1 = X) {n : ℕ} {f : ℕ → ℝ} (hf : Function.Injective f)
    (h : ∀ y, (∃ a ∈ Q.pts, a.1.2 = y) ↔ ∃ j < n, f j = y) :
    Q.evalObj = tensorList (List.replicate n X) := by
  classical
  have h1 : Q.pointList.Nodup := Q.pairwise_pointList.imp fun {a b} h =>
    show a ≠ b from fun e => Boundary.Before.irrefl a (e ▸ h)
  have h2 : {a | a ∈ Q.pointList} = Q.pts := ext fun a => Q.mem_pointList
  have h3 : (fun a => a.1.2) '' Q.pts = f '' Iio n := ext fun y => h y
  have h4 : InjOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool => a.1.2) Q.pts := fun a ha b hb e =>
    Q.position_injective a ha b hb (Prod.ext ((hQ a ha).1.trans (hQ b hb).1.symm) e)
  have hl : Q.pointList.length = n := by
    rw [← List.toFinset_card_of_nodup h1, ← ncard_coe_finset, List.coe_toFinset, h2,
      ← h4.ncard_image, h3, ncard_image_of_injective _ hf, ← Finset.coe_range,
      ncard_coe_finset, Finset.card_range]
  rw [Boundary.evalObj, ← hl]
  congr 1
  refine List.eq_replicate_iff.2 ⟨List.length_map _, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  rw [Boundary.ptObj, hcol a (Q.mem_pointList.1 ha)]
  split_ifs
  · rfl
  · exact hX

/-- The ends of the legs of a foot, at the bottom or at the top of the slab. -/
theorem FollowsRow.evalObj_part (h : FollowsRow P r m k z)
    (hT : T.figure = slabFigure (z - 1) 2 P X F)
    (hF : ∀ x, (x ∈ F ∧ ∃ q ∈ unitSquare, x.1 q 2 ∈ Icc (z - 1) (z - 1 + 2)) ↔
      ∃ i < r + m, ∃ e, x = (fun q => rowHandle r z i e (couponSquare 1 e q), u i e))
    (hX : Xᘁ = X) (hA : A.IsCentred) (hB : B.IsCentred) (hi : i < r + m) (e top : Bool) :
    (KirbyStack.part (if top then B else A) (rowColumn r i e).strip).evalObj =
      tensorList (List.replicate (legNumber r k i top) X) := by
  have hrow := h.isRow hT hF
  have hstrip : ∀ {j}, j < legNumber r k i top → toUnitInterval (footPlace i e +
      legPlace (legNumber r k i top) e j) ∈ (rowColumn r i e).strip := fun {j} hj => by
    have ho := abs_lt.1 (abs_legPlace_lt e hj)
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    all_goals
      simp only [rowColumn]
      linarith
  refine evalObj_eq_replicate (f := fun j => toUnitInterval (footPlace i e +
    legPlace (legNumber r k i top) e j)) (KirbyStack.isCentred_part ?_ _) hX (fun a ha => ?_)
    (fun j j' hj => legPlace_injective (add_left_cancel (toUnitInterval_injective hj)))
    fun y => ⟨?_, ?_⟩
  · cases top
    exacts [hA, hB]
  · obtain ⟨z', hz', -, -, e1⟩ := IsRow.exists_mem_figure_of_mem_pts T top ha.1
    rw [← e1]
    rw [hT] at hz'
    obtain ⟨p, τ, ν, -, -, c, -, b, -, a, rfl⟩ := hz'
    rfl
  · rintro ⟨a, ⟨ha, has⟩, rfl⟩
    obtain ⟨z', hz', e1, -, -⟩ := IsRow.exists_mem_figure_of_mem_pts T top ha
    rw [hT] at hz'
    obtain ⟨p, τ, ν, hp, hpz, c, hc, b, hb, d, rfl⟩ := hz'
    have hz1 : |p 2 - z| ≤ 1 := abs_le.2 ⟨by linarith [hpz.1], by linarith [hpz.2]⟩
    obtain ⟨i', hi', e', top', j, hj, h1, h2, h3⟩ :=
      (mem_rowLegs_iff hz1).1 (h.of_point p τ ν hp hz1).1
    have e2 : toUnitInterval (p 0) = a.1.2 := congrArg (fun q => q.2.1) e1
    have e3 : (p 2 - (z - 1)) / 2 = level top := congrArg (fun q => q.2.2) e1
    have hl := rowLift_mem r i'
    obtain ⟨rfl, h4⟩ : top' = top ∧ 3 / 8 ≤ outward top' * (p 2 - z - rowLift r i') := by
      cases top <;> cases top' <;>
        simp only [level, outward, if_true, Bool.false_eq_true, if_false] at e3 h2 ⊢
      · exact ⟨trivial, by linarith [hl.1]⟩
      · linarith [hl.1]
      · linarith [hl.2]
      · exact ⟨trivial, by linarith [hl.2]⟩
    rw [spread_of_ge h4, mul_one] at h3
    have h5 := (Column.mem_strip_iff.1 has).2
    rw [← e2, ofUnitInterval_toUnitInterval, h3] at h5
    obtain ⟨rfl, rfl⟩ := eq_of_abs_footPlace_sub_lt (i := i) (e := e) (i' := i') (e' := e') <| by
      have h6 := abs_lt.1 h5
      have h7 := abs_lt.1 (abs_legPlace_lt e' hj)
      simp only [rowColumn] at h6
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨j, hj, by rw [← h3, e2]⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨a, ha, e1⟩ := IsRow.exists_mem_pts (x := (rowColumn r i e, u i e)) (top := top)
      (hstrip hj) fun t ht => h.exists_mem_figure hT hi hj ht
    exact ⟨a, ⟨ha, by rw [e1]; exact hstrip hj⟩, e1⟩

variable [IsStrict C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance] arrowMonoid

/-- **The value of the picture of a row of feet** is the row of their coupons. -/
theorem FollowsRow.arrow_presentedVal_eq (h : FollowsRow P r m k z)
    (hT : T.figure = slabFigure (z - 1) 2 P X F)
    (hF : ∀ x, (x ∈ F ∧ ∃ q ∈ unitSquare, x.1 q 2 ∈ Icc (z - 1) (z - 1 + 2)) ↔
      ∃ i < r + m, ∃ e, x = (fun q => rowHandle r z i e (couponSquare 1 e q), u i e))
    (hX : Xᘁ = X) (hu : ∀ i < r + m, ∀ e,
      (u i e).left = tensorList (List.replicate (legNumber r k i false) X) ∧
      (u i e).right = tensorList (List.replicate (legNumber r k i true) X))
    (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred) (hB : B.IsCentred) :
    Arrow.mk (T.presentedVal hθ hA hB) =
      ((List.range (r + m)).map fun i => u i false * u i true).prod := by
  rw [(h.isRow hT hF).arrow_presentedVal_eq hθ (X := X) (fun z' hz' => ?_)
    (pairwise_rowList r m u) hA hB fun x hx => ?_]
  · rw [rowList]
    induction List.range (r + m) with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
      simp
  · rw [hT] at hz'
    obtain ⟨p, τ, ν, -, -, c, -, b, -, d, rfl⟩ := hz'
    rfl
  · obtain ⟨i, hi, e, rfl⟩ := mem_rowList_iff.1 hx
    rw [(hu i hi e).1, (hu i hi e).2]
    exact ⟨(h.evalObj_part hT hF hX hA hB hi e false).symm,
      (h.evalObj_part hT hF hX hA hB hi e true).symm⟩

end FurtherNotions.RelativeHandlebody

end
