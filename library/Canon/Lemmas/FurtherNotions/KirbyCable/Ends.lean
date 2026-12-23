/-
The ends of the boxes along a ribbon.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.Cabling
import Canon.Lemmas.FurtherNotions.KirbyValue.LegObjects
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitLeg

/-!
# The ends of long boxes
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

/-- The part of the unit cube near its bottom, for `e = false`, or near its top. -/
def endPart (e : Bool) : Set (ℝ × ℝ × ℝ) :=
  {q | q ∈ Icc 0 1 ∧ outward (!e) * (q.2.2 - level e) ≤ 1 / 3}

/-- The end `e` of a box along a ribbon in the coordinates of one side of a coupon, where the legs
are vertical and the coupon lies below them for `up = true` and above them for `up = false`.  The
ribbon runs over the place `3 / 4` of the box and over the place `y` at the coupon. -/
def endMap (e up : Bool) (y η ε : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + ε * (q.1 - 1 / 2), y + outward (xor e up) * (η * (q.2.1 - 3 / 4)),
    level (!up) + outward up * (1 / 6 + 5 / 2 * (outward (!e) * (q.2.2 - level e))))

/-- The strip of the coupon near the end of the box. -/
def endStrip (d : Bool) (y η : ℝ) : ℝ × ℝ :=
  if d then (y - 5 / 8 * η, y + 1 / 8 * η) else (y - 1 / 8 * η, y + 5 / 8 * η)

/-- The places of the end of the box. -/
def endRange (d : Bool) (y η : ℝ) : Set ℝ :=
  if d then Icc (y - 3 / 4 * η) (y + 1 / 4 * η) else Icc (y - 1 / 4 * η) (y + 3 / 4 * η)

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ} {ι : Type*}

/-- The legs on one side of a coupon: other legs `R`, and the ribbons of the boxes. -/
structure IsSide (up : Bool) (e : ι → Bool) (y η : ι → ℝ) (P Q : Boundary (KirbyFeet N)) :
    Prop where
  width_pos : ∀ i, 0 < η i
  range_subset : ∀ i, endRange (xor (e i) up) (y i) (η i) ⊆ Ioo 0 1
  disjoint : Pairwise fun i j => Disjoint (endRange (xor (e i) up) (y i) (η i))
    (endRange (xor (e j) up) (y j) (η j))
  exists_rest : ∃ R : Set ((ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool),
    (∀ a ∈ R, ∀ i, a.1.2 ∉ endRange (xor (e i) up) (y i) (η i)) ∧
    P.pts = R ∪ ⋃ i, {((1 / 2, y i), (1, 0), KirbyPlug.strands 2, xor (e i) up)} ∧
    Q.pts = R ∪ ⋃ i, {((1 / 2, y i), (1, 0), KirbyPlug.strands 1, xor (e i) up),
      ((1 / 2, y i - outward (xor (e i) up) * (η i / 2)), (1, 0), KirbyPlug.strands 1,
        !xor (e i) up)}

/-- The height of a point over the face of the coupon. -/
def rise (up : Bool) (h : ℝ) : ℝ :=
  outward up * (h - level (!up))

/-- A piece of a vertical ribbon consists of the points at the place `y` over the heights in `J`,
with a vertical direction, a framing that points forwards and the colour `X`. -/
theorem mem_lineFigure_iff {C : Type*} [Category* C] {y : ℝ} {X : C} {b : Bool} {J : Set ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (lineFigure y X b J).1 ↔ ∃ h ∈ J, ∃ x > (0 : ℝ), ∃ r > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, y, h), (0, 0, x * outward b), (r, 0, w), X) := by
  have hd : ∀ h : ℝ, deriv (fun z : ℝ => ((1 / 2 : ℝ), y, z)) h = (0, 0, 1) := fun h =>
    ((hasDerivAt_const h (1 / 2 : ℝ)).prodMk
      ((hasDerivAt_const h y).prodMk (hasDerivAt_id h))).deriv
  simp only [lineFigure, curveFigureOn, mem_ofPred_eq, hd, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]

/-- The end of a box maps vertical ribbons to vertical ribbons. -/
theorem map_lineFigure_endMap {C : Type*} [Category* C] {e up : Bool} {y η ε : ℝ} (hε : 0 < ε)
    (p : ℝ) (X : C) (b : Bool) (J : Set ℝ) :
    (lineFigure p X b J).map (endMap e up y η ε) =
      lineFigure (y + outward (xor e up) * (η * (p - 3 / 4))) X (b == xor e up)
        ((fun h => level (!up) + outward up * (1 / 6 + 5 / 2 * (outward (!e) * (h - level e)))) ''
          J) := by
  have hd : ∀ q v : ℝ × ℝ × ℝ, fderiv ℝ (endMap e up y η ε) q v = (ε * v.1,
      outward (xor e up) * (η * v.2.1), outward up * (5 / 2 * (outward (!e) * v.2.2))) := by
    intro q v
    have h : HasFDerivAt (endMap e up y η ε)
        ((ε • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((outward (xor e up) • η • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (outward up • (5 / 2 : ℝ) • outward (!e) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q := by
      refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ ?_)
      · exact ((hasFDerivAt_fst.sub_const _).const_smul ε).const_add _
      · exact (((hasFDerivAt_fst.comp q hasFDerivAt_snd).sub_const _).const_smul η
          |>.const_smul (outward (xor e up))).const_add _
      · exact ((((((hasFDerivAt_snd.comp q hasFDerivAt_snd).sub_const _).const_smul
          (outward (!e))).const_smul (5 / 2 : ℝ)).const_add _).const_smul (outward up)).const_add _
    rw [h.fderiv]
    rfl
  have hs : outward up * (5 / 2 * (outward (!e) * outward b)) =
      5 / 2 * outward (b == xor e up) := by
    cases e <;> cases up <;> cases b <;> norm_num [outward]
  refine Prod.ext (Set.ext fun z => ?_) (image_empty _)
  rw [mem_lineFigure_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hh, x, hx, r, hr, w, rfl⟩ := mem_lineFigure_iff.1 hz
    refine ⟨_, mem_image_of_mem _ hh, 5 / 2 * x, by positivity, ε * r, by positivity,
      outward up * (5 / 2 * (outward (!e) * w)), ?_⟩
    simp only [hd, endMap, Prod.mk.injEq, and_true, mul_zero, true_and]
    refine ⟨by ring, by linear_combination x * hs⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, x, hx, r, hr, w, rfl⟩
    have hq : outward up * outward up = 1 ∧ outward (!e) * outward (!e) = 1 := by
      constructor
      · cases up <;> norm_num [outward]
      · cases e <;> norm_num [outward]
    refine ⟨_, mem_lineFigure_iff.2 ⟨h, hh, 2 / 5 * x, by positivity, r / ε, by positivity,
      2 / 5 * (outward up * (outward (!e) * w)), rfl⟩, ?_⟩
    simp only [hd, endMap, Prod.mk.injEq, and_true, mul_zero, true_and]
    refine ⟨by ring, by linear_combination (2 / 5 * x) * hs, by field_simp, ?_⟩
    linear_combination w * outward (!e) ^ 2 * hq.1 + w * hq.2

/-- The heights over the face of the coupon of a piece of the end of a box. -/
theorem image_endHeight (e up : Bool) (l r : ℝ) :
    (fun h => level (!up) + outward up * (1 / 6 + 5 / 2 * (outward (!e) * (h - level e)))) ''
        (if e then Icc (1 - r) (1 - l) else Icc l r) =
      {h | rise up h ∈ Icc (1 / 6 + 5 / 2 * l) (1 / 6 + 5 / 2 * r)} := by
  ext h
  constructor
  · rintro ⟨q, hq, rfl⟩
    cases e <;> cases up <;>
      simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true, mem_ofPred_eq, mem_Icc] at hq ⊢ <;>
      constructor <;> linarith [hq.1, hq.2]
  · intro hh
    refine ⟨level e + outward (!e) * (2 / 5 * (rise up h - 1 / 6)), ?_, ?_⟩ <;>
    cases e <;> cases up <;>
      simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true, mem_ofPred_eq, mem_Icc] at hh ⊢
    any_goals constructor <;> linarith [hh.1, hh.2]
    all_goals ring

/-- Where the end of a box lies. -/
theorem mem_image_endPart_iff {e up : Bool} {y η ε : ℝ} (hη : 0 < η) {p h : ℝ} :
    ((1 / 2 : ℝ), p, h) ∈ endMap e up y η ε '' endPart e ↔
      p ∈ endRange (xor e up) y η ∧ rise up h ∈ Icc (1 / 6) 1 := by
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [endMap, Prod.mk.injEq] at h4
    obtain ⟨-, rfl, rfl⟩ := h4
    have hb : 0 ≤ b ∧ b ≤ 1 := ⟨h1.2.1, h2.2.1⟩
    have hc : 0 ≤ c ∧ c ≤ 1 := ⟨h1.2.2, h2.2.2⟩
    constructor
    · cases h : xor e up <;>
        simp only [endRange, outward, if_true, if_false, Bool.false_eq_true, mem_Icc] <;>
        constructor <;> nlinarith
    · cases e <;> cases up <;>
        simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
          Bool.false_eq_true, mem_Icc] at h3 ⊢ <;>
        constructor <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ : ∃ t, p = y + η * t := ⟨(p - y) / η, by field_simp; ring⟩
    refine ⟨(1 / 2, 3 / 4 + outward (xor e up) * t,
      level e + outward (!e) * (2 / 5 * (rise up h - 1 / 6))), ⟨?_, ?_⟩, ?_⟩
    · have ht : 0 ≤ 3 / 4 + outward (xor e up) * t ∧ 3 / 4 + outward (xor e up) * t ≤ 1 := by
        cases h : xor e up <;>
          simp only [h, endRange, outward, if_true, if_false, Bool.false_eq_true,
            mem_Icc] at h1 ⊢ <;>
          constructor <;> nlinarith [h1.1, h1.2]
      have hh : 0 ≤ level e + outward (!e) * (2 / 5 * (rise up h - 1 / 6)) ∧
          level e + outward (!e) * (2 / 5 * (rise up h - 1 / 6)) ≤ 1 := by
        cases e <;>
          simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
            Bool.false_eq_true] <;>
          constructor <;> linarith [h2.1, h2.2]
      exact ⟨⟨by norm_num, ht.1, hh.1⟩, ⟨by norm_num, ht.2, hh.2⟩⟩
    · cases e <;>
        simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
          Bool.false_eq_true] <;> linarith [h2.2]
    · simp only [endMap, Prod.mk.injEq]
      refine ⟨by ring, ?_, ?_⟩
      · cases xor e up <;> simp only [outward, if_true, if_false, Bool.false_eq_true] <;> ring
      · cases e <;> cases up <;>
          simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
            Bool.false_eq_true] <;> ring

/-- The height over the face of the coupon lies in the unit interval exactly if the height in the
cube does. -/
theorem rise_mem_Icc_iff {up : Bool} {h : ℝ} : rise up h ∈ Icc (0 : ℝ) 1 ↔ h ∈ Icc (0 : ℝ) 1 := by
  cases up <;>
    simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true, mem_Icc] <;>
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The places of the ribbons and the strip of the coupon. -/
theorem mem_endStrip {d : Bool} {y η : ℝ} (hη : 0 < η) :
    y ∈ Ioo (endStrip d y η).1 (endStrip d y η).2 ∧
      y - outward d * (η / 2) ∈ Ioo (endStrip d y η).1 (endStrip d y η).2 := by
  cases d <;> simp only [endStrip, outward, if_true, if_false, Bool.false_eq_true, mem_Ioo] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The strip of the coupon lies in the range of the end of the box. -/
theorem endStrip_subset {d : Bool} {y η : ℝ} (hη : 0 < η) :
    Ioo (endStrip d y η).1 (endStrip d y η).2 ⊆ endRange d y η := by
  rintro p ⟨h1, h2⟩
  cases d <;>
    simp only [endStrip, endRange, if_true, if_false, Bool.false_eq_true, mem_Icc] at h1 h2 ⊢ <;>
    constructor <;> linarith

/-- The strands at the coupons on one side. -/
theorem IsSide.evalObj_eq {up : Bool} {e : ι → Bool} {y η : ι → ℝ} {P Q : Boundary (KirbyFeet N)}
    (h : IsSide up e y η P Q) (i : ι) :
    (KirbyStack.part P (Ioo (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2)).evalObj = KirbyPlug.strands 2 ∧
      (KirbyStack.part Q (Ioo (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2)).evalObj = KirbyPlug.strands 2 := by
  obtain ⟨R, hR, hP, hQ⟩ := h.exists_rest
  have hη := h.width_pos
  have hne : ∀ {j}, ∀ p ∈ Ioo (endStrip (xor (e i) up) (y i) (η i)).1
      (endStrip (xor (e i) up) (y i) (η i)).2, p ∈ Ioo (endStrip (xor (e j) up) (y j) (η j)).1
      (endStrip (xor (e j) up) (y j) (η j)).2 → i = j := fun {j} p h1 h2 => by
    by_contra h3
    exact (h.disjoint h3).ne_of_mem (endStrip_subset (hη i) h1) (endStrip_subset (hη j) h2) rfl
  obtain ⟨h1, h2⟩ := mem_endStrip (d := xor (e i) up) (y := y i) (hη i)
  constructor
  · have h3 : (KirbyStack.part P (Ioo (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2)).pts =
        {((1 / 2, y i), (1, 0), KirbyPlug.strands 2, xor (e i) up)} := by
      ext a
      constructor
      · rintro ⟨ha, ha'⟩
        obtain ha | ha := hP.le ha
        · exact absurd (endStrip_subset (hη i) ha') (hR a ha i)
        · obtain ⟨j, rfl⟩ := mem_iUnion.1 ha
          obtain rfl := hne _ ha' (mem_endStrip (hη j)).1
          rfl
      · rintro rfl
        exact ⟨hP.ge (Or.inr (mem_iUnion.2 ⟨i, rfl⟩)), h1⟩
    rw [Boundary.evalObj_of_pts_eq_singleton' h3]
    exact ite_self _
  · have h3 : (KirbyStack.part Q (Ioo (endStrip (xor (e i) up) (y i) (η i)).1
        (endStrip (xor (e i) up) (y i) (η i)).2)).pts =
        (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
          {(y i, xor (e i) up), (y i - outward (xor (e i) up) * (η i / 2), !xor (e i) up)} := by
      rw [image_pair]
      ext a
      constructor
      · rintro ⟨ha, ha'⟩
        obtain ha | ha := hQ.le ha
        · exact absurd (endStrip_subset (hη i) ha') (hR a ha i)
        · obtain ⟨j, hj⟩ := mem_iUnion.1 ha
          obtain rfl : i = j := by
            obtain rfl | rfl := hj
            exacts [hne _ ha' (mem_endStrip (hη j)).1, hne _ ha' (mem_endStrip (hη j)).2]
          exact hj
      · intro ha
        refine ⟨hQ.ge (Or.inr (mem_iUnion.2 ⟨i, ha⟩)), ?_⟩
        obtain rfl | rfl := ha
        exacts [h1, h2]
    rw [RelativeHandlebody.evalObj_eq_strands h3, ncard_pair]
    intro h4
    have h5 := (Prod.mk.inj h4).2
    cases h6 : xor (e i) up <;> simp [h6] at h5

/-- The coupon at the end of the box becomes, in the coordinates of the side, the upright rectangle
over the strip between the heights `1 / 3` and `2 / 3`. -/
theorem endMap_comp_couponBox (e up : Bool) (y η ε : ℝ) :
    endMap e up y η ε ∘ couponBox (xor e up) (1 / 8, 7 / 8)
        (if e then (4 / 5, 14 / 15) else (1 / 15, 1 / 5)) =
      unitSquare.domRestrict fun q => ((1 / 2 : ℝ), (endStrip (xor e up) y η).1 +
        q.1 * ((endStrip (xor e up) y η).2 - (endStrip (xor e up) y η).1),
        1 / 3 + q.2 * (2 / 3 - 1 / 3)) := by
  funext q
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> cases e <;> cases up <;>
    simp only [endMap, couponBox, endStrip, outward, level, Function.comp_apply,
      Set.domRestrict_apply, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true, Bool.xor_false, Bool.xor_true] <;> ring

variable (N) in
/-- The end of a box at a coupon. -/
theorem map_armEnd (e up : Bool) (y η : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (armEnd N e (xor e up)).map (endMap e up y η ε) =
      lineFigure y (KirbyPlug.strands 2) (xor e up) {h | rise up h ∈ Icc (1 / 6) (1 / 3)} ⊔
        (lineFigure (y - outward (xor e up) * (η / 2)) (KirbyPlug.strands 1) (!xor e up)
            {h | rise up h ∈ Icc (2 / 3) 1} ⊔
          lineFigure y (KirbyPlug.strands 1) (xor e up) {h | rise up h ∈ Icc (2 / 3) 1}) ⊔
        (∅, {(unitSquare.domRestrict fun q => ((1 / 2 : ℝ), (endStrip (xor e up) y η).1 +
          q.1 * ((endStrip (xor e up) y η).2 - (endStrip (xor e up) y η).1),
          1 / 3 + q.2 * (2 / 3 - 1 / 3)), Arrow.mk (𝟙 (KirbyPlug.strands 2 : KirbyFeet N)))}) := by
  have h1 := image_endHeight e up 0 (1 / 15)
  have h2 := image_endHeight e up (1 / 5) (1 / 3)
  have e1 : y + outward (xor e up) * (η * (3 / 4 - 3 / 4)) = y := by ring
  have e2 : y + outward (xor e up) * (η * (1 / 4 - 3 / 4)) =
      y - outward (xor e up) * (η / 2) := by ring
  have e3 : ∀ f : Fin 2 → Figure (KirbyFeet N), ⨆ i, f i = f 0 ⊔ f 1 := fun f =>
    le_antisymm (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))
      (sup_le (le_iSup f 0) (le_iSup f 1))
  rw [show (1 : ℝ) - 1 / 15 = 14 / 15 by norm_num, sub_zero,
    show (1 / 6 + 5 / 2 * 0 : ℝ) = 1 / 6 by norm_num,
    show (1 / 6 + 5 / 2 * (1 / 15) : ℝ) = 1 / 3 by norm_num] at h1
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num,
    show (1 / 6 + 5 / 2 * (1 / 5) : ℝ) = 2 / 3 by norm_num,
    show (1 / 6 + 5 / 2 * (1 / 3) : ℝ) = 1 by norm_num] at h2
  rw [armEnd, Figure.map_sup, Figure.map_sup, map_lineFigure_endMap hε, e1, h1, Figure.map_iSup, e3,
    map_lineFigure_endMap hε, map_lineFigure_endMap hε, h2, ← endMap_comp_couponBox e up y η ε]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e1, e2, Bool.true_beq, Bool.false_beq]
  congr 1
  exact Prod.ext (image_empty _) image_singleton

/-- The ribbons of a row of split legs. -/
theorem mem_split_iff {up : Bool} {P Q : Boundary (KirbyFeet N)} (hP : P.IsCentred)
    (hQ : Q.IsCentred) {L : List (ℝ × ℝ)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × KirbyFeet N} :
    z ∈ (if up then splitFigure P Q L (1 / 3) (2 / 3) else splitFigure Q P L (1 / 3) (2 / 3)).1 ↔
      ∃ s : Bool, ∃ a ∈ (if s then Q else P).pts, z ∈ (lineFigure a.1.2 a.2.2.1 a.2.2.2
        {h | h ∈ Icc (0 : ℝ) 1 ∧ ((∃ x ∈ L, a.1.2 ∈ Ioo x.1 x.2) →
          if s then 2 / 3 ≤ rise up h else rise up h ≤ 1 / 3)}).1 := by
  have key : ∀ (A : Boundary (KirbyFeet N)), A.IsCentred → ∀ {J J' : Set ℝ}, J = J' → ∀ a ∈ A.pts,
      ((∃ h ∈ J, ∃ x > (0 : ℝ), ∃ r > (0 : ℝ), ∃ w : ℝ, z = ((a.1.1, a.1.2, h),
        (0, 0, x * outward a.2.2.2), (r * a.2.1.1, r * a.2.1.2, w), a.2.2.1)) ↔
      z ∈ (lineFigure a.1.2 a.2.2.1 a.2.2.2 J').1) := by
    rintro A hA J _ rfl a ha
    obtain ⟨h1, h2⟩ := hA a ha
    rw [mem_lineFigure_iff, h1, h2]
    simp
  have hc : ∀ s : Bool, (if s then Q else P).IsCentred := fun s => by cases s <;> assumption
  cases up
  · rw [Bool.involutive_not.surjective.exists]
    refine exists_congr fun s => exists_congr fun a => ?_
    have h1 : (if s then P else Q) = if !s then Q else P := by cases s <;> rfl
    simp only [h1]
    refine and_congr_right fun ha => key _ (hc _) (Set.ext fun h => ?_) a ha
    refine and_congr_right fun _ => imp_congr_right fun _ => ?_
    cases s <;>
      simp only [rise, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true] <;>
      constructor <;> intro h' <;> linarith
  · refine exists_congr fun s => exists_congr fun a => and_congr_right fun ha =>
      key _ (hc s) ?_ a ha
    simp [splitTimes, rise, outward, level]

/-- **Split legs are the ends of boxes.** -/
theorem IsSide.splitFigure_eq {up : Bool} {e : ι → Bool} {y η : ι → ℝ}
    {P Q : Boundary (KirbyFeet N)} (h : IsSide up e y η P Q) (hP : P.IsCentred) (hQ : Q.IsCentred)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {L : List (ℝ × ℝ)}
    (hL : ∀ x, x ∈ L ↔ ∃ i, x = endStrip (xor (e i) up) (y i) (η i)) :
    (if up then splitFigure P Q L (1 / 3) (2 / 3) else splitFigure Q P L (1 / 3) (2 / 3)) =
      outside (⋃ i, endMap (e i) up (y i) (η i) ε '' endPart (e i)) P.cylinder ⊔
        ⨆ i, (armEnd N (e i) (xor (e i) up)).map (endMap (e i) up (y i) (η i) ε) := by
  obtain ⟨R, hR, hPp, hQp⟩ := h.exists_rest
  have hη := h.width_pos
  have hx : ∀ i, endStrip (xor (e i) up) (y i) (η i) ∈ L := fun i => (hL _).2 ⟨i, rfl⟩
  have hstrip : ∀ {p : ℝ}, (∃ x ∈ L, p ∈ Ioo x.1 x.2) →
      ∃ i, p ∈ endRange (xor (e i) up) (y i) (η i) := by
    rintro p ⟨x, hxL, hp⟩
    obtain ⟨i, rfl⟩ := (hL x).1 hxL
    exact ⟨i, endStrip_subset (hη i) hp⟩
  have hcyl : ∀ {z}, z ∈ P.cylinder.1 ↔
      ∃ a ∈ P.pts, z ∈ (lineFigure a.1.2 a.2.2.1 a.2.2.2 (Icc 0 1)).1 := fun {z} => by
    refine exists_congr fun a => and_congr_right fun ha => ?_
    obtain ⟨h1, h2⟩ := hP a ha
    rw [mem_lineFigure_iff, h1, h2]
    simp
  have hJ : ∀ {p : ℝ} {X : KirbyFeet N} {b : Bool} {J : Set ℝ} {z}, z ∈ (lineFigure p X b J).1 ↔
      z ∈ (lineFigure p X b univ).1 ∧ z.1.2.2 ∈ J := by
    intro p X b J z
    simp only [mem_lineFigure_iff]
    constructor
    · rintro ⟨h, hh, x, hx, r, hr, w, rfl⟩
      exact ⟨⟨h, mem_univ _, x, hx, r, hr, w, rfl⟩, hh⟩
    · rintro ⟨⟨h, -, x, hx, r, hr, w, rfl⟩, hh⟩
      exact ⟨h, hh, x, hx, r, hr, w, rfl⟩
  have himage : ∀ {p : ℝ} {X : KirbyFeet N} {b : Bool} {J : Set ℝ} {z},
      z ∈ (lineFigure p X b J).1 → ∀ i, z.1 ∈ endMap (e i) up (y i) (η i) ε '' endPart (e i) ↔
        p ∈ endRange (xor (e i) up) (y i) (η i) ∧ rise up z.1.2.2 ∈ Icc (1 / 6) 1 := by
    intro p X b J z hz i
    obtain ⟨h, hh, x, hx, r, hr, w, rfl⟩ := mem_lineFigure_iff.1 hz
    exact mem_image_endPart_iff (hη i)
  simp only [map_armEnd N _ up _ _ hε.1]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · rw [mem_split_iff hP hQ]
    simp only [outside, Prod.fst_sup, Prod.fst_iSup, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion, mem_ofPred_eq, union_empty, hcyl]
    constructor
    · have hrest : ∀ a ∈ R, ∀ {J}, J ⊆ Icc 0 1 →
          z ∈ (lineFigure a.1.2 a.2.2.1 a.2.2.2 J).1 →
          (∃ a ∈ P.pts, z ∈ (lineFigure a.1.2 a.2.2.1 a.2.2.2 (Icc 0 1)).1) ∧
            ¬∃ i, z.1 ∈ endMap (e i) up (y i) (η i) ε '' endPart (e i) := by
        intro a ha J hJ' hz
        refine ⟨⟨a, hPp.ge (Or.inl ha), hJ.2 ⟨(hJ.1 hz).1, hJ' (hJ.1 hz).2⟩⟩, ?_⟩
        rintro ⟨i, hi⟩
        exact hR a ha i ((himage hz i).1 hi).1
      rintro ⟨_ | _, a, ha, hz⟩
      · obtain ha | ha := hPp.le ha
        · exact Or.inl (hrest a ha (fun _ h => h.1) hz)
        · obtain ⟨i, rfl⟩ := mem_iUnion.1 ha
          obtain ⟨h1, h2, h3⟩ := hJ.1 hz
          have h4 := h3 ⟨_, hx i, (mem_endStrip (hη i)).1⟩
          by_cases h5 : 1 / 6 ≤ rise up z.1.2.2
          · exact Or.inr ⟨i, Or.inl (hJ.2 ⟨h1, h5, h4⟩)⟩
          · refine Or.inl ⟨⟨_, hPp.ge (Or.inr ha), hJ.2 ⟨h1, h2⟩⟩, ?_⟩
            rintro ⟨j, hj⟩
            exact h5 ((himage hz j).1 hj).2.1
      · obtain ha | ha := hQp.le ha
        · exact Or.inl (hrest a ha (fun _ h => h.1) hz)
        · obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 ha
          · obtain ⟨h1, h2, h3⟩ := hJ.1 hz
            exact Or.inr ⟨i, Or.inr (Or.inr (hJ.2 ⟨h1, h3 ⟨_, hx i, (mem_endStrip (hη i)).1⟩,
              (rise_mem_Icc_iff.2 h2).2⟩))⟩
          · obtain ⟨h1, h2, h3⟩ := hJ.1 hz
            exact Or.inr ⟨i, Or.inr (Or.inl (hJ.2 ⟨h1, h3 ⟨_, hx i, (mem_endStrip (hη i)).2⟩,
              (rise_mem_Icc_iff.2 h2).2⟩))⟩
    · rintro (⟨⟨a, ha, hz⟩, hn⟩ | ⟨i, hz | hz | hz⟩)
      · refine ⟨false, a, ha, hJ.2 ⟨(hJ.1 hz).1, (hJ.1 hz).2, fun h1 => ?_⟩⟩
        obtain ha | ha := hPp.le ha
        · obtain ⟨i, hi⟩ := hstrip h1
          exact absurd hi (hR a ha i)
        · obtain ⟨i, rfl⟩ := mem_iUnion.1 ha
          by_contra h2
          have h3 := (rise_mem_Icc_iff (up := up).2 (hJ.1 hz).2).2
          exact hn ⟨i, (himage hz i).2 ⟨endStrip_subset (hη i) (mem_endStrip (hη i)).1,
            by simp only [Bool.false_eq_true, if_false, not_le] at h2; linarith, h3⟩⟩
      · obtain ⟨h1, h2, h3⟩ := hJ.1 hz
        exact ⟨false, _, hPp.ge (Or.inr (mem_iUnion.2 ⟨i, rfl⟩)), hJ.2 ⟨h1,
          rise_mem_Icc_iff.1 ⟨by linarith, by linarith⟩, fun _ => h3⟩⟩
      · obtain ⟨h1, h2, h3⟩ := hJ.1 hz
        exact ⟨true, _, hQp.ge (Or.inr (mem_iUnion.2 ⟨i, Or.inr rfl⟩)), hJ.2 ⟨h1,
          rise_mem_Icc_iff.1 ⟨by linarith, h3⟩, fun _ => h2⟩⟩
      · obtain ⟨h1, h2, h3⟩ := hJ.1 hz
        exact ⟨true, _, hQp.ge (Or.inr (mem_iUnion.2 ⟨i, Or.inl rfl⟩)), hJ.2 ⟨h1,
          rise_mem_Icc_iff.1 ⟨by linarith, h3⟩, fun _ => h2⟩⟩
  · have h1 : (if up then splitFigure P Q L (1 / 3) (2 / 3)
        else splitFigure Q P L (1 / 3) (2 / 3)).2 = {w | ∃ x ∈ L,
          w = (unitSquare.domRestrict fun q => ((1 / 2 : ℝ), x.1 + q.1 * (x.2 - x.1),
            1 / 3 + q.2 * (2 / 3 - 1 / 3)), Arrow.mk (𝟙 (KirbyPlug.strands 2 : KirbyFeet N)))} := by
      have h2 : ∀ x ∈ L, (KirbyStack.part (if up then P else Q) (Ioo x.1 x.2)).evalObj =
          KirbyPlug.strands 2 := fun x hx => by
        obtain ⟨i, rfl⟩ := (hL x).1 hx
        cases up
        exacts [(h.evalObj_eq i).2, (h.evalObj_eq i).1]
      have h3 : (if up then splitFigure P Q L (1 / 3) (2 / 3)
          else splitFigure Q P L (1 / 3) (2 / 3)).2 = {w | ∃ x ∈ L,
            w = (unitSquare.domRestrict fun q => ((1 / 2 : ℝ), x.1 + q.1 * (x.2 - x.1),
              1 / 3 + q.2 * (2 / 3 - 1 / 3)),
              Arrow.mk (𝟙 (KirbyStack.part (if up then P else Q) (Ioo x.1 x.2)).evalObj))} := by
        cases up <;> rfl
      rw [h3]
      ext w
      refine exists_congr fun x => and_congr_right fun hx => ?_
      rw [h2 x hx]
    rw [h1]
    simp only [outside, Prod.snd_sup, Prod.snd_iSup, sup_eq_union, iSup_eq_iUnion, mem_union,
      mem_iUnion]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := (hL x).1 hx
      exact Or.inr ⟨i, Or.inr rfl⟩
    · rintro (⟨hw, -⟩ | ⟨i, (hw | hw | hw) | rfl⟩)
      exacts [absurd hw (notMem_empty _), absurd hw (notMem_empty _), absurd hw (notMem_empty _),
        absurd hw (notMem_empty _), ⟨_, hx i, rfl⟩]

end FurtherNotions.KirbyCable

end
