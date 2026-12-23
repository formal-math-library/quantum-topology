/-
Rows of feet in the picture of a framed link that runs over 1-handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandingFans
import Canon.Lemmas.FurtherNotions.KirbyPlug.StandardRow
import Canon.Lemmas.FurtherNotions.KirbyStack.LegCount
import Canon.Lemmas.FurtherNotions.KirbyStack.RowValue
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# Rows of feet with plugs

The picture of a framed link that runs over 1-handles is considered at the cut of radius `1`, with
the colours of its coupons with which values are computed.  A part of it that contains a row of feet
has the value of a row of plugs.

## Main definitions

* `FurtherNotions.RelativeHandlebody.rowHandles`: the handles of a row from left to right.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.couponMaps`: the coupons, in the coordinates of
  space.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.picture_eq_slabFigure`: the picture.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsPlugged.arrow_presentedVal_row`: the value of a
  row.
-/

open CategoryTheory MonoidalCategory Set Metric RibbonGraphB
open FurtherNotions.KirbyPlug
open scoped Topology Real

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

/-- The heights of the coupons of a row. -/
theorem rowHandle_couponSquare_two (r i : ℕ) (z : ℝ) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    rowHandle r z i e (couponSquare 1 e q) 2 ∈ Icc (z - 1 / 8) (z + 5 / 8) := by
  have h : rowHandle r z i e (couponSquare 1 e q) 2 =
      z + rowLift r i + (2 * q.2 - 1) * Real.cos ((2 * q.1 - 1) * (π / 4)) / 8 := by
    cases e <;> simp [rowHandle, standardFoot, couponSquare, mirror]
  have h1 := abs_le.1 (Real.abs_cos_le_one ((2 * q.1 - 1) * (π / 4)))
  have h2 : |(2 * q.2 - 1) * Real.cos ((2 * q.1 - 1) * (π / 4))| ≤ 1 := by
    rw [abs_mul]
    refine mul_le_one₀ (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) (Real.abs_cos_le_one _)
    · linarith [hq.2.1]
    · linarith [hq.2.2]
  have h3 := abs_le.1 h2
  have hl := rowLift_mem r i
  rw [h]
  constructor <;> linarith [hl.1, hl.2]

/-- The coupons of a row at the height `z` lie between the heights `z - 1 / 8` and `z + 5 / 8`. -/
theorem couponSquare_two_of_mem_rowFeet {r m : ℕ} {z : ℝ} {φ : AttachingMap}
    (hφ : φ ∈ rowFeet r m z) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    φ e (couponSquare 1 e q) 2 ∈ Icc (z - 1 / 8) (z + 5 / 8) := by
  obtain ⟨i, -, rfl⟩ := mem_rowFeet_iff.1 hφ
  exact rowHandle_couponSquare_two r i z e hq

/-- A slab that no coupon meets. -/
theorem slabFigure_eq_empty {C : Type*} [Category C] {a h : ℝ} {P : Space → Space → Space → Prop}
    {X : C} {F : Set ((ℝ × ℝ → Space) × Arrow C)}
    (hF : ∀ x ∈ F, ∀ q ∈ unitSquare, x.1 q 2 ∉ Icc a (a + h)) :
    slabFigure a h P X F = slabFigure a h P X ∅ := by
  refine Prod.ext rfl (eq_of_subset_of_subset ?_ ?_)
  · rintro _ ⟨x, hx, ⟨q, hq, h1⟩, -⟩
    exact absurd h1 (hF x hx q hq)
  · rintro _ ⟨x, hx, -⟩
    exact absurd hx (notMem_empty x)

/-- The handles of a row from left to right. -/
def rowHandles (r m : ℕ) (z : ℝ) : List AttachingMap :=
  (List.range r).map (rowHandle r z) ++ (List.range m).map fun i => rowHandle r z (r + i)

/-- The list `rowHandles` contains exactly the attaching maps of the row. -/
theorem mem_rowHandles_iff {r m : ℕ} {z : ℝ} {φ : AttachingMap} :
    φ ∈ rowHandles r m z ↔ φ ∈ rowFeet r m z := by
  rw [mem_rowFeet_iff, rowHandles, List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, by linarith [List.mem_range.1 hi], rfl⟩
    · exact ⟨r + i, by linarith [List.mem_range.1 hi], rfl⟩
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < r
    · exact Or.inl ⟨i, List.mem_range.2 h, rfl⟩
    · exact Or.inr ⟨i - r, List.mem_range.2 (by omega), by rw [show r + (i - r) = i by omega]⟩

/-- Each handle of a row is listed once. -/
theorem nodup_rowHandles (r m : ℕ) (z : ℝ) : (rowHandles r m z).Nodup := by
  have h : rowHandles r m z = (List.range (r + m)).map (rowHandle r z) := by
    rw [rowHandles, List.range_add, List.map_append, List.map_map]
    rfl
  rw [h]
  exact List.nodup_range.map fun i j hij => (standardFoot_inj hij).1

/-- Rows whose heights differ by at least one have no handle in common. -/
theorem disjoint_rowHandles {r m r' m' : ℕ} {z z' : ℝ} (h : z + 1 ≤ z') :
    List.Disjoint (rowHandles r m z) (rowHandles r' m' z') := by
  intro φ h1 h2
  obtain ⟨i, -, rfl⟩ := mem_rowFeet_iff.1 (mem_rowHandles_iff.1 h1)
  obtain ⟨j, -, e⟩ := mem_rowFeet_iff.1 (mem_rowHandles_iff.1 h2)
  have h3 := (standardFoot_inj e).2
  linarith [(rowLift_mem r i).2, (rowLift_mem r' j).1]

namespace OneHandlebody

variable {s t n N : ℕ} {V : OneHandlebody s t} {b : Fin n → ℝ × ℝ → V.region.Front}
  {ι : Fin N → AttachingMap} {u : AttachingMap → Bool → Arrow (KirbyFeet N)} {r m : ℕ} {k : ℕ → ℕ}
  {z : ℝ}

variable (V) in
/-- The coupons of the pictures at the cut of radius `1`, in the coordinates of space. -/
def couponMaps {C : Type*} [Category C] (u : AttachingMap → Bool → Arrow C) :
    Set ((ℝ × ℝ → Space) × Arrow C) :=
  {x | ∃ φ ∈ V.region.feet, ∃ e, x = (fun q => φ e (couponSquare 1 e q), u φ e)}

/-- The picture at the cut of radius `1` in the coordinates of a slab. -/
theorem picture_eq_slabFigure {C : Type*} [Category C] (X : C) (u : AttachingMap → Bool → Arrow C) :
    V.picture (cutRadius fun _ => 1) b X u = slabFigure (-1) (V.height + 2)
      (V.IsPicturePoint (cutRadius fun _ => 1) b) X (V.couponMaps u) := by
  have hh := V.height_pos
  refine Prod.ext ?_ ?_
  · ext z
    simp only [picture, slabFigure, toSlab_neg_one]
    refine exists_congr fun p => exists_congr fun τ => exists_congr fun ν =>
      and_congr_right fun hp => (and_iff_right ?_).symm
    cases hp with
    | outside h _ =>
      obtain ⟨i, x, g, -, hg, rfl, -, -⟩ := h
      obtain ⟨h1, h2⟩ := (mem_region_carrier V).1 (Region.trace_subset _ hg.self_of_nhds).1
      rw [id] at h1 h2
      constructor <;> linarith
    | @floor i hi e x h1 h2 =>
      rw [cutRadius_one] at h2
      rw [raise_apply_two, standardFoot_apply_two]
      simp only [PiLp.zero_apply]
      constructor <;> linarith
    | @ceiling i hi e x h1 h2 =>
      rw [cutRadius_one] at h1
      rw [raise_apply_two, standardFoot_apply_two]
      simp only [PiLp.zero_apply]
      constructor <;> linarith
  · ext w
    simp only [picture, slabFigure, toSlab_neg_one, cutRadius_one]
    constructor
    · rintro ⟨φ, hφ, e, rfl⟩
      refine ⟨_, ⟨φ, hφ, e, rfl⟩, ⟨(1 / 2, 1 / 2), ?_, ?_⟩, rfl⟩
      · constructor <;> constructor <;> norm_num
      have h0 : couponSquare 1 e (1 / 2, 1 / 2) = 0 := by
        ext l
        fin_cases l <;> simp [couponSquare, mirror]
      have hb : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
      simp only [h0]
      obtain (hφ | hφ) | hφ := hφ
      · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ e hb)
        constructor <;> linarith [h1.1, h1.2]
      · have h1 : 0 < φ e 0 2 ∧ φ e 0 2 < V.height := V.mem_slab φ hφ e 0 hb
        constructor <;> linarith [h1.1, h1.2]
      · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ e hb)
        constructor <;> linarith [h1.1, h1.2]
    · rintro ⟨x, ⟨φ, hφ, e, rfl⟩, -, rfl⟩
      exact ⟨φ, hφ, e, rfl⟩

/-- The value of a row of feet in the picture of `V`. -/
theorem IsPlugged.arrow_presentedVal_row (hu : V.IsPlugged (cutRadius fun _ => 1) b ι u)
    (h : FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) b) r m k z)
    (hz : rowFeet r m z ⊆ V.region.feet)
    (hrow : ∀ φ ∈ V.region.feet, φ ∈ rowFeet r m z ∨
      ∀ e, ∀ q ∈ unitSquare, φ e (couponSquare 1 e q) 2 ∉ Icc (z - 1) (z - 1 + 2))
    {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred) {T : Diagram A B}
    (hT : T.figure = slabFigure (z - 1) 2 (V.IsPicturePoint (cutRadius fun _ => 1) b)
      (KirbyPlug.strands 1) (V.couponMaps u)) {a a' : List (Fin N)}
    (ha : a.map ι = (List.range r).map fun i => rowHandle r z i)
    (hb' : a'.map ι = (List.range m).map fun i => rowHandle r z (r + i)) :
    Arrow.mk (T.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB) =
      plugRow ((a.map fun j => (j, 1, 1)) ++
        (a'.zip ((List.range m).map k)).map fun p => (p.1, 0, p.2)) := by
  have hu' : ∀ j i, i < r + m → ι j = rowHandle r z i → ∀ e, u (ι j) e =
      Arrow.mk (plug j e (legNumber r k i false) (legNumber r k i true)) := fun j i hi hj e => by
    rw [hu.colour_eq, hj, legCount_rowHandle h hz hi, legCount_rowHandle h hz hi]
  rw [h.arrow_presentedVal_eq hT (u := fun i e => u (rowHandle r z i) e) (fun x => ?_) rfl
    (fun i hi e => ?_) _ hA hB]
  · have hal : a.length = r := by simpa using congrArg List.length ha
    have hbl : a'.length = m := by simpa using congrArg List.length hb'
    have h5 : ∀ (i : ℕ) (hi : i < a.length), ι a[i] = rowHandle r z i := fun i hi => by
      have h1 := List.getElem_of_eq ha (i := i) (by simpa using hi)
      simpa using h1
    have h6 : ∀ (i : ℕ) (hi : i < a'.length), ι a'[i] = rowHandle r z (r + i) := fun i hi => by
      have h1 := List.getElem_of_eq hb' (i := i) (by simpa using hi)
      simpa using h1
    rw [plugRow, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map,
      List.map_map]
    refine congrArg List.prod (congrArg₂ (· ++ ·)
      (List.ext_getElem (by simp [hal]) fun i h1 h2 => ?_)
      (List.ext_getElem (by simp [hbl]) fun i h1 h2 => ?_))
    · have hi : i < a.length := by simpa using h2
      have h3 := hu' a[i] i (by omega) (h5 i hi)
      rw [legNumber, legNumber, if_pos (hal ▸ hi), if_pos (hal ▸ hi)] at h3
      rw [List.getElem_map, List.getElem_map, List.getElem_range, ← h5 i hi, h3, h3]
      rfl
    · have hi : i < a'.length := by
        rw [List.length_map, List.length_zip] at h2
        omega
      have h3 := hu' a'[i] (r + i) (by omega) (h6 i hi)
      have h4 : ¬ r + i < r := by omega
      rw [legNumber, legNumber, if_neg h4, if_neg h4, if_neg Bool.false_ne_true, if_pos rfl,
        Nat.add_sub_cancel_left] at h3
      rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_zip,
        List.getElem_map, List.getElem_range]
      simp only [Function.comp_apply]
      rw [← h6 i hi, h3, h3]
  · constructor
    · rintro ⟨⟨φ, hφ, e, rfl⟩, q, hq, hq'⟩
      obtain h1 | h1 := hrow φ hφ
      · obtain ⟨i, hi, rfl⟩ := mem_rowFeet_iff.1 h1
        exact ⟨i, hi, e, rfl⟩
      · exact absurd hq' (h1 e q hq)
    · rintro ⟨i, hi, e, rfl⟩
      have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare :=
        ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
      have h1 := rowHandle_couponSquare_two r i z e hq
      exact ⟨⟨_, hz (mem_rowFeet_iff.2 ⟨i, hi, rfl⟩), e, rfl⟩, _, hq, by linarith [h1.1],
        by linarith [h1.2]⟩
  · obtain ⟨j, hj⟩ := hu.range_eq.ge (hz (mem_rowFeet_iff.2 ⟨i, hi, rfl⟩))
    simp only [← hj]
    rw [hu' j i hi hj, tensorList_replicate, tensorList_replicate]
    exact ⟨rfl, rfl⟩

/-- Handles of a picture have numbers. -/
theorem IsPlugged.exists_map_eq (hu : V.IsPlugged (cutRadius fun _ => 1) b ι u)
    {l : List AttachingMap} (hl : ∀ φ ∈ l, φ ∈ V.region.feet) :
    ∃ a : List (Fin N), a.map ι = l := by
  have h : l ∈ range (List.map ι) := by
    rw [Set.range_list_map, hu.range_eq]
    exact hl
  exact h

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
