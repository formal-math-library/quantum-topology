/-
The moved loop does not meet itself.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.MoveCoords
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarInjective

/-!
# The moved loop meets itself only where the loop does

Below `31 / 32` the pieces of a chord keep their heights and move monotonically in each sheet;
above, every lane stands at the slot of its point, or on a corner between the two slots of its
place, and corner lanes keep away from the legs. So at every stage two times of the moved loop
give one point only if they give one point of the loop on the collar.

## Main results

* `LatticeConjectures.Skein.ThickGraph.chordMove_injective`,
  `LatticeConjectures.Skein.ThickGraph.rollMove_injective`,
  `LatticeConjectures.Skein.ThickGraph.bandMove_injective`: one piece with another of its kind.
* `LatticeConjectures.Skein.ThickGraph.collarTube_eq_of_movedLoop_eq`: the moved loop.
-/

open CombinatorialMapB Set RibbonGraphB Real
open scoped ContDiff

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {G : ThickGraph Γ} {L : PlaquetteCurves Γ P}

variable (G L) in
/-- The final place of a lane to a point at the height `Z` across the sheets. -/
def upperSlot (q : Γ.SidePoint L.mid L.corner) (Z : ℝ) : ℝ :=
  if q.2.1 then G.cornerSlot L q Z else G.legSlot L q

/-- At its own sheet the final place of a lane is the slot of its end. -/
theorem upperSlot_sheet (q : Γ.SidePoint L.mid L.corner) :
    G.upperSlot L q (sheetSign q / 2) = G.slotEnd L q :=
  rfl

/-- A lane of a corner stays away from the legs. -/
theorem quarter_lt_abs_cornerBlend {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = true) {s Z : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hZ : |Z| ≤ 1 / 2) {d : D} (hv : Γ.vert d = Γ.vert q.1) :
    1 / 4 < |G.pointAcross q + s * (G.cornerSlot L q Z - G.pointAcross q) -
      legPosition Γ G.base d| := by
  obtain ⟨hg, hg', -, hcor, -⟩ := G.collarGap_spec L
  have ht := abs_le.1 (abs_cornerTilt_mul_le (G := G) q hZ)
  have hd := legPosition_mem (Γ := Γ) G.base d
  simp only [cornerSlot]
  rcases cornerBase_pointAcross_cases (G := G) hq with ⟨h₁, h₂⟩ | ⟨-, -, hb⟩
  · rw [lt_abs]
    right
    nlinarith [mul_nonneg hs.1 (show 0 ≤ -(5 / 4) - (cornerBase (G.pointAcross q) +
      G.cornerTilt L q * Z) by linarith [h₂.2]), mul_nonneg (sub_nonneg.2 hs.2)
      (show 0 ≤ -(5 / 4) - G.pointAcross q by linarith [h₁.2]), h₁.2, h₂.2, hd.1]
  · rw [hb, lt_abs]
    rcases le_abs'.1 (hcor q d hq hv) with h | h
    · right; nlinarith [hs.1, hs.2]
    · left; nlinarith [hs.1, hs.2]

/-- A lane of a leg stays near it. -/
theorem abs_legBlend_lt_quarter {q : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = false) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    |G.pointAcross q + s * (G.legSlot L q - G.pointAcross q) - legPosition Γ G.base q.1| <
      1 / 4 := by
  have a := abs_lt.1 (G.abs_pointAcross_sub_lt hq)
  have b := abs_lt.1 (legSlot_mem (G := G) hq).2
  rw [abs_lt]
  constructor <;> nlinarith [hs.1, hs.2]

/-- Sheets that differ have opposite signs. -/
theorem sheetSign_eq_or_eq_neg (q q' : Γ.SidePoint L.mid L.corner) :
    q'.2.2.1 = q.2.2.1 ∧ sheetSign q' = sheetSign q ∨
      q'.2.2.1 = (!q.2.2.1) ∧ sheetSign q' = -sheetSign q := by
  simp only [sheetSign]
  cases q.2.2.1 <;> cases q'.2.2.1 <;> simp

/-- Two lanes of corners at one vertex that meet are at one place of the collar. -/
theorem pointAcross_eq_of_cornerBlend_eq {q q' : Γ.SidePoint L.mid L.corner} (hq : q.2.1 = true)
    (hq' : q'.2.1 = true) (hv : Γ.vert q'.1 = Γ.vert q.1) {s Z Z' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hZ : |Z| ≤ 1 / 2) (hZ' : |Z'| ≤ 1 / 2)
    (hX : G.pointAcross q + s * (G.cornerSlot L q Z - G.pointAcross q) =
      G.pointAcross q' + s * (G.cornerSlot L q' Z' - G.pointAcross q')) :
    G.pointAcross q = G.pointAcross q' := by
  obtain ⟨hg, -, hsep, -⟩ := G.collarGap_spec L
  by_contra hne
  obtain ⟨a, hav, has, hap⟩ : ∃ a : Γ.SidePoint L.mid L.corner,
      Γ.vert a.1 = Γ.vert q.1 ∧ q'.2.2.1 = a.2.2.1 ∧ G.pointAcross a = G.pointAcross q := by
    rcases sheetSign_eq_or_eq_neg q q' with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨q, rfl, h, rfl⟩
    · exact ⟨joinPoint q, by rw [(joinPoint_corner hq).1],
        by rw [(joinPoint_corner hq).2.2, h], G.pointAcross_joinPoint_corner hq⟩
  have hgap := hsep a q' (hv.trans hav.symm) has fun e => hne (by rw [← hap, e])
  rw [hap] at hgap
  have t₁ := abs_le.1 (abs_cornerTilt_mul_le (G := G) q hZ)
  have t₂ := abs_le.1 (abs_cornerTilt_mul_le (G := G) q' hZ')
  simp only [cornerSlot] at hX
  rcases le_abs'.1 hgap with h | h
  · have := cornerBase_pointAcross_lt (G := G) (q := q) hq'
      (c := G.collarGap L) (by linarith) hg.le
    nlinarith [hs.1, hs.2]
  · have := cornerBase_pointAcross_lt (G := G) (q := q') hq (c := G.collarGap L) h hg.le
    nlinarith [hs.1, hs.2]

/-- The lanes of two points of a vertex at heights across agree only at one place and one
height, and for points of one kind. -/
theorem upperBlend_injective {q q' : Γ.SidePoint L.mid L.corner} (hv : Γ.vert q'.1 = Γ.vert q.1)
    {s Z Z' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hZ : |Z| ≤ 1 / 2) (hZ' : |Z'| ≤ 1 / 2)
    (hleg : q.2.1 = false → Z = sheetSign q / 2) (hleg' : q'.2.1 = false → Z' = sheetSign q' / 2)
    (hz : (1 - s) * Z = (1 - s) * Z')
    (hX : G.pointAcross q + s * (G.upperSlot L q Z - G.pointAcross q) =
      G.pointAcross q' + s * (G.upperSlot L q' Z' - G.pointAcross q')) :
    G.pointAcross q = G.pointAcross q' ∧ Z = Z' ∧ q.2.1 = q'.2.1 ∧
      (q.2.1 = false → q = q') := by
  obtain ⟨hg, -⟩ := G.collarGap_spec L
  rcases Bool.eq_false_or_eq_true q.2.1 with hq | hq <;>
    rcases Bool.eq_false_or_eq_true q'.2.1 with hq' | hq' <;>
    simp only [upperSlot, hq, hq', if_true, Bool.false_eq_true, if_false] at hX
  · have hp := pointAcross_eq_of_cornerBlend_eq hq hq' hv hs hZ hZ' hX
    refine ⟨hp, ?_, hq.trans hq'.symm, fun h => absurd h (by simp [hq])⟩
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0; simpa using hz
    · have he : G.cornerTilt L q' = G.cornerTilt L q := by
        rcases sheetSign_eq_or_eq_neg q q' with ⟨h, -⟩ | ⟨h, -⟩
        · rw [G.pointAcross_injective L.trivalent hv h hp]
        · have hj : joinPoint q = q' := G.pointAcross_injective L.trivalent
            (by rw [(joinPoint_corner hq).1, hv]) (by rw [(joinPoint_corner hq).2.2, h])
            (by rw [G.pointAcross_joinPoint_corner hq, hp])
          subst hj
          have h1 := cornerSlot_joinPoint (G := G) (L := L) hq 1
          simp only [cornerSlot, G.pointAcross_joinPoint_corner hq, mul_one] at h1
          linarith
      have ht : G.cornerTilt L q ≠ 0 := by
        rcases sheetSign_cases q with e | e <;> simp only [cornerTilt, e] <;> split_ifs <;>
          simp [hg.ne']
      simp only [cornerSlot, hp, he] at hX
      exact mul_left_cancel₀ (mul_ne_zero h0.ne' ht) (by linear_combination hX)
  · have h := quarter_lt_abs_cornerBlend (G := G) hq hs hZ (d := q'.1) hv
    rw [hX] at h
    exact absurd (abs_legBlend_lt_quarter (G := G) hq' hs) h.not_gt
  · have h := quarter_lt_abs_cornerBlend (G := G) hq' hs hZ' (d := q.1) hv.symm
    rw [← hX] at h
    exact absurd (abs_legBlend_lt_quarter (G := G) hq hs) h.not_gt
  · have hqq : q = q' := by
      rcases hs.2.lt_or_eq with h1 | h1
      · have hZZ := mul_left_cancel₀ (show 1 - s ≠ 0 by linarith) hz
        rw [hleg hq, hleg' hq'] at hZZ
        have hsheet : q'.2.2.1 = q.2.2.1 := by
          rcases sheetSign_eq_or_eq_neg q q' with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · rw [h] at hZZ
            rcases sheetSign_cases q with e | e <;> rw [e] at hZZ <;> linarith
        by_contra hne
        have hmono : ∀ {a b : Γ.SidePoint L.mid L.corner}, a.2.1 = false → b.2.1 = false →
            Γ.vert b.1 = Γ.vert a.1 → b.2.2.1 = a.2.2.1 →
            G.pointAcross a < G.pointAcross b →
            G.pointAcross a + s * (G.legSlot L a - G.pointAcross a) <
              G.pointAcross b + s * (G.legSlot L b - G.pointAcross b) := by
          intro a b ha hb hab habs hlt
          have := slotEnd_lt_slotEnd (G := G) hab habs hlt
          simp only [slotEnd, ha, hb, Bool.false_eq_true, if_false] at this
          nlinarith [hs.1]
        rcases lt_trichotomy (G.pointAcross q) (G.pointAcross q') with h | h | h
        · exact (hmono hq hq' hv hsheet h).ne hX
        · exact hne (G.pointAcross_injective L.trivalent hv hsheet h)
        · exact (hmono hq' hq hv.symm hsheet.symm h).ne' hX
      · subst h1
        refine slotEnd_injective (G := G) hv ?_
        simp only [slotEnd, hq, hq', Bool.false_eq_true, if_false]
        linarith
    subst hqq
    exact ⟨rfl, (hleg hq).trans (hleg' hq).symm, rfl, fun _ => rfl⟩

/-- At a stage the lowering is strictly increasing. -/
theorem strictMono_lowerBlend {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun T : ℝ => T + s * (loweredHeight T - T) := fun a b hab => by
  have := strictMono_loweredHeight hab
  dsimp only
  rcases hs.2.lt_or_eq with h' | rfl
  · nlinarith [hs.1]
  · linarith

/-- At a stage the height at the top of a vertex is strictly increasing. -/
theorem strictMono_liftBlend (q : Γ.SidePoint L.mid L.corner) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StrictMono fun T : ℝ => T + s * (liftEnd L q T - T) := by
  unfold liftEnd
  split_ifs
  · exact strictMono_lowerBlend hs
  · exact fun a b hab => by simpa using hab

/-- The coordinates on a chord of height `1 / 2` and offset zero. -/
theorem chordCoord_facts (x : Γ.SidePoint L.mid L.corner) (w : ℝ) :
    (G.chordCoord L x (w, 1 / 2, 0)).2.2 = sheetSign x / 2 ∧
      (1 / 2 ≤ (G.chordCoord L x (w, 1 / 2, 0)).2.1 →
        ∃ q, (q = x ∧ w ≤ -1 ∨ q = L.chord x ∧ 1 ≤ w) ∧ Γ.vert q.1 = Γ.vert x.1 ∧
          q.2.2.1 = x.2.2.1 ∧ (G.chordCoord L x (w, 1 / 2, 0)).1 = G.pointAcross q ∧
          (∀ X Y, G.chordSlot L x w X Y = bodySlot x.2.2.1 X + crossShare Y *
            (G.slotEnd L q - bodySlot x.2.2.1 (G.pointAcross q))) ∧
          ∀ Y, chordLift L x w Y = liftEnd L q Y) := by
  refine ⟨by simp only [chordCoord]; ring, fun h => ?_⟩
  have hw : w ≤ -1 ∨ 1 ≤ w := by
    by_contra hw
    push Not at hw
    exact absurd h (not_le.2 (chordCoord_snd_lt_half (G := G) x (by norm_num) ⟨hw.1, hw.2⟩))
  rcases hw with hw | hw
  · refine ⟨x, Or.inl ⟨rfl, hw⟩, rfl, rfl, ?_, fun X Y => ?_, fun Y => ?_⟩
    · simp only [chordCoord, arch_of_le hw, chordMiddle, chordRadius]; ring
    · simp [chordSlot, endShare_eq.1 hw]
    · simp [chordLift, endShare_eq.1 hw]
  · refine ⟨L.chord x, Or.inr ⟨rfl, hw⟩, L.chord_vert x, L.chord_sheet x, ?_, fun X Y => ?_,
      fun Y => ?_⟩
    · simp only [chordCoord, arch_of_ge hw, chordMiddle, chordRadius]; ring
    · simp [chordSlot, endShare_eq.2 hw]
    · simp [chordLift, endShare_eq.2 hw]

/-- The height of a chord at a stage: up to `31 / 32` it is that on the collar. -/
theorem chordMove_snd (x : Γ.SidePoint L.mid L.corner) (w : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((G.chordCoord L x (w, 1 / 2, 0)).2.1 ≤ 31 / 32 →
        (G.chordMove L s x w).2.1 = (G.chordCoord L x (w, 1 / 2, 0)).2.1) ∧
      (31 / 32 < (G.chordCoord L x (w, 1 / 2, 0)).2.1 → 31 / 32 < (G.chordMove L s x w).2.1) := by
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hY
  constructor <;> intro h
  · have hl : ∀ q : Γ.SidePoint L.mid L.corner, liftEnd L q Y = Y := fun q => by
      simp [liftEnd, loweredHeight_of_le h]
    simp only [chordMove, chordLift, ← hY, hl]
    ring
  · obtain ⟨q, -, -, -, -, -, hlift⟩ := (chordCoord_facts (G := G) x w).2 (by rw [← hY]; linarith)
    have hlo : 31 / 32 < liftEnd L q Y := by
      unfold liftEnd
      split_ifs
      · have := strictMono_loweredHeight h
        rwa [loweredHeight_of_le le_rfl] at this
      · exact h
    simp only [chordMove, ← hY, hlift]
    rcases hs.2.lt_or_eq with h1 | rfl
    · nlinarith [hs.1]
    · linarith

/-- In the crossing two lanes of one sheet keep at every stage the order of their ends. -/
theorem crossingBlend_lt {a b : Γ.SidePoint L.mid L.corner} (sheet : Bool) (Y : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hab : Γ.vert b.1 = Γ.vert a.1) (habs : b.2.2.1 = a.2.2.1)
    (hlt : G.pointAcross a < G.pointAcross b) :
    G.pointAcross a + s * (bodySlot sheet (G.pointAcross a) + crossShare Y *
        (G.slotEnd L a - bodySlot sheet (G.pointAcross a)) - G.pointAcross a) <
      G.pointAcross b + s * (bodySlot sheet (G.pointAcross b) + crossShare Y *
        (G.slotEnd L b - bodySlot sheet (G.pointAcross b)) - G.pointAcross b) := by
  have hτ₀ : 0 ≤ crossShare Y := smoothTransition.nonneg _
  have hτ₁ : crossShare Y ≤ 1 := smoothTransition.le_one _
  have h1 := slotEnd_lt_slotEnd (G := G) hab habs hlt
  simp only [bodySlot]
  rcases hs.2.lt_or_eq with h' | rfl
  · nlinarith [hs.1, mul_nonneg (mul_nonneg hs.1 hτ₀) (sub_nonneg.2 h1.le),
      mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hτ₁)) (sub_nonneg.2 hlt.le)]
  · rcases hτ₀.lt_or_eq with h' | h'
    · nlinarith [mul_nonneg (sub_nonneg.2 hτ₁) (sub_nonneg.2 hlt.le)]
    · rw [← h']; nlinarith

/-- Over `31 / 32` two chords meet at a stage only over one point of the collar. -/
theorem chordCoord_eq_of_chordMove_eq_high {x x' : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert x'.1 = Γ.vert x.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w w' : ℝ}
    (h : G.chordMove L s x w = G.chordMove L s x' w')
    (hlow : 31 / 32 < (G.chordCoord L x (w, 1 / 2, 0)).2.1) :
    (G.chordCoord L x (w, 1 / 2, 0)).1 = (G.chordCoord L x' (w', 1 / 2, 0)).1 ∧
      (G.chordCoord L x (w, 1 / 2, 0)).2.1 = (G.chordCoord L x' (w', 1 / 2, 0)).2.1 ∧
      sheetSign x = sheetSign x' := by
  obtain ⟨hZ, hlane⟩ := chordCoord_facts (G := G) x w
  obtain ⟨hZ', hlane'⟩ := chordCoord_facts (G := G) x' w'
  have hY := chordMove_snd (G := G) x w hs
  have hY' := chordMove_snd (G := G) x' w' hs
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  have hz := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h
  simp only [chordMove] at hx hz
  set X := (G.chordCoord L x (w, 1 / 2, 0)).1 with hXd
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hYd
  set X' := (G.chordCoord L x' (w', 1 / 2, 0)).1 with hXd'
  set Y' := (G.chordCoord L x' (w', 1 / 2, 0)).2.1 with hYd'
  rw [hZ, hZ'] at hz
  have hlow' : 31 / 32 < Y' := by
    by_contra hc
    have := hY.2 hlow
    rw [hy, hY'.1 (not_lt.1 hc)] at this
    exact hc this
  obtain ⟨q, -, hqv, hqs, hqX, hslot, hlift⟩ := hlane (by linarith)
  obtain ⟨q', -, hqv', hqs', hqX', hslot', hlift'⟩ := hlane' (by linarith)
  have hsx : sheetSign x = sheetSign q := by simp only [sheetSign, hqs]
  have hsx' : sheetSign x' = sheetSign q' := by simp only [sheetSign, hqs']
  rw [hqX, hqX', hslot, hslot', crossShare_of_ge (by linarith : 29 / 32 ≤ Y),
    crossShare_of_ge (by linarith : 29 / 32 ≤ Y'), one_mul, one_mul, add_sub_cancel,
    add_sub_cancel] at hx
  rw [flattening_eq_one (Or.inr (by linarith : 15 / 16 ≤ Y)),
    flattening_eq_one (Or.inr (by linarith : 15 / 16 ≤ Y')), hsx, hsx', mul_one] at hz
  have hZq : ∀ a : Γ.SidePoint L.mid L.corner, |sheetSign a / 2| ≤ 1 / 2 := fun a => by
    rcases sheetSign_cases a with e | e <;> norm_num [e]
  obtain ⟨hpq, hZZ, hkind, -⟩ := upperBlend_injective (G := G) (q := q) (q' := q')
    (by rw [hqv, hqv', hv]) hs (hZq q) (hZq q') (fun _ => rfl) (fun _ => rfl)
    (by linear_combination hz) (by rw [upperSlot_sheet, upperSlot_sheet]; exact hx)
  refine ⟨by rw [hqX, hqX', hpq], ?_, by rw [hsx, hsx']; linarith⟩
  have hl : liftEnd L q = liftEnd L q' := funext fun T => by simp only [liftEnd, hkind]
  simp only [chordMove, ← hYd, ← hYd', hlift, hlift', hl] at hy
  exact (strictMono_liftBlend q' hs).injective hy

/-- Two chords of a vertex at a stage meet only where they do on the collar. -/
theorem chordMove_injective {x x' : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert x'.1 = Γ.vert x.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w w' : ℝ}
    (h : G.chordMove L s x w = G.chordMove L s x' w') :
    G.chordCoord L x (w, 1 / 2, 0) = G.chordCoord L x' (w', 1 / 2, 0) := by
  obtain ⟨hZ, hlane⟩ := chordCoord_facts (G := G) x w
  obtain ⟨hZ', hlane'⟩ := chordCoord_facts (G := G) x' w'
  have hY := chordMove_snd (G := G) x w hs
  have hY' := chordMove_snd (G := G) x' w' hs
  have hp := chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)
  have hp' := chordCoord_mem (G := G) x' (q := (w', 1 / 2, 0)) (by norm_num) (by norm_num)
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  have hz := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h
  simp only [chordMove] at hx hz
  set X := (G.chordCoord L x (w, 1 / 2, 0)).1 with hXd
  set Y := (G.chordCoord L x (w, 1 / 2, 0)).2.1 with hYd
  set X' := (G.chordCoord L x' (w', 1 / 2, 0)).1 with hXd'
  set Y' := (G.chordCoord L x' (w', 1 / 2, 0)).2.1 with hYd'
  rw [hZ, hZ'] at hz
  suffices X = X' ∧ Y = Y' ∧ sheetSign x = sheetSign x' from
    Prod.ext this.1 (Prod.ext this.2.1 (by rw [hZ, hZ', this.2.2]))
  have hsign : 0 < 1 - s * flattening Y → Y = Y' → x'.2.2.1 = x.2.2.1 := by
    intro hpos he
    rw [← he] at hz
    have := mul_right_cancel₀ hpos.ne' hz
    rcases sheetSign_eq_or_eq_neg x x' with ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · rw [e] at this
      rcases sheetSign_cases x with e' | e' <;> rw [e'] at this <;> linarith
  by_cases hlow : Y ≤ 31 / 32
  · obtain he | hne := eq_or_ne Y Y'
    swap
    · exfalso
      rw [hY.1 hlow] at hy
      by_cases hlow' : Y' ≤ 31 / 32
      · exact hne (hy.trans (hY'.1 hlow'))
      · linarith [hY'.2 (not_le.1 hlow')]
    have hsign' := fun h0 => hsign h0 he
    rw [← he] at hx hz hlane' ⊢
    have hsheet : x'.2.2.1 = x.2.2.1 → X = X' ∧ Y = Y ∧ sheetSign x = sheetSign x' := by
      intro hsh
      refine ⟨?_, rfl, (by simp only [sheetSign, hsh])⟩
      by_cases hc : Y ≤ 27 / 32
      · simp only [chordSlot, crossShare_of_le hc, bodySlot, hsh, zero_mul, add_zero] at hx
        nlinarith [hs.1, hs.2]
      · obtain ⟨q, -, hqv, hqs, hqX, hslot, -⟩ := hlane (by linarith)
        obtain ⟨q', -, hqv', hqs', hqX', hslot', -⟩ := hlane' (by linarith)
        rw [hqX, hqX', hslot, hslot', hsh] at hx
        rw [hqX, hqX']
        have hv' : Γ.vert q'.1 = Γ.vert q.1 := by rw [hqv, hqv', hv]
        have hs' : q'.2.2.1 = q.2.2.1 := by rw [hqs, hqs', hsh]
        have key := fun {a b} => crossingBlend_lt (G := G) (L := L) (a := a) (b := b) x.2.2.1 Y hs
        rcases lt_trichotomy (G.pointAcross q) (G.pointAcross q') with h' | h' | h'
        · exact absurd hx (key hv' hs' h').ne
        · exact h'
        · exact absurd hx (key hv'.symm hs'.symm h').ne'
    have hf := flattening_mem Y
    rcases (show 0 ≤ 1 - s * flattening Y by nlinarith [hs.1, hs.2, hf.1, hf.2]).lt_or_eq with
      hpos | hzero
    · exact hsheet (hsign' hpos)
    · obtain ⟨rfl, hf1⟩ : s = 1 ∧ flattening Y = 1 :=
        ⟨by nlinarith [hs.1, hs.2, hf.1, hf.2], by nlinarith [hs.1, hs.2, hf.1, hf.2]⟩
      by_cases hc : Y ≤ 27 / 32
      · refine hsheet ?_
        simp only [chordSlot, crossShare_of_le hc, zero_mul, add_zero, one_mul,
          add_sub_cancel] at hx
        have a := bodySlot_false_lt_true hp.1 hp'.1
        have b := bodySlot_false_lt_true hp'.1 hp.1
        revert hx
        cases x.2.2.1 <;> cases x'.2.2.1 <;> intro hx <;> first | rfl | linarith
      · have hc' : 29 / 32 ≤ Y := by
          by_contra hm
          rw [flattening_of_mem ⟨(not_le.1 hc).le, (not_le.1 hm).le⟩] at hf1
          norm_num at hf1
        obtain ⟨q, -, hqv, hqs, hqX, hslot, -⟩ := hlane (by linarith)
        obtain ⟨q', -, hqv', hqs', hqX', hslot', -⟩ := hlane' (by linarith)
        rw [hqX, hqX', hslot, hslot', crossShare_of_ge hc'] at hx
        have he : q = q' := slotEnd_injective (G := G) (by rw [hqv, hqv', hv]) (by linarith)
        exact hsheet (by rw [← hqs, ← hqs', he])
  · exact chordCoord_eq_of_chordMove_eq_high hv hs h (not_le.1 hlow)

/-- At a stage the height of a roll is over `31 / 32`. -/
theorem rollMove_snd (y : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : w ∈ window) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 < (G.cornerCoord L y (w, 1 / 2, 0)).2.1 ∧ 31 / 32 < (G.rollMove L s y w).2.1 := by
  have hv : rollTime w ^ 2 < 4 := by
    obtain ⟨h₁, h₂⟩ := hw
    have a := strictMonoOn_rollTime.monotoneOn
    have hb : ∀ u : ℝ, 19 / 10 ≤ u → √(6 - u ^ 2) ^ 2 ≤ 4 - 1 / 2 := fun u hu => by
      rcases le_or_gt 0 (6 - u ^ 2) with h | h
      · rw [sq_sqrt h]; nlinarith
      · rw [sqrt_eq_zero'.2 h.le]; norm_num
    have e₁ := hb w h₁.le
    have e₂ := hb (41 / 10 - w) (by linarith)
    have hm : 0 ≤ mixing w ∧ mixing w ≤ 1 :=
      ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have n₁ := sqrt_nonneg (6 - w ^ 2)
    have n₂ := sqrt_nonneg (6 - (41 / 10 - w) ^ 2)
    simp only [rollTime]
    nlinarith [mul_nonneg hm.1 (sub_nonneg.2 hm.2), mul_nonneg n₁ n₂]
  have hY : 1 < (G.cornerCoord L y (w, 1 / 2, 0)).2.1 := by
    have h := le_roll_fst (height_pos (r := 1 / 2) (by norm_num)).le (rollTime w)
    have := strictMono_squash (show (0 : ℝ) < (roll (height (1 / 2)) (rollTime w)).1 by linarith)
    rw [squash_zero] at this
    simp only [cornerCoord]
    linarith
  refine ⟨hY, ?_⟩
  have := strictMono_loweredHeight (hY.trans' (by norm_num : (31 / 32 : ℝ) < 1))
  rw [loweredHeight_of_le le_rfl] at this
  simp only [rollMove]
  rcases hs.2.lt_or_eq with h | rfl
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 this.le), mul_pos (sub_pos.2 h) (sub_pos.2 hY)]
  · linarith

/-- A roll at a stage meets a chord only where it does on the collar. -/
theorem chordCoord_eq_of_chordMove_eq_rollMove {x y : Γ.SidePoint L.mid L.corner}
    (hy : y.2.1 = true) (hv : Γ.vert y.1 = Γ.vert x.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w w' : ℝ} (hw' : w' ∈ window) (h : G.chordMove L s x w = G.rollMove L s y w') :
    G.chordCoord L x (w, 1 / 2, 0) = G.cornerCoord L y (w', 1 / 2, 0) := by
  obtain ⟨hY', hY''⟩ := rollMove_snd (G := G) y hw' hs
  have hlow : 31 / 32 < (G.chordCoord L x (w, 1 / 2, 0)).2.1 := by
    by_contra hc
    have := (chordMove_snd (G := G) x w hs).1 (not_lt.1 hc)
    rw [h] at this
    linarith [not_lt.1 hc]
  obtain ⟨hZ, hlane⟩ := chordCoord_facts (G := G) x w
  obtain ⟨q, -, hqv, hqs, hqX, hslot, hlift⟩ := hlane (by linarith)
  have hcorner := cornerCoord_mem (G := G) y (q := (w', 1 / 2, 0)) (by norm_num)
  have hZ' : |(G.cornerCoord L y (w', 1 / 2, 0)).2.2| ≤ 1 / 2 := by
    have hb := abs_le.1 (abs_cos_le_one (turning (rollTime w')))
    have hρ := height_pos (r := 1 / 2) (by norm_num)
    have he := squash_height (r := 1 / 2) (by norm_num)
    have a := strictMono_squash.monotone (show (roll (height (1 / 2)) (rollTime w')).2 ≤
      height (1 / 2) by simp only [roll]; nlinarith)
    have b := strictMono_squash.monotone (show -height (1 / 2) ≤
      (roll (height (1 / 2)) (rollTime w')).2 by simp only [roll]; nlinarith)
    rw [squash_neg, he] at b
    rw [he] at a
    simp only [cornerCoord]
    rcases sheetSign_cases y with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
  have hx := congrArg Prod.fst h
  have hy₂ := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  have hz := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h
  simp only [chordMove, rollMove] at hx hy₂ hz
  rw [hqX, hslot, crossShare_of_ge (by linarith : (29 : ℝ) / 32 ≤ _), one_mul, add_sub_cancel] at hx
  rw [hZ, flattening_eq_one (Or.inr (by linarith : (15 : ℝ) / 16 ≤ _)), mul_one] at hz
  have hpl : (G.cornerCoord L y (w', 1 / 2, 0)).1 = G.pointAcross y := by
    simp [cornerCoord, placeAt]
  rw [hpl] at hx
  obtain ⟨hpq, hZZ, hkind, -⟩ := upperBlend_injective (G := G) (q := q) (q' := y)
    (Z := sheetSign q / 2) (Z' := (G.cornerCoord L y (w', 1 / 2, 0)).2.2) (by rw [hqv, hv]) hs
    (by rcases sheetSign_cases q with e | e <;> norm_num [e]) hZ' (fun _ => rfl)
    (fun e => absurd e (by simp [hy]))
    (by rw [show sheetSign q = sheetSign x by simp only [sheetSign, hqs]]; linear_combination hz)
    (by rw [upperSlot_sheet]; simpa only [upperSlot, hy, if_true] using hx)
  refine Prod.ext (by rw [hqX, hpl, hpq]) (Prod.ext ?_ ?_)
  · simp only [hlift, liftEnd, hkind, hy, if_true] at hy₂
    exact (strictMono_lowerBlend hs).injective hy₂
  · rw [hZ, ← hZZ]
    simp only [sheetSign, hqs]

/-- Two rolls of a vertex at a stage meet only where they do on the collar. -/
theorem rollMove_injective {y y' : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = true)
    (hy' : y'.2.1 = true) (hv : Γ.vert y'.1 = Γ.vert y.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w w' : ℝ} (h : G.rollMove L s y w = G.rollMove L s y' w') :
    G.cornerCoord L y (w, 1 / 2, 0) = G.cornerCoord L y' (w', 1 / 2, 0) := by
  have hZ : ∀ (a : Γ.SidePoint L.mid L.corner) (t : ℝ),
      |(G.cornerCoord L a (t, 1 / 2, 0)).2.2| ≤ 1 / 2 := fun a t => by
    have hb := abs_le.1 (abs_cos_le_one (turning (rollTime t)))
    have hρ := height_pos (r := 1 / 2) (by norm_num)
    have he := squash_height (r := 1 / 2) (by norm_num)
    have c := strictMono_squash.monotone (show (roll (height (1 / 2)) (rollTime t)).2 ≤
      height (1 / 2) by simp only [roll]; nlinarith)
    have b := strictMono_squash.monotone (show -height (1 / 2) ≤
      (roll (height (1 / 2)) (rollTime t)).2 by simp only [roll]; nlinarith)
    rw [squash_neg, he] at b
    rw [he] at c
    simp only [cornerCoord]
    rcases sheetSign_cases a with e | e <;> rw [e, abs_le] <;> constructor <;> linarith
  have hp : ∀ (a : Γ.SidePoint L.mid L.corner) (t : ℝ),
      (G.cornerCoord L a (t, 1 / 2, 0)).1 = G.pointAcross a := fun a t => by
    simp [cornerCoord, placeAt]
  have hx := congrArg Prod.fst h
  have hy₂ := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  have hz := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h
  simp only [rollMove] at hx hy₂ hz
  rw [hp, hp] at hx
  obtain ⟨hpq, hZZ, -, -⟩ := upperBlend_injective (G := G) (q := y) (q' := y') hv hs (hZ y w)
    (hZ y' w') (fun e => absurd e (by simp [hy])) (fun e => absurd e (by simp [hy']))
    (by linear_combination hz) (by simpa only [upperSlot, hy, hy', if_true] using hx)
  refine Prod.ext (by rw [hp, hp, hpq]) (Prod.ext ?_ hZZ)
  exact (strictMono_lowerBlend hs).injective hy₂

/-- The coordinate across the band of a point is the same seen from the other end. -/
theorem bandFactor_joinPoint {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) :
    G.bandFactor L (joinPoint y) = -G.bandFactor L y ∧
      G.bandFactor L (joinPoint y) *
          (G.legSlot L (joinPoint y) - legPosition Γ G.base (Γ.flip y.1)) =
        G.bandFactor L y * (G.legSlot L y - legPosition Γ G.base y.1) := by
  classical
  obtain ⟨hj, hjc, hjs⟩ := joinPoint_mid hy
  have he : Γ.edge (Γ.flip y.1) = Γ.edge y.1 := ((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm
  have hp := G.pointAcross_joinPoint_mid hy
  simp only [bandFactor, legSlot, hj, hjs, he]
  by_cases ht : G.tail (Γ.edge y.1) = y.1
  · have hne : ¬G.tail (Γ.edge y.1) = Γ.flip y.1 := fun e => Γ.flip_ne y.1 (by rw [← e, ht])
    simp only [if_pos ht, if_neg hne]
    refine ⟨by norm_num, ?_⟩
    linear_combination hp
  · have hh : G.tail (Γ.edge y.1) = Γ.flip y.1 := by
      have := flip_tail_of_ne G ht
      rw [← this, Γ.flip_flip, this]
    simp only [if_neg ht, if_pos hh, true_and]
    linear_combination -hp

/-- Two pieces along edges at a stage meet only where they do on the collar. -/
theorem bandMove_injective {y y' : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false)
    (hy' : y'.2.1 = false) (he : Γ.edge y'.1 = Γ.edge y.1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {w w' : ℝ} (h : G.bandMove L s y w = G.bandMove L s y' w') :
    G.edgeCoord L y (w, 1 / 2, 0) = G.edgeCoord L y' (w', 1 / 2, 0) := by
  classical
  have ht := congrArg Prod.fst h
  have hu := congrArg (fun r : ℝ × ℝ × ℝ => r.2.1) h
  have hz := congrArg (fun r : ℝ × ℝ × ℝ => r.2.2) h
  simp only [bandMove] at ht hu hz
  have hu₀ : ∀ (a : Γ.SidePoint L.mid L.corner) (t : ℝ), (G.edgeCoord L a (t, 1 / 2, 0)).2.1 =
      G.bandFactor L a * (G.pointAcross a - legPosition Γ G.base a.1) ∧
      (G.edgeCoord L a (t, 1 / 2, 0)).2.2 = sheetSign a / 2 := fun a t => by
    constructor <;> simp [edgeCoord, bandFactor, placeAt]
    ring
  rw [(hu₀ y w).1, (hu₀ y' w').1] at hu
  rw [(hu₀ y w).2, (hu₀ y' w').2] at hz
  refine Prod.ext ht (Prod.ext ?_ ?_) <;> simp only [(hu₀ y w).1, (hu₀ y' w').1, (hu₀ y w).2,
    (hu₀ y' w').2]
  all_goals
    obtain ⟨a, ha, had, has, hau, haU⟩ : ∃ a : Γ.SidePoint L.mid L.corner, a.2.1 = false ∧
        a.1 = y.1 ∧ sheetSign a = sheetSign y' ∧
        G.bandFactor L a * (G.pointAcross a - legPosition Γ G.base a.1) =
          G.bandFactor L y' * (G.pointAcross y' - legPosition Γ G.base y'.1) ∧
        G.bandFactor L a * (G.legSlot L a - legPosition Γ G.base a.1) =
          G.bandFactor L y' * (G.legSlot L y' - legPosition Γ G.base y'.1) := by
      rcases (Γ.edge_eq_iff y'.1 y.1).1 he with e | e
      · exact ⟨y', hy', e.symm, rfl, rfl, rfl⟩
      · obtain ⟨hj, hjc, hjs⟩ := joinPoint_mid hy'
        obtain ⟨hf, hs'⟩ := bandFactor_joinPoint (G := G) hy'
        refine ⟨joinPoint y', hjc, by rw [hj, ← e], by simp only [sheetSign, hjs], ?_, ?_⟩
        · rw [hj, hf, G.pointAcross_joinPoint_mid hy']; ring
        · rw [hj]; exact hs'
    rw [← hau, ← haU, had] at hu
    have hf : G.bandFactor L a = G.bandFactor L y := by simp only [bandFactor, had]
    have hf0 : G.bandFactor L y ≠ 0 := by simp only [bandFactor]; split_ifs <;> norm_num
    rw [hf] at hu
    obtain ⟨hpq, hZZ, -, hqq⟩ := upperBlend_injective (G := G) (q := y) (q' := a) (by rw [had])
      hs (Z := sheetSign y / 2) (Z' := sheetSign a / 2)
      (by rcases sheetSign_cases y with e | e <;> norm_num [e])
      (by rcases sheetSign_cases a with e | e <;> norm_num [e]) (fun _ => rfl) (fun _ => rfl)
      (by rw [has]; linear_combination hz)
      (by
        simp only [upperSlot, hy, ha, Bool.false_eq_true, if_false]
        exact mul_left_cancel₀ hf0 (by linear_combination hu))
  · rw [← hau, hqq hy]
  · rw [hZZ, has]

/-- After a chord that leaves on the middle of an edge the piece along the edge goes on as the
chord does, at every stage. -/
theorem bandMap_bandMove_eq_chordMove {z : Γ.SidePoint L.mid L.corner}
    (hy : (L.chord z).2.1 = false) {s w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Ioc (19 / 10 : ℝ) (81 / 40)) :
    G.bandMap (Γ.edge (L.chord z).1) (G.bandMove L s (L.chord z) w) =
      G.vertexMap (Γ.vert z.1) (G.chordMove L s z w) := by
  classical
  have hw₀ : w ∈ window := ⟨hw.1, by linarith [hw.2]⟩
  have hmem := bandMove_mem (G := G) hs hy hw₀
  have hb := bandTime_of_le hw.2
  have hq := squash_mem_Ioo (w ^ 2 - 2)
  have hY : (1 : ℝ) ≤ 1 + squash (w ^ 2 - 2) := by
    have h0 := strictMono_squash.monotone (show (0 : ℝ) ≤ w ^ 2 - 2 by nlinarith [hw.1])
    rw [squash_zero] at h0
    linarith
  have hsign : sheetSign (L.chord z) = sheetSign z := by simp only [sheetSign, L.chord_sheet]
  have hk : G.chordMove L s z w = (G.pointAcross (L.chord z) +
      s * (G.legSlot L (L.chord z) - G.pointAcross (L.chord z)), 1 + squash (w ^ 2 - 2),
      sheetSign (L.chord z) / 2 * (1 - s)) := by
    simp only [chordMove, chordCoord, arch_of_ge (show (1 : ℝ) ≤ w by linarith [hw.1]), chordMiddle,
      chordRadius, chordSlot, chordLift, endShare_eq.2 (show (1 : ℝ) ≤ w by linarith [hw.1]),
      crossShare_of_ge (show (29 : ℝ) / 32 ≤ 1 + squash (w ^ 2 - 2) by linarith),
      flattening_eq_one (Or.inr (show (15 : ℝ) / 16 ≤ 1 + squash (w ^ 2 - 2) by linarith)),
      liftEnd, hy, Bool.false_eq_true, if_false, slotEnd, hsign, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring_nf
  rw [hk]
  by_cases hd : G.tail (Γ.edge (L.chord z).1) = (L.chord z).1
  · rw [G.bandMap_start _ _ hmem
      (by simp only [bandMove, edgeCoord, if_pos hd, hb]; linarith [hq.2]),
      hd, L.chord_vert]
    simp only [bandMove, edgeCoord, bandFactor, placeAt, if_pos hd, hb]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
  · rw [G.bandMap_end _ _ hmem (by simp only [bandMove, edgeCoord, if_neg hd, hb]; linarith [hq.2]),
      flip_tail_of_ne G hd, L.chord_vert]
    simp only [bandMove, edgeCoord, bandFactor, placeAt, if_neg hd, hb]
    refine congrArg _ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring

/-- A chord at a stage does not rise above its top on the collar. -/
theorem chordMove_snd_le (x : Γ.SidePoint L.mid L.corner) {w : ℝ} (hw : w ∈ Icc (-2 : ℝ) 2)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (G.chordMove L s x w).2.1 ≤ 1 + squash 2 := by
  have hsq : (1 / 2 : ℝ) < squash 2 := by
    have := strictMono_squash (show (1 : ℝ) < 2 by norm_num)
    rwa [show squash 1 = 1 / 2 by rw [squash, arctan_one]; field_simp; norm_num] at this
  have hY : (G.chordCoord L x (w, 1 / 2, 0)).2.1 ≤ 1 + squash 2 := by
    have h := arch_snd_le (m := G.chordMiddle L x) (w := w)
      (chordSlope_mul_radius (G := G) x (t := 0) (by norm_num)).1.le
    simp only [chordCoord]
    linarith [strictMono_squash.monotone (h.trans (show w ^ 2 - 2 ≤ 2 by nlinarith [hw.1, hw.2]))]
  have hp := (chordCoord_mem (G := G) x (q := (w, 1 / 2, 0)) (by norm_num) (by norm_num)).2.1
  have hl : ∀ q : Γ.SidePoint L.mid L.corner,
      liftEnd L q (G.chordCoord L x (w, 1 / 2, 0)).2.1 ≤ 1 + squash 2 := fun q => by
    unfold liftEnd
    split_ifs
    · linarith [(loweredHeight_mem hp).2]
    · exact hY
  have hk := endShare_mem w
  have hc : chordLift L x w (G.chordCoord L x (w, 1 / 2, 0)).2.1 ≤ 1 + squash 2 := by
    simp only [chordLift]
    nlinarith [mul_nonneg hk.1 (sub_nonneg.2 (hl (L.chord x))),
      mul_nonneg (sub_nonneg.2 hk.2) (sub_nonneg.2 (hl x))]
  simp only [chordMove]
  nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hc), mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hY)]

/-- A piece along an edge at a stage meets no chord. -/
theorem bandMap_bandMove_ne_chordMove {y x : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w w' : ℝ} (hw : w ∈ Ico (-2 : ℝ) 2)
    (hw' : w' ∈ Ioo (2 : ℝ) (21 / 10)) :
    G.bandMap (Γ.edge y.1) (G.bandMove L s y w') ≠
      G.vertexMap (Γ.vert x.1) (G.chordMove L s x w) := by
  classical
  intro h
  have hwin : ∀ {u : ℝ}, u ∈ Icc (2 : ℝ) (21 / 10) → u ∈ window := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨d, -, -, -, -, hd⟩ := eq_of_bandMap_eq_vertexMap G
    (bandMove_mem (G := G) hs hy (hwin (Ioo_subset_Icc_self hw'))) (chordMove_mem hs x w) h
  have htop := chordMove_snd_le (G := G) x (w := w) ⟨hw.1, hw.2.le⟩ hs
  have h₁ := strictMonoOn_bandTime (hwin ⟨le_rfl, by norm_num⟩)
    (hwin (Ioo_subset_Icc_self hw')) hw'.1
  have h₂ := strictMonoOn_bandTime (hwin (Ioo_subset_Icc_self hw')) (hwin ⟨by norm_num, le_rfl⟩)
    hw'.2
  rw [bandTime_of_le (w := 2) (by norm_num)] at h₁
  rw [bandTime_of_ge (w := 21 / 10) (by norm_num)] at h₂
  norm_num at h₁ h₂
  simp only [bandMove, edgeCoord] at hd
  rcases hd with ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ <;> split_ifs at ha hb <;> linarith

/-- A piece along an edge at a stage meets no roll. -/
theorem bandMap_bandMove_ne_rollMove {y y' : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false)
    (hy' : y'.2.1 = true) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w w' : ℝ} (hw : w ∈ window) :
    G.bandMap (Γ.edge y.1) (G.bandMove L s y w) ≠
      G.vertexMap (Γ.vert y'.1) (G.rollMove L s y' w') := by
  intro h
  obtain ⟨d, hd, -, hX, -, -⟩ := eq_of_bandMap_eq_vertexMap G
    (bandMove_mem (G := G) hs hy hw) (rollMove_mem hs y' hy' w') h
  have hb := abs_le.1 (abs_cos_le_one (turning (rollTime w')))
  have hρ := height_pos (r := 1 / 2) (by norm_num)
  have he := squash_height (r := 1 / 2) (by norm_num)
  have c := strictMono_squash.monotone (show (roll (height (1 / 2)) (rollTime w')).2 ≤
    height (1 / 2) by simp only [roll]; nlinarith)
  have b := strictMono_squash.monotone (show -height (1 / 2) ≤
    (roll (height (1 / 2)) (rollTime w')).2 by simp only [roll]; nlinarith)
  rw [squash_neg, he] at b
  rw [he] at c
  have hfar := quarter_lt_abs_cornerBlend (G := G) hy' hs
    (Z := (G.cornerCoord L y' (w', 1 / 2, 0)).2.2) (d := d) (by
      simp only [cornerCoord]
      rcases sheetSign_cases y' with e | e <;> rw [e, abs_le] <;> constructor <;> linarith) hd
  simp only [rollMove, show (G.cornerCoord L y' (w', 1 / 2, 0)).1 = G.pointAcross y' by
    simp [cornerCoord, placeAt]] at hX
  linarith

/-- **At every stage two times of the moved loop give one point only if they give one point of
the loop on the collar.** -/
theorem collarTube_eq_of_movedLoop_eq {p p' : P} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {θ θ' : ℝ}
    (h : G.movedLoop L p s θ = G.movedLoop L p' s θ') :
    G.collarTube L p (θ, 1 / 2, 0) = G.collarTube L p' (θ', 1 / 2, 0) := by
  have hm := loopOffset_mem θ
  have hm' := loopOffset_mem θ'
  have hwin : ∀ {w : ℝ}, ¬w < 2 → w < 21 / 10 → w ∈ window := fun h₁ h₂ =>
    ⟨by linarith, by linarith⟩
  simp only [movedLoop] at h
  set x := loopPoint L p (loopIndex θ) with hx
  set x' := loopPoint L p' (loopIndex θ') with hx'
  set w := loopOffset θ with hwd
  set w' := loopOffset θ' with hwd'
  have tubeC : ∀ {p : P} {θ : ℝ}, loopOffset θ < 2 → G.collarTube L p (θ, 1 / 2, 0) =
      G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1)
        (G.chordCoord L (loopPoint L p (loopIndex θ)) (loopOffset θ, 1 / 2, 0)) := fun h => by
    simp only [collarTube, if_pos h, chordPiece]
  have tubeR : ∀ {p : P} {θ : ℝ}, ¬loopOffset θ < 2 →
      (L.chord (loopPoint L p (loopIndex θ))).2.1 = true → G.collarTube L p (θ, 1 / 2, 0) =
      G.vertexMap (Γ.vert (L.chord (loopPoint L p (loopIndex θ))).1)
        (G.cornerCoord L (L.chord (loopPoint L p (loopIndex θ))) (loopOffset θ, 1 / 2, 0)) :=
    fun h hc => by simp only [collarTube, if_neg h, gapPiece, if_pos hc]
  have tubeB : ∀ {p : P} {θ : ℝ}, ¬loopOffset θ < 2 →
      ¬(L.chord (loopPoint L p (loopIndex θ))).2.1 = true → G.collarTube L p (θ, 1 / 2, 0) =
      G.bandMap (Γ.edge (L.chord (loopPoint L p (loopIndex θ))).1)
        (G.edgeCoord L (L.chord (loopPoint L p (loopIndex θ))) (loopOffset θ, 1 / 2, 0)) :=
    fun h hc => by simp only [collarTube, if_neg h, gapPiece, if_neg hc]
  have mixed : ∀ {p p' : P} {θ θ' : ℝ}, loopOffset θ < 2 → ¬loopOffset θ' < 2 →
      ¬(L.chord (loopPoint L p' (loopIndex θ'))).2.1 = true →
      G.bandMap (Γ.edge (L.chord (loopPoint L p' (loopIndex θ'))).1)
          (G.bandMove L s (L.chord (loopPoint L p' (loopIndex θ'))) (loopOffset θ')) =
        G.vertexMap (Γ.vert (loopPoint L p (loopIndex θ)).1)
          (G.chordMove L s (loopPoint L p (loopIndex θ)) (loopOffset θ)) →
      G.collarTube L p (θ, 1 / 2, 0) = G.collarTube L p' (θ', 1 / 2, 0) := by
    intro p p' θ θ' h₁ h₂ h₃ he
    have hy : (L.chord (loopPoint L p' (loopIndex θ'))).2.1 = false := by simpa using h₃
    rcases (not_lt.1 h₂).lt_or_eq with h4 | h4
    · exact absurd he (bandMap_bandMove_ne_chordMove hy hs ⟨(loopOffset_mem θ).1, h₁⟩
        ⟨h4, (loopOffset_mem θ').2⟩)
    · rw [tubeC h₁, tubeB h₂ h₃, ← h4]
      set z := loopPoint L p' (loopIndex θ') with hz
      set a := loopPoint L p (loopIndex θ) with ha
      have hd := gapPiece_eq_chordPiece_before (G := G) z (w := 2) (r := 1 / 2) (t := 0)
        (by constructor <;> norm_num) (by norm_num) (by norm_num)
      simp only [gapPiece, if_neg h₃, chordPiece] at hd
      rw [hd]
      have hm2 : G.bandMap (Γ.edge (L.chord z).1) (G.bandMove L s (L.chord z) 2) =
          G.vertexMap (Γ.vert z.1) (G.chordMove L s z 2) :=
        bandMap_bandMove_eq_chordMove hy hs (by constructor <;> norm_num)
      rw [← h4, hm2] at he
      obtain ⟨hv, hc⟩ := (vertexMap_inj G (chordMove_mem hs z 2)
        (chordMove_mem hs a _) he).imp_left Eq.symm
      rw [chordMove_injective hv hs hc, hv]
  by_cases h₁ : w < 2 <;> by_cases h₂ : w' < 2 <;>
    simp only [h₁, h₂, if_true, if_false] at h
  · obtain ⟨hv, hc⟩ :=
      (vertexMap_inj G (chordMove_mem hs x w) (chordMove_mem hs x' w') h).imp_left Eq.symm
    rw [tubeC h₁, tubeC h₂, ← hx, ← hx', ← hwd, ← hwd', chordMove_injective hv hs hc, hv]
  · by_cases h₃ : (L.chord x').2.1 = true
    · rw [if_pos h₃] at h
      obtain ⟨hv, hc⟩ :=
        (vertexMap_inj G (chordMove_mem hs x w) (rollMove_mem hs _ h₃ w') h).imp_left Eq.symm
      rw [tubeC h₁, tubeR h₂ h₃, ← hx, ← hx', ← hwd, ← hwd',
        chordCoord_eq_of_chordMove_eq_rollMove h₃ hv hs (hwin h₂ hm'.2) hc, hv]
    · rw [if_neg h₃] at h
      exact mixed h₁ h₂ h₃ h.symm
  · by_cases h₃ : (L.chord x).2.1 = true
    · rw [if_pos h₃] at h
      obtain ⟨hv, hc⟩ :=
        (vertexMap_inj G (rollMove_mem hs _ h₃ w) (chordMove_mem hs x' w') h).imp_left Eq.symm
      rw [tubeR h₁ h₃, tubeC h₂, ← hx, ← hx', ← hwd, ← hwd',
        chordCoord_eq_of_chordMove_eq_rollMove h₃ hv.symm hs (hwin h₁ hm.2) hc.symm, hv]
    · rw [if_neg h₃] at h
      exact (mixed h₂ h₁ h₃ h).symm
  · by_cases h₃ : (L.chord x).2.1 = true <;> by_cases h₄ : (L.chord x').2.1 = true <;>
      simp only [h₃, h₄, if_true, Bool.false_eq_true, if_false] at h
    · obtain ⟨hv, hc⟩ :=
        (vertexMap_inj G (rollMove_mem hs _ h₃ w) (rollMove_mem hs _ h₄ w') h).imp_left Eq.symm
      rw [tubeR h₁ h₃, tubeR h₂ h₄, ← hx, ← hx', ← hwd, ← hwd',
        rollMove_injective h₃ h₄ hv hs hc, hv]
    · exact absurd h.symm
        (bandMap_bandMove_ne_rollMove (by simpa using h₄) h₃ hs (hwin h₂ hm'.2))
    · exact absurd h
        (bandMap_bandMove_ne_rollMove (by simpa using h₃) h₄ hs (hwin h₁ hm.2))
    · have hy : (L.chord x).2.1 = false := by simpa using h₃
      have hy' : (L.chord x').2.1 = false := by simpa using h₄
      obtain ⟨he, hc⟩ := G.bandMap_inj (bandMove_mem (G := G) hs hy (hwin h₁ hm.2))
        (bandMove_mem (G := G) hs hy' (hwin h₂ hm'.2)) h
      rw [tubeB h₁ h₃, tubeB h₂ h₄, ← hx, ← hx', ← hwd, ← hwd',
        bandMove_injective hy hy' he.symm hs hc, he]

end LatticeConjectures.Skein.ThickGraph
