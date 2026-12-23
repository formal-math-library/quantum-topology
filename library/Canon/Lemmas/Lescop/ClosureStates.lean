/-
The states of a closed braid relative to an arc at the top.
-/
import Canon.Lemmas.Lescop.ArcSum
import Canon.Lemmas.Lescop.ClosurePaths
import Canon.Lemmas.Braid.ClosureDiagram.Components

/-!
# States of a closed braid and paths of covered gaps

For the arc that runs around the closure on a strand, the states of the closure diagram are the
paths of covered gaps from the two gaps along the strand to the two outer gaps, one for each set
of further gaps, so the state sum is `Lescop.topSum`.

* `Lescop.IsColouring`: variables of the darts that follow colours of the strands down the word.
* `Lescop.potentialSum_top`: the state sum at an arc around the closure.
-/

namespace Lescop

open Braid Diagram LinkPoly Finset

variable {n : ℕ} {R : Type*} [CommRing R] {w : List (Fin (n + 1 - 1) × Bool)}

/-- The variables `x` of the darts are the colours of the strands that are `T` at the top. -/
def IsColouring (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (x : Fin w.length × ZMod 4 → Rˣ) : Prop :=
  ∀ j : Fin w.length, x (j, 2) = coloursAfter (w.take j.val) T (Burau.lo (w.get j).1) ∧
    x (j, 1) = coloursAfter (w.take j.val) T (Burau.hi (w.get j).1) ∧
    x (j, 0) = x (j, 2) ∧ x (j, 3) = x (j, 1)

/-- The weights of the corners of a coloured closed braid. -/
theorem potentialWeight_closure {T : Fin (n + 1) → Rˣ} {x : Fin w.length × ZMod 4 → Rˣ}
    (hx : IsColouring w T x) (j : Fin w.length) (k : ZMod 4) :
    potentialWeight (closureDiagram w) (closureOrientation w) x (j, k) =
      cornerWeight (w.get j).2 (coloursAfter (w.take j.val) T (Burau.lo (w.get j).1))
        (coloursAfter (w.take j.val) T (Burau.hi (w.get j).1)) k := by
  obtain ⟨h2, h1, h0, -⟩ := hx j
  have hover : (closureDiagram w).oddOver j = (w.get j).2 := by
    change (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == (w.get j).2) = (w.get j).2
    cases (w.get j).2 <;> decide
  have hsign := sign_closureOrientation w j
  have hout : ∀ i : ZMod 4, (closureOrientation w).out (j, i) = decide (i = 0 ∨ i = 3) :=
    fun i => rfl
  rw [← h2, ← h1, ← h0]
  unfold potentialWeight
  simp only [hover, hsign, hout]
  generalize (w.get j).2 = b
  cases b <;> obtain rfl | rfl | rfl | rfl := zmod_four_cases k <;>
    simp [cornerWeight, show (0 : ZMod 4) - 1 = 3 from rfl, show (2 : ZMod 4) - 1 = 1 from rfl,
      show (3 : ZMod 4) - 1 = 2 from rfl, show (3 : ZMod 4) ≠ 0 from by decide,
      show (2 : ZMod 4) ≠ 0 from by decide, show (1 : ZMod 4) ≠ 0 from by decide,
      show (2 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 1 from by decide,
      show (2 : ZMod 4) ≠ 3 from by decide, show (1 : ZMod 4) ≠ 3 from by decide,
      show (3 : ZMod 4) ≠ 2 from by decide] <;>
    rfl

/-! ### A gap without letters -/

/-- A gap without letters keeps its column. -/
theorem gapMatrix_of_midCount_eq_zero : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ) {g : Fin (n + 2)}, midCount w g = 0 →
      ∀ h, gapMatrix w T h g = if h = g then 1 else 0
  | [], T, g, _, h => by rw [gapMatrix, Matrix.one_apply]
  | a :: w, T, g, hg, h => by
    have hK : midCount (a :: w) g = (if midGap a.1 = g then 1 else 0) + midCount w g :=
      midsBefore_cons a w g w.length
    rw [hK] at hg
    have hne : g ≠ midGap a.1 := fun e => by rw [if_pos e.symm] at hg; omega
    rw [gapMatrix, mul_gapLetter_of_ne _ _ _ hne,
      gapMatrix_of_midCount_eq_zero w _ (by omega)]

/-- With an inner gap without letters the sums vanish. -/
theorem topSum_eq_zero_of_midCount_eq_zero (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1))
    {g : Fin (n + 2)} (h0 : g ≠ 0) (hl : g ≠ Fin.last (n + 1)) (hg : midCount w g = 0) :
    topSum w T p = 0 := by
  rw [topSum_eq_det, Matrix.det_eq_zero_of_column_eq_zero g, mul_zero]
  intro h
  rw [withColumns_of_ne _ _ _ h0 hl, Matrix.sub_apply, gapMatrix_of_midCount_eq_zero w T hg,
    Matrix.one_apply, sub_self]

/-- A position without crossings leaves an inner gap without letters. -/
theorem exists_midCount_eq_zero_of_not_touches (hw : 0 < w.length) {q : Fin (n + 1)}
    (hq : ∀ j, ¬ Touches w q.val j) :
    ∃ g : Fin (n + 2), g ≠ 0 ∧ g ≠ Fin.last (n + 1) ∧ midCount w g = 0 := by
  have hn := (w.get ⟨0, hw⟩).1.isLt
  have hzero : ∀ g : Fin (n + 2), (g.val = q.val ∨ g.val = q.val + 1) → midCount w g = 0 := by
    intro g hg
    rw [midCount, ← midsBefore_eq_of_forall g (Nat.zero_le _) le_rfl]
    · simp [midsBefore]
    · intro m _ _ e
      have := congrArg Fin.val e
      simp only [midGap] at this
      exact hq m (by unfold Touches; omega)
  rcases Nat.eq_zero_or_pos q.val with h | h
  · refine ⟨q.succ, Fin.succ_ne_zero q, fun e => ?_, hzero _ (Or.inr (Fin.val_succ q))⟩
    have := congrArg Fin.val e
    simp only [Fin.val_succ, Fin.val_last] at this
    omega
  · refine ⟨q.castSucc, fun e => ?_, (Fin.castSucc_lt_last q).ne, hzero _ (Or.inl rfl)⟩
    have := congrArg Fin.val e
    simp only [Fin.val_castSucc, Fin.val_zero] at this
    omega

/-- With an inner gap without letters there is no state. -/
theorem not_isPotentialState_of_midCount_eq_zero (hq : ∀ q : Fin (n + 1), ∃ j, Touches w q.val j)
    {g : Fin (n + 2)} (h0 : g ≠ 0) (hl : g ≠ Fin.last (n + 1)) (hg : midCount w g = 0)
    (b : (closureDiagram w).Dart) (s : Fin w.length → ZMod 4) :
    ¬ IsPotentialState (closureDiagram w) b s := by
  intro hs
  classical
  -- the labels of all darts are at most two more than the crossings
  set L := (univ : Finset (Fin w.length × ZMod 4)).image (faceLabel w) with hL
  have hup : L.card ≤ w.length + 2 := by
    have hsub : L ⊆ insert (faceLabel w b) (insert (faceLabel w ((closureDiagram w).edge b))
        (univ.image fun c => faceLabel w (c, s c))) := by
      intro l hl
      obtain ⟨d, -, rfl⟩ := mem_image.1 hl
      simp only [mem_insert, mem_image, mem_univ, true_and]
      rcases hs.2.2 d with h | h | ⟨c, h⟩
      · exact Or.inl (faceLabel_of_sameFace h)
      · exact Or.inr (Or.inl (faceLabel_of_sameFace h))
      · exact Or.inr (Or.inr ⟨c, (faceLabel_of_sameFace h).symm⟩)
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ?_))))
    exact card_image_le.trans (by simp)
  -- the corners above the crossings and four further corners have different labels
  obtain ⟨jl, hjl⟩ := hq ⟨g.val - 1, by omega⟩
  obtain ⟨jr, hjr⟩ := hq ⟨g.val, by
    have : g.val ≠ n + 1 := fun e => hl (Fin.ext e)
    omega⟩
  obtain ⟨jz, hjz⟩ := hq 0
  obtain ⟨je, hje⟩ := hq (Fin.last n)
  have hg0 : g.val ≠ 0 := fun e => h0 (Fin.ext e)
  have hnot : ∀ m : Fin w.length, (w.get m).1.val + 1 ≠ g.val := fun m e => by
    have := midsBefore_lt_midCount m
    rw [show midGap (w.get m).1 = g from Fin.ext e, hg] at this
    omega
  have hl1 : (w.get jl).1.val + 2 = g.val := by
    have := hnot jl
    unfold Touches at hjl
    simp only at hjl
    omega
  have hr1 : (w.get jr).1.val = g.val := by
    have := hnot jr
    unfold Touches at hjr
    simp only at hjr
    omega
  have hz1 : (w.get jz).1.val = 0 := by
    unfold Touches at hjz
    simp only [Fin.val_zero] at hjz
    omega
  have he1 : (w.get je).1.val + 1 = n := by
    have := (w.get je).1.isLt
    unfold Touches at hje
    simp only [Fin.val_last] at hje
    omega
  let f : Fin w.length ⊕ Fin 4 → Fin w.length × ZMod 4 :=
    Sum.elim (fun j => (j, 2)) ![(jl, 1), (jr, 3), (jz, 3), (je, 1)]
  have hinj : Function.Injective fun i => faceLabel w (f i) := by
    intro i i' h
    have hgap : cornerGap (w.get (f i).1).1 (f i).2 = cornerGap (w.get (f i').1).1 (f i').2 :=
      congrArg Prod.fst h
    have hside := congrArg (fun x => x.2.2) h
    have key : ∀ (j : Fin w.length) (m : Fin w.length),
        faceLabel w (j, 2) = faceLabel w (m, 2) → j = m := by
      intro j m h
      have hgl : midGap (w.get j).1 = midGap (w.get m).1 := congrArg Prod.fst h
      have hc := congrArg (fun x => x.2.1) h
      simp only [faceLabel, show (2 : ZMod 4) ≠ 0 from by decide, if_false, add_zero] at hc
      rw [show cornerGap (w.get j).1 2 = midGap (w.get j).1 from rfl,
        show cornerGap (w.get m).1 2 = midGap (w.get m).1 from rfl,
        Nat.mod_eq_of_lt (midsBefore_lt_midCount j), Nat.mod_eq_of_lt (midsBefore_lt_midCount m),
        ← hgl] at hc
      exact midsBefore_injective hgl hc
    have v1 : cornerGap (w.get jl).1 1 = g := Fin.ext hl1
    have v2 : cornerGap (w.get jr).1 3 = g := Fin.ext hr1
    have v3 : cornerGap (w.get jz).1 3 = 0 := Fin.ext hz1
    have v4 : cornerGap (w.get je).1 1 = Fin.last (n + 1) :=
      Fin.ext (show (w.get je).1.val + 2 = n + 1 by omega)
    have hlr : (faceLabel w (jl, 1)).2.2 ≠ (faceLabel w (jr, 3)).2.2 := by
      simp [-List.get_eq_getElem, faceLabel, v1, hg,
        show (3 : ZMod 4) ≠ 1 from by decide]
    have hinner : ∀ (m : Fin w.length) (i : Fin 4),
        cornerGap (w.get (f (Sum.inl m)).1).1 (f (Sum.inl m)).2 ≠
          cornerGap (w.get (f (Sum.inr i)).1).1 (f (Sum.inr i)).2 := by
      intro m i e
      change midGap (w.get m).1 = _ at e
      have h1 := midGap_ne (w.get m).1
      have h2 : midGap (w.get m).1 ≠ g := fun e => hnot m (congrArg Fin.val e)
      fin_cases i
      · exact h2 (e.trans v1)
      · exact h2 (e.trans v2)
      · exact h1.1 (e.trans v3)
      · exact h1.2 (e.trans v4)
    rcases i with j | i <;> rcases i' with m | i'
    · exact congrArg Sum.inl (key j m h)
    · exact absurd hgap (hinner j i')
    · exact absurd hgap.symm (hinner m i)
    · have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := last_ne_zero'.symm
      fin_cases i <;> fin_cases i'
      all_goals first
        | rfl
        | exact absurd hside hlr
        | exact absurd hside.symm hlr
        | exact absurd (v1.symm.trans (hgap.trans v3)) h0
        | exact absurd (v1.symm.trans (hgap.trans v4)) hl
        | exact absurd (v2.symm.trans (hgap.trans v3)) h0
        | exact absurd (v2.symm.trans (hgap.trans v4)) hl
        | exact absurd (v1.symm.trans (hgap.symm.trans v3)) h0
        | exact absurd (v1.symm.trans (hgap.symm.trans v4)) hl
        | exact absurd (v2.symm.trans (hgap.symm.trans v3)) h0
        | exact absurd (v2.symm.trans (hgap.symm.trans v4)) hl
        | exact absurd (v3.symm.trans (hgap.trans v4)) hne
        | exact absurd (v3.symm.trans (hgap.symm.trans v4)) hne
  have hdown : w.length + 4 ≤ L.card := by
    refine le_trans (le_of_eq ?_) (card_le_card (s := univ.image fun i => faceLabel w (f i))
      fun l hl => ?_)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hl
      exact mem_image_of_mem _ (mem_univ _)
  omega

/-! ### States and balanced choices -/

/-- The class of a dart: its gap and the count modulo the total. -/
def gapClass (w : List (Fin (n + 1 - 1) × Bool)) (d : Fin w.length × ZMod 4) : Fin (n + 2) × ℕ :=
  ((faceLabel w d).1, (faceLabel w d).2.1)

/-- When every inner gap has a letter the classes tell the faces apart. -/
theorem sameFace_iff_gapClass (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) →
    midCount w g ≠ 0) (d e : Fin w.length × ZMod 4) :
    SameFace (closureDiagram w) d e ↔ gapClass w d = gapClass w e := by
  have hside : ∀ d : Fin w.length × ZMod 4,
      (faceLabel w d).2.2 = decide ((faceLabel w d).1 = Fin.last (n + 1)) := by
    rintro ⟨j, k⟩
    have hlt := (w.get j).1.isLt
    refine decide_eq_decide.2 ⟨fun ⟨hK0, hk⟩ => ?_, fun hg => ?_⟩
    · by_contra hg
      refine hK _ (fun e => ?_) hg hK0
      have hk' : k = 1 := hk
      subst hk'
      exact absurd (show (w.get j).1.val + 2 = 0 from congrArg Fin.val e) (by omega)
    · change cornerGap (w.get j).1 k = Fin.last (n + 1) at hg
      have hv := congrArg Fin.val hg
      refine ⟨?_, ?_⟩
      · change midCount w (cornerGap (w.get j).1 k) = 0
        rw [hg, midCount, ← midsBefore_eq_of_forall _ (Nat.zero_le _) le_rfl
          fun m _ _ => (midGap_ne _).2]
        simp [midsBefore]
      · obtain rfl | rfl | rfl | rfl := zmod_four_cases k
        · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
        · rfl
        · exact absurd (show (w.get j).1.val + 1 = n + 1 from hv) (by omega)
        · exact absurd (show (w.get j).1.val = n + 1 from hv) (by omega)
  rw [sameFace_iff_faceLabel hK]
  refine ⟨fun h => by rw [gapClass, gapClass, h], fun h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext h1 (Prod.ext h2 ((hside d).trans ((congrArg
    (fun g => decide (g = Fin.last (n + 1))) h1).trans (hside e).symm)))

/-- The count of a dart is at most the total. -/
theorem midsBefore_dartLevel_le (g : Fin (n + 2)) (d : Fin w.length × ZMod 4) :
    midsBefore w g (dartLevel d) ≤ midCount w g := by
  refine midsBefore_mono g ?_ le_rfl
  have := d.1.isLt
  unfold dartLevel
  split_ifs <;> omega

/-- The outer gaps have no letters. -/
theorem midCount_outer (g : Fin (n + 2)) (hg : g = 0 ∨ g = Fin.last (n + 1)) :
    midCount w g = 0 := by
  rw [midCount, ← midsBefore_eq_of_forall g (Nat.zero_le _) le_rfl fun m _ _ => ?_]
  · simp [midsBefore]
  · rcases hg with rfl | rfl
    exacts [(midGap_ne _).1, (midGap_ne _).2]

/-- The two gaps along a strand and the two outer gaps, split. -/
theorem mem_arcGaps {p : Fin (n + 1)} {g : Fin (n + 2)} :
    g ∈ arcGaps p ↔ g = 0 ∨ g = Fin.last (n + 1) ∨ g = p.castSucc ∨ g = p.succ := by
  simp [arcGaps]

/-- The classes of the two sides of the arc around the closure below the last letter. -/
theorem gapClass_top {j : Fin w.length} {p : Fin (n + 1)} (hlast : j.val + 1 = w.length)
    (hj : Touches w p.val j) :
    gapClass w (j, dartAt w j p.val true) = (p.castSucc, 0) ∧
      gapClass w (closureEdge w (j, dartAt w j p.val true)) = (p.succ, 0) := by
  have hnext := isCyclicNext_nextLetterAt w hj
  have hgap : cornerGap (w.get j).1 (dartAt w j p.val true) = p.castSucc := by
    rcases hj with h | h
    · rw [show dartAt w j p.val true = 3 from (if_pos h).trans (if_pos rfl)]
      exact Fin.ext h.symm
    · rw [show dartAt w j p.val true = 0 from (if_neg (by omega)).trans (if_pos rfl)]
      exact Fin.ext h.symm
  refine ⟨Prod.ext hgap ?_, ?_⟩
  · change midsBefore w (cornerGap (w.get j).1 (dartAt w j p.val true))
      (j.val + if dartAt w j p.val true = 0 then 1 else 0) %
        midCount w (cornerGap (w.get j).1 (dartAt w j p.val true)) = 0
    rw [hgap]
    split_ifs with hd
    · rw [hlast]
      exact Nat.mod_self _
    · have hp : p.val = (w.get j).1.val := by
        rcases hj with h | h
        · exact h
        · exact absurd ((if_neg (by omega)).trans (if_pos rfl)) hd
      have hne : midGap (w.get j).1 ≠ p.castSucc := fun e => by
        have := congrArg Fin.val e
        simp only [midGap, Fin.val_castSucc] at this
        omega
      have := midsBefore_succ p.castSucc j.isLt
      rw [if_neg hne, add_zero, hlast] at this
      rw [add_zero, ← this]
      exact Nat.mod_self _
  · rw [closureEdge_below hj hnext]
    obtain ⟨hk, ⟨hlt, -⟩ | ⟨-, -, hbefore⟩⟩ := hnext
    · have := (nextLetterAt w p.val j).isLt
      exact absurd hlt (by rw [Fin.lt_def]; omega)
    set k := nextLetterAt w p.val j
    have hgap : cornerGap (w.get k).1 (dartAt w k p.val false) = p.succ ∧
        dartAt w k p.val false ≠ 0 := by
      rcases hk with h | h
      · rw [show dartAt w k p.val false = 2 from (if_pos h).trans (if_neg Bool.false_ne_true)]
        exact ⟨Fin.ext (show (w.get k).1.val + 1 = p.val + 1 by omega), by decide⟩
      · rw [show dartAt w k p.val false = 1 from
          (if_neg (by omega)).trans (if_neg Bool.false_ne_true)]
        exact ⟨Fin.ext (show (w.get k).1.val + 2 = p.val + 1 by omega), by decide⟩
    refine Prod.ext hgap.1 ?_
    change midsBefore w (cornerGap (w.get k).1 (dartAt w k p.val false))
      (k.val + if dartAt w k p.val false = 0 then 1 else 0) %
        midCount w (cornerGap (w.get k).1 (dartAt w k p.val false)) = 0
    rw [hgap.1, if_neg hgap.2, add_zero,
      ← midsBefore_eq_of_forall p.succ (Nat.zero_le _) k.isLt.le fun m _ hm e => ?_]
    · simp [midsBefore]
    · have := congrArg Fin.val e
      simp only [midGap, Fin.val_succ] at this
      exact hbefore m hm (Or.inl (by omega))

/-- The number of crossings whose chosen corner has a given class. -/
def classCount (w : List (Fin (n + 1 - 1) × Bool)) (s : Fin w.length → ZMod 4)
    (l : Fin (n + 2) × ℕ) : ℕ :=
  (univ.filter fun j => gapClass w (j, s j) = l).card

/-- The classes as segments: the first and the last segment of a gap form one class. -/
theorem classCount_eq (s : Fin w.length → ZMod 4) (g : Fin (n + 2)) (c : ℕ) :
    classCount w s (g, c) =
      if midCount w g = 0 then (if c = 0 then segmentCount w s g 0 else 0)
      else if c < midCount w g then
        segmentCount w s g c + (if c = 0 then segmentCount w s g (midCount w g) else 0)
      else 0 := by
  rw [classCount, card_filter]
  have key : ∀ j : Fin w.length, gapClass w (j, s j) = (g, c) ↔
      cornerGap (w.get j).1 (s j) = g ∧
        midsBefore w g (dartLevel (j, s j)) % midCount w g = c := fun j => by
    refine Prod.ext_iff.trans (and_congr_right fun hg => ?_)
    change cornerGap (w.get j).1 (s j) = g at hg
    subst hg
    rfl
  split_ifs with hK hc hc hc0
  · subst hc
    refine sum_congr rfl fun j _ => if_congr ((key j).trans (and_congr_right fun _ => ?_)) rfl rfl
    have := midsBefore_dartLevel_le g (j, s j)
    rw [hK] at this ⊢
    simp [Nat.le_zero.1 this]
  · refine sum_eq_zero fun j _ => if_neg fun h => hc ?_
    obtain ⟨-, h⟩ := (key j).1 h
    have := midsBefore_dartLevel_le g (j, s j)
    rw [hK] at this h
    simpa [Nat.le_zero.1 this] using h.symm
  · subst hc0
    rw [segmentCount, segmentCount, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := midsBefore_dartLevel_le g (j, s j)
    rw [if_congr (key j) rfl rfl]
    by_cases h : cornerGap (w.get j).1 (s j) = g
    · simp only [h, true_and]
      rcases lt_or_eq_of_le this with h' | h'
      · rw [Nat.mod_eq_of_lt h', if_neg h'.ne, add_zero]
      · rw [h', Nat.mod_self, if_pos rfl, if_neg (Ne.symm (by omega)), if_pos rfl, zero_add]
    · simp [-List.get_eq_getElem, h]
  · rw [segmentCount, add_zero]
    refine sum_congr rfl fun j _ => if_congr ((key j).trans (and_congr_right fun _ => ?_)) rfl rfl
    have := midsBefore_dartLevel_le g (j, s j)
    rcases lt_or_eq_of_le this with h' | h'
    · rw [Nat.mod_eq_of_lt h']
    · rw [h', Nat.mod_self]
      omega
  · refine sum_eq_zero fun j _ => if_neg fun h => hc ?_
    rw [← ((key j).1 h).2]
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hK)

/-- **The states are the choices whose classes are each chosen once.** -/
theorem isPotentialState_iff_classCount (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) →
    midCount w g ≠ 0) {j : Fin w.length} {p : Fin (n + 1)} (hlast : j.val + 1 = w.length)
    (hj : Touches w p.val j) (s : Fin w.length → ZMod 4) :
    IsPotentialState (closureDiagram w) (j, dartAt w j p.val true) s ↔
      ∀ g c, (c < midCount w g ∨ c = 0) → classCount w s (g, c) +
        (if c = 0 ∧ (g = p.castSucc ∨ g = p.succ) then 1 else 0) = 1 := by
  obtain ⟨hb, he⟩ := gapClass_top hlast hj
  set b : Fin w.length × ZMod 4 := (j, dartAt w j p.val true) with hbdef
  have hmem : ∀ d, gapClass w d = gapClass w b ∨ gapClass w d = gapClass w (closureEdge w b) ↔
      (gapClass w d).2 = 0 ∧ ((gapClass w d).1 = p.castSucc ∨ (gapClass w d).1 = p.succ) :=
    fun d => by
      rw [hb, he, Prod.ext_iff, Prod.ext_iff]
      tauto
  have hvalid : ∀ d, (gapClass w d).2 < midCount w (gapClass w d).1 ∨ (gapClass w d).2 = 0 := by
    intro d
    change _ % midCount w (cornerGap _ _) < midCount w (cornerGap _ _) ∨ _
    rcases Nat.eq_zero_or_pos (midCount w (cornerGap (w.get d.1).1 d.2)) with h | h
    · right
      change midsBefore w _ _ % _ = 0
      have := midsBefore_dartLevel_le (cornerGap (w.get d.1).1 d.2) d
      rw [h] at this ⊢
      simpa [dartLevel] using this
    · exact Or.inl (Nat.mod_lt _ h)
  have hex : ∀ g c, (c < midCount w g ∨ c = 0) → ∃ d, gapClass w d = (g, c) := by
    intro g c hc
    by_cases hg : g = 0 ∨ g = Fin.last (n + 1)
    · obtain rfl : c = 0 := by rw [midCount_outer g hg] at hc; omega
      have hn := (w.get j).1.isLt
      obtain ⟨q, hq, k, hk⟩ : ∃ q : Fin (n + 1), (g = 0 ∧ q.val = 0 ∨
          g = Fin.last (n + 1) ∧ q.val = n) ∧ ∃ k, Touches w q.val k := by
        rcases hg with rfl | rfl
        · refine ⟨0, Or.inl ⟨rfl, rfl⟩, ?_⟩
          by_contra hne
          obtain ⟨g', a1, a2, a3⟩ :=
            exists_midCount_eq_zero_of_not_touches j.pos (not_exists.1 hne)
          exact hK g' a1 a2 a3
        · refine ⟨Fin.last n, Or.inr ⟨rfl, rfl⟩, ?_⟩
          by_contra hne
          obtain ⟨g', a1, a2, a3⟩ :=
            exists_midCount_eq_zero_of_not_touches j.pos (not_exists.1 hne)
          exact hK g' a1 a2 a3
      refine ⟨(k, if q.val = 0 then 3 else 1), Prod.ext ?_ ?_⟩
      · change cornerGap (w.get k).1 _ = g
        have hlt := (w.get k).1.isLt
        rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
        · rw [if_pos hq]
          refine Fin.ext (show (w.get k).1.val = 0 from ?_)
          unfold Touches at hk; omega
        · rw [if_neg (by omega)]
          refine Fin.ext (show (w.get k).1.val + 2 = n + 1 from ?_)
          unfold Touches at hk; omega
      · change _ % _ = 0
        rw [show cornerGap (w.get k).1 (if q.val = 0 then 3 else 1) = g from ?_,
          midCount_outer g hg, Nat.mod_zero]
        · exact Nat.le_zero.1
            ((midsBefore_dartLevel_le (w := w) g (k, _)).trans (midCount_outer g hg).le)
        · have hlt := (w.get k).1.isLt
          rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
          · rw [if_pos hq]
            refine Fin.ext (show (w.get k).1.val = 0 from ?_)
            unfold Touches at hk; omega
          · rw [if_neg (by omega)]
            refine Fin.ext (show (w.get k).1.val + 2 = n + 1 from ?_)
            unfold Touches at hk; omega
    · rw [not_or] at hg
      have hc' : c < midCount w g := by have := hK g hg.1 hg.2; omega
      -- some letter of the gap has this count
      have : ∀ t, t ≤ w.length → c < midsBefore w g t →
          ∃ l : Fin w.length, midGap (w.get l).1 = g ∧ midsBefore w g l.val = c := by
        intro t
        induction t with
        | zero => intro _ h; simp [midsBefore] at h
        | succ t ih =>
          intro ht h
          by_cases h' : c < midsBefore w g t
          · exact ih (by omega) h'
          · rw [midsBefore_succ g (by omega)] at h
            split_ifs at h with hm
            · exact ⟨⟨t, by omega⟩, hm, show midsBefore w g t = c by omega⟩
            · omega
      obtain ⟨l, hl, hlc⟩ := this w.length le_rfl hc'
      refine ⟨(l, 2), Prod.ext hl ?_⟩
      change midsBefore w (cornerGap (w.get l).1 2) (l.val + if (2 : ZMod 4) = 0 then 1 else 0) %
        midCount w (cornerGap (w.get l).1 2) = c
      rw [show cornerGap (w.get l).1 2 = g from hl, if_neg (by decide), add_zero, hlc,
        Nat.mod_eq_of_lt hc']
  change ((∀ c : Fin w.length, ¬ SameFace (closureDiagram w) (c, s c) b ∧
      ¬ SameFace (closureDiagram w) (c, s c) (closureEdge w b)) ∧
    (∀ c c' : Fin w.length, SameFace (closureDiagram w) (c, s c) (c', s c') → c = c') ∧
    ∀ d : Fin w.length × ZMod 4, SameFace (closureDiagram w) d b ∨
      SameFace (closureDiagram w) d (closureEdge w b) ∨
      ∃ c : Fin w.length, SameFace (closureDiagram w) d (c, s c)) ↔ _
  have hsf := sameFace_iff_gapClass hK
  constructor
  · rintro ⟨h1, h2, h3⟩ g c hc
    obtain ⟨d, hd⟩ := hex g c hc
    have hm := hmem d
    rw [hd] at hm
    split_ifs with hx
    · rw [classCount, card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ?_)]
      rcases (hd ▸ hm.2 hx : (g, c) = gapClass w b ∨ (g, c) = gapClass w (closureEdge w b))
        with h | h
      · exact (h1 i).1 ((hsf _ _).2 (hi.trans h))
      · exact (h1 i).2 ((hsf _ _).2 (hi.trans h))
    · obtain ⟨i, hi⟩ : ∃ i, gapClass w d = gapClass w (i, s i) := by
        rcases h3 d with h | h | h
        · exact absurd (hm.1 (Or.inl (hd.symm.trans ((hsf _ _).1 h)))) hx
        · exact absurd (hm.1 (Or.inr (hd.symm.trans ((hsf _ _).1 h)))) hx
        · exact h.imp fun i => (hsf _ _).1
      rw [add_zero, classCount, card_eq_one]
      refine ⟨i, eq_singleton_iff_unique_mem.2 ⟨by simp [← hi, hd], fun i' hi' => ?_⟩⟩
      exact h2 i' i ((hsf _ _).2 ((mem_filter.1 hi').2.trans (hd.symm.trans hi)))
  · intro h
    have hge : ∀ i, 1 ≤ classCount w s (gapClass w (i, s i)) :=
      fun i => card_pos.2 ⟨i, by simp⟩
    refine ⟨fun i => ?_, fun i i' hii => ?_, fun d => ?_⟩
    · rw [← not_or]
      intro hx
      replace hx := (hmem _).1 (hx.imp (hsf _ _).1 (hsf _ _).1)
      have := h _ _ (hvalid (i, s i))
      split_ifs at this with hh
      · have h2 : 1 ≤ classCount w s ((gapClass w (i, s i)).1, (gapClass w (i, s i)).2) := hge i
        omega
      · exact hh hx
    · replace hii := (hsf _ _).1 hii
      by_contra hne
      have h2 : 2 ≤ classCount w s (gapClass w (i, s i)) := by
        rw [← card_pair hne]
        exact card_le_card fun m hm => by
          rcases mem_insert.1 hm with rfl | hm
          · simp
          · rw [mem_singleton.1 hm]
            exact mem_filter.2 ⟨mem_univ _, hii.symm⟩
      have := h _ _ (hvalid (i, s i))
      change classCount w s (gapClass w (i, s i)) + _ = 1 at this
      omega
    · refine (or_iff_not_imp_left.2 fun hx => ?_ : (SameFace (closureDiagram w) d b ∨
        SameFace (closureDiagram w) d (closureEdge w b)) ∨ _).elim
          (fun h => h.imp_right Or.inl) (fun h => Or.inr (Or.inr h))
      replace hx := fun h' => hx (((hmem d).2 h').imp (hsf _ _).2 (hsf _ _).2)
      have := h _ _ (hvalid d)
      rw [if_neg hx, add_zero] at this
      obtain ⟨i, hi⟩ := card_pos.1 (show 0 < classCount w s (gapClass w d) by
        change 0 < classCount w s ((gapClass w d).1, (gapClass w d).2); omega)
      exact ⟨i, (hsf _ _).2 (mem_filter.1 hi).2.symm⟩

/-- **The balanced choices are the states with their one set of further gaps.** -/
theorem isBalanced_iff (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) →
    midCount w g ≠ 0) {j : Fin w.length} {p : Fin (n + 1)} (hlast : j.val + 1 = w.length)
    (hj : Touches w p.val j) (s : Fin w.length → ZMod 4) {S : Finset (Fin (n + 2))}
    (hS : S ⊆ (arcGaps p)ᶜ) :
    IsBalanced w s ({p.castSucc, p.succ} ∪ S) ({0, Fin.last (n + 1)} ∪ S) ↔
      IsPotentialState (closureDiagram w) (j, dartAt w j p.val true) s ∧
        S = (arcGaps p)ᶜ.filter fun g => segmentCount w s g (midCount w g) = 1 := by
  rw [isPotentialState_iff_classCount hK hlast hj]
  have hS' : ∀ g ∈ S, g ≠ 0 ∧ g ≠ Fin.last (n + 1) ∧ g ≠ p.castSucc ∧ g ≠ p.succ := fun g hg => by
    simpa [arcGaps, not_or] using mem_compl.1 (hS hg)
  constructor
  · intro h
    refine ⟨fun g c hc => ?_, ?_⟩
    · rw [classCount_eq]
      by_cases hg : g = 0 ∨ g = Fin.last (n + 1)
      · have hK0 := midCount_outer (w := w) g hg
        obtain rfl : c = 0 := by omega
        have h0 := h g 0 (Nat.zero_le _)
        rw [if_pos hK0, if_pos rfl]
        have hgS : g ∉ S := fun e => (hg.elim (hS' g e).1 (hS' g e).2.1)
        rw [hK0, if_neg (lt_irrefl _)] at h0
        simp only [mem_union, mem_insert, mem_singleton, hgS, or_false, hg, if_true] at h0
        simpa using h0
      · rw [not_or] at hg
        have hK0 := hK g hg.1 hg.2
        have hc' : c < midCount w g := by omega
        rw [if_neg hK0, if_pos hc']
        have hcc := h g c hc'.le
        rw [if_pos hc'] at hcc
        by_cases hc0 : c = 0
        · subst hc0
          have hKK := h g (midCount w g) le_rfl
          rw [if_neg (lt_irrefl _), if_neg fun e => hK0 e.1] at hKK
          simp only [mem_union, mem_insert, mem_singleton, hg.1, hg.2, false_or, true_and,
            if_true] at hcc hKK ⊢
          by_cases hgS : g ∈ S
          · obtain ⟨-, -, a3, a4⟩ := hS' g hgS
            simp [hgS, a3, a4] at hcc hKK ⊢
            omega
          · simp [hgS] at hcc hKK ⊢
            omega
        · simp [hc0] at hcc ⊢
          omega
    · ext g
      simp only [mem_filter, mem_compl, mem_arcGaps, not_or]
      refine ⟨fun hg => ⟨hS' g hg, ?_⟩, fun hg => ?_⟩
      · have hKK := h g (midCount w g) le_rfl
        rw [if_neg (lt_irrefl _), if_neg fun e => hK g (hS' g hg).1 (hS' g hg).2.1 e.1,
          if_pos (mem_union_right _ hg)] at hKK
        simpa using hKK
      · have hKK := h g (midCount w g) le_rfl
        rw [if_neg (lt_irrefl _), if_neg fun e => hK g hg.1.1 hg.1.2.1 e.1, hg.2] at hKK
        by_contra hgS
        rw [if_neg] at hKK
        · omega
        · simp [hgS, hg.1.1, hg.1.2.1]
  · rintro ⟨h, rfl⟩ g c hc
    have hcc := h g c
    rw [classCount_eq] at hcc
    by_cases hg : g = 0 ∨ g = Fin.last (n + 1)
    · have hK0 := midCount_outer (w := w) g hg
      obtain rfl : c = 0 := by omega
      have hcc := hcc (Or.inr rfl)
      rw [if_pos hK0, if_pos rfl] at hcc
      rw [hK0, if_neg (lt_irrefl _)]
      rcases hg with rfl | rfl <;>
        simp [mem_arcGaps] at hcc ⊢ <;> exact hcc
    · rw [not_or] at hg
      have hK0 := hK g hg.1 hg.2
      have hzero := h g 0 (Or.inr rfl)
      rw [classCount_eq, if_neg hK0, if_pos (by omega : 0 < midCount w g), if_pos rfl] at hzero
      simp only [true_and] at hzero
      simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_compl, mem_arcGaps, hg.1,
        hg.2, false_or]
      rcases lt_or_eq_of_le hc with hlt | rfl
      · have hcc := hcc (Or.inl hlt)
        rw [if_neg hK0, if_pos hlt] at hcc
        rw [if_pos hlt]
        by_cases hc0 : c = 0
        · subst hc0
          by_cases hx : g = p.castSucc ∨ g = p.succ
          · simp [hx] at hzero ⊢
            omega
          · simp [hx] at hzero ⊢
            split_ifs <;> omega
        · simp [hc0] at hcc ⊢
          omega
      · rw [if_neg (lt_irrefl _)]
        by_cases hx : g = p.castSucc ∨ g = p.succ
        · simp [hx, hK0] at hzero ⊢
          omega
        · simp [hx, hK0] at hzero ⊢
          split_ifs <;> omega

/-- **The state sum at the arc around the closure below the last letter.** -/
theorem potentialSum_top {T : Fin (n + 1) → Rˣ} {x : Fin w.length × ZMod 4 → Rˣ}
    (hx : IsColouring w T x) {j : Fin w.length} {p : Fin (n + 1)}
    (hlast : j.val + 1 = w.length) (hj : Touches w p.val j) :
    potentialSum (closureDiagram w) (closureOrientation w) x
      (Sum.inl (j, dartAt w j p.val true)) = topSum w T p := by
  classical
  unfold potentialSum
  dsimp only
  split_ifs with hloops
  swap
  · obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), ∀ i, ¬ Touches w q.val i := by
      by_contra hne
      simp only [not_exists, not_forall, not_not] at hne
      refine hloops ?_
      rw [loops_closureDiagram_eq_natCard, Nat.card_eq_zero]
      exact Or.inl ⟨fun q => by obtain ⟨i, hi⟩ := hne q.1; exact q.2 i hi⟩
    obtain ⟨g, h0, hl, hg⟩ := exists_midCount_eq_zero_of_not_touches j.pos hq
    exact (topSum_eq_zero_of_midCount_eq_zero T p h0 hl hg).symm
  by_cases hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) → midCount w g ≠ 0
  swap
  · push Not at hK
    obtain ⟨g, h0, hl, hg⟩ := hK
    rw [topSum_eq_zero_of_midCount_eq_zero T p h0 hl hg]
    refine sum_eq_zero fun s _ => if_neg (not_isPotentialState_of_midCount_eq_zero ?_ h0 hl hg _ s)
    intro q
    by_contra hne
    rw [loops_closureDiagram_eq_natCard, Nat.card_eq_zero] at hloops
    rcases hloops with h | h
    · exact h.false ⟨q, not_exists.1 hne⟩
    · exact h.false
  rw [topSum]
  simp only [pathSum_eq_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hprod : ∏ c, potentialWeight (closureDiagram w) (closureOrientation w) x (c, s c) =
      choiceWeight w T s :=
    prod_congr rfl fun c _ => potentialWeight_closure hx c (s c)
  by_cases hst : IsPotentialState (closureDiagram w) (j, dartAt w j p.val true) s
  · rw [if_pos hst, sum_eq_single ((arcGaps p)ᶜ.filter fun g =>
      segmentCount w s g (midCount w g) = 1), if_pos, hprod]
    · exact (isGapPath_iff w s _ _).2
        ((isBalanced_iff hK hlast hj s (filter_subset _ _)).2 ⟨hst, rfl⟩)
    · intro S hS hne
      refine if_neg fun h => hne ?_
      exact ((isBalanced_iff hK hlast hj s (mem_powerset.1 hS)).1 ((isGapPath_iff w s _ _).1 h)).2
    · intro h
      exact absurd (mem_powerset.2 (filter_subset _ _)) h
  · rw [if_neg hst]
    refine (sum_eq_zero fun S hS => if_neg fun h => hst ?_).symm
    exact ((isBalanced_iff hK hlast hj s (mem_powerset.1 hS)).1 ((isGapPath_iff w s _ _).1 h)).1

end Lescop
