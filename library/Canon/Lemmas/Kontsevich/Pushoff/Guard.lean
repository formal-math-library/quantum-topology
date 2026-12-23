/-
Chords near a critical point between a knot and its push-off: a guard, or an isolated chord.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Defs
import Canon.Lemmas.Kontsevich.Invariance.EdgeChords
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.Analysis.PeriodicArcs
import Canon.Lemmas.ChordDiagram.FeetInArc
import Canon.Lemmas.Order.FinitePositive

/-!
# Chords near a critical point

Let `K` be a knot and `K'` a copy of it with the same critical parameters of the height, which has
the height of `K` near these parameters.  A chord that joins `K` to `K'` near a critical point, one
foot on each of the two edges there, is isolated unless another chord has a foot between its feet;
this chord is nearer to the critical point.  So in a diagram without isolated chord such a chord has
a guard.

## Main results

* `Kontsevich.Pushoff.exists_guard`: the guard of a chord near a critical point, for all copies of
  `K` at once.
-/

open ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance.Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- Along an edge the height comes nearer to the height of the end of the edge. -/
theorem abs_height_sub_succ_le (hP : M.PresentsBy K s) {e : Fin M.c} {x y : ℝ}
    (hx : s e.castSucc ≤ x) (hxy : x ≤ y) (hy : y ≤ s e.succ) :
    |K.height 0 y - K.height 0 (s e.succ)| ≤ |K.height 0 x - K.height 0 (s e.succ)| := by
  have h1 : x ∈ Icc (s e.castSucc) (s e.succ) := ⟨hx, hxy.trans hy⟩
  have h2 : y ∈ Icc (s e.castSucc) (s e.succ) := ⟨hx.trans hxy, hy⟩
  have h3 : s e.succ ∈ Icc (s e.castSucc) (s e.succ) := ⟨(hx.trans hxy).trans hy, le_rfl⟩
  cases he : M.up e
  · have hm := (hP.strictAntiOn_height he).antitoneOn
    have h4 := hm h1 h2 hxy
    have h5 := hm h2 h3 hy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · have hm := (hP.strictMonoOn_height he).monotoneOn
    have h4 := hm h1 h2 hxy
    have h5 := hm h2 h3 hy
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

/-- Along an edge the height goes away from the height of the start of the edge. -/
theorem abs_height_sub_castSucc_le (hP : M.PresentsBy K s) {e : Fin M.c} {x y : ℝ}
    (hx : s e.castSucc ≤ x) (hxy : x ≤ y) (hy : y ≤ s e.succ) :
    |K.height 0 x - K.height 0 (s e.castSucc)| ≤ |K.height 0 y - K.height 0 (s e.castSucc)| := by
  have h1 : x ∈ Icc (s e.castSucc) (s e.succ) := ⟨hx, hxy.trans hy⟩
  have h2 : y ∈ Icc (s e.castSucc) (s e.succ) := ⟨hx.trans hxy, hy⟩
  have h3 : s e.castSucc ∈ Icc (s e.castSucc) (s e.succ) := ⟨le_rfl, (hx.trans hxy).trans hy⟩
  cases he : M.up e
  · have hm := (hP.strictAntiOn_height he).antitoneOn
    have h4 := hm h1 h2 hxy
    have h5 := hm h3 h1 hx
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have hm := (hP.strictMonoOn_height he).monotoneOn
    have h4 := hm h1 h2 hxy
    have h5 := hm h3 h1 hx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-- Different points of the closed arc of an edge have different heights. -/
theorem injOn_Icc_height (hP : M.PresentsBy K s) (e : Fin M.c) :
    InjOn (K.height 0) (Icc (s e.castSucc) (s e.succ)) := by
  cases he : M.up e
  · exact (hP.strictAntiOn_height he).injOn
  · exact (hP.strictMonoOn_height he).injOn

/-- The level of the critical point number `e` is the height of the end of the edge `e`. -/
theorem tipLevel_eq (hP : M.PresentsBy K s) (e : Fin M.c) :
    M.tipLevel e = K.height 0 (s e.succ) := by
  unfold Picture.tipLevel
  have h1 := hP.up e
  by_cases he : M.up e = true
  · rw [if_pos he, hP.hi, max_eq_right (h1.1 he).le]
  · rw [if_neg he, hP.lo, min_eq_right (not_lt.1 fun h => he (h1.2 h))]

end Invariance.Picture.PresentsBy

namespace Pushoff

open Invariance

variable {m : ℕ} {K K' : Knot3} {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}
  {w : Fin m → Fin M.c × Fin M.c} {τ : Fin m → ℝ}

/-- The letter `q` consists of the two edges at the critical point number `e`. -/
def IsTip (M : Picture) (e : Fin M.c) (q : Fin M.c × Fin M.c) : Prop :=
  q = (e, finRotate M.c e) ∨ q = (finRotate M.c e, e)

/-- The letter `q` has a foot on one of the two edges at the critical point number `e`. -/
def Touches (M : Picture) (e : Fin M.c) (q : Fin M.c × Fin M.c) : Prop :=
  q.1 = e ∨ q.2 = e ∨ q.1 = finRotate M.c e ∨ q.2 = finRotate M.c e

/-- The point of a height on an edge of a copy of `K` which has the height of `K` at the distance at
most `ρ` from the critical parameters: if its height is near the height of an end of the edge, the
point is near this end, and there it has this height on `K` too. -/
theorem edgeParam_near (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hK : ∀ j, ∀ x ∈ Icc (s j - ρ) (s j + ρ), K'.height 0 x = K.height 0 x)
    (hδ : ∀ e : Fin M.c, δ ≤ |K.height 0 (s e.succ - ρ) - K.height 0 (s e.succ)| ∧
      δ ≤ |K.height 0 (s e.castSucc + ρ) - K.height 0 (s e.castSucc)|)
    {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    edgeParam K' s e t ∈ Ioo (s e.castSucc) (s e.succ) ∧
      (|t - K.height 0 (s e.succ)| < δ → s e.succ - ρ < edgeParam K' s e t) ∧
      (|t - K.height 0 (s e.castSucc)| < δ → edgeParam K' s e t < s e.castSucc + ρ) ∧
      ∀ j, edgeParam K' s e t ∈ Icc (s j - ρ) (s j + ρ) →
        K.height 0 (edgeParam K' s e t) = t := by
  have hin : ∀ j, s j - ρ ∈ Icc (s j - ρ) (s j + ρ) ∧ s j ∈ Icc (s j - ρ) (s j + ρ) ∧
      s j + ρ ∈ Icc (s j - ρ) (s j + ρ) := fun j =>
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, le_rfl⟩⟩
  have hm : edgeParam K' s e t ∈ Ioo (s e.castSucc) (s e.succ) :=
    hP'.edgeParam_mem (e := e) (t := t) ht
  have hh : K'.height 0 (edgeParam K' s e t) = t := hP'.height_edgeParam (e := e) (t := t) ht
  refine ⟨hm, fun hi => ?_, fun hi => ?_, fun j hj => (hK j _ hj).symm.trans hh⟩
  · by_contra hle
    rw [not_lt] at hle
    have h := hP'.abs_height_sub_succ_le (e := e) hm.1.le hle (by linarith)
    rw [hh, hK _ _ (hin _).1, hK _ _ (hin _).2.1] at h
    exact absurd ((hδ e).1.trans h) (not_le.2 hi)
  · by_contra hle
    rw [not_lt] at hle
    have h := hP'.abs_height_sub_castSucc_le (e := e) (by linarith) hle hm.2.le
    rw [hh, hK _ _ (hin _).2.2, hK _ _ (hin _).2.1] at h
    exact absurd ((hδ e).2.trans h) (not_le.2 hi)

/-- A chord that joins the two edges at a critical point and lies near this point is isolated unless
another chord, nearer to the critical point, touches one of these two edges.  Here `ρ` is a width at
which the two knots have the same height, and the height of the chord is nearer to the critical
level than the heights at this width. -/
theorem exists_nearer (hP : M.PresentsBy K s) (hP' : Picture.PresentsBy { M with pos := ζ } K' s)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρs : ∀ e : Fin M.c, ρ < s e.succ - s e.castSucc)
    (hK : ∀ j, ∀ x ∈ Icc (s j - ρ) (s j + ρ), K'.height 0 x = K.height 0 x)
    (hδ : ∀ e : Fin M.c, δ ≤ |K.height 0 (s e.succ - ρ) - K.height 0 (s e.succ)| ∧
      δ ≤ |K.height 0 (s e.castSucc + ρ) - K.height 0 (s e.castSucc)|)
    (ha : ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j))
    (hD : ¬ (mixedDiagram K K' s w τ).HasIsolatedChord) (e : Fin M.c) (j : Fin m)
    (hj : IsTip M e (w j)) (hjδ : |τ j - M.tipLevel e| < δ) :
    ∃ i, i ≠ j ∧ |τ i - M.tipLevel e| ≤ |τ j - M.tipLevel e| ∧ Touches M e (w i) := by
  by_contra hcon
  refine hD ?_
  set x : Fin m → Bool → ℝ := fun i b =>
    bif b then edgeParam K' s (w i).2 (τ i) else edgeParam K s (w i).1 (τ i) with hx
  set g : Fin m → Bool → Fin M.c := fun i b => bif b then (w i).2 else (w i).1 with hg
  -- the feet lie on their edges, and near the critical points they have the height of their chord
  have hfeet : ∀ i b, x i b ∈ Ioo (s (g i b).castSucc) (s (g i b).succ) ∧
      (|τ i - K.height 0 (s (g i b).succ)| < δ → s (g i b).succ - ρ < x i b) ∧
      (|τ i - K.height 0 (s (g i b).castSucc)| < δ → x i b < s (g i b).castSucc + ρ) ∧
      ∀ j, x i b ∈ Icc (s j - ρ) (s j + ρ) → K.height 0 (x i b) = τ i := by
    intro i b
    cases b
    · exact edgeParam_near (ζ := M.pos) hP hρ (fun _ _ _ => rfl) hδ (ha i).1
    · exact edgeParam_near hP' hρ hK hδ (ha i).2
  -- the two feet of the chord `j`
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Bool, g j b = e ∧ g j (!b) = finRotate M.c e := by
    rcases hj with h | h
    · exact ⟨false, congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact ⟨true, congrArg Prod.snd h, congrArg Prod.fst h⟩
  obtain ⟨k, hk⟩ := PeriodicArcs.exists_rotate_eq (s := s) hP.last e
  have hlev : M.tipLevel e = K.height 0 (s e.succ) := hP.tipLevel_eq e
  have hlev' : M.tipLevel e = K.height 0 (s (finRotate M.c e).castSucc) := by
    rw [hlev, hk, (K.periodic_height 0).int_mul k]
  obtain ⟨ha1, ha2, -, ha3⟩ := hfeet j b
  obtain ⟨hb3, -, hb4, hb5⟩ := hfeet j (!b)
  rw [hb1] at ha1 ha2
  rw [hb2] at hb3 hb4
  have ha2 := ha2 (by rwa [← hlev])
  have hb4 := hb4 (by rwa [← hlev'])
  have ha3 := ha3 e.succ ⟨ha2.le, by linarith [ha1.2]⟩
  have hb5 := hb5 (finRotate M.c e).castSucc ⟨by linarith [hb3.1], hb4.le⟩
  have hpi := Real.two_le_pi
  refine hasIsolatedChord_of_arc Real.two_pi_pos (x := x) (σ := s 0)
    (fun i b => hP.mem_Ico_of_mem_Ioo (hfeet i b).1) j (a := x j b)
    (b := x j (!b) + k * (2 * Real.pi)) (by linarith) (fun c => ?_)
    fun i c hi n hz => hcon ⟨i, hi, ?_⟩
  · by_cases hc : c = b
    · refine ⟨0, ?_⟩
      rw [hc, Int.cast_zero, zero_mul, add_zero]
      exact ⟨le_rfl, by linarith [ha1.2, hb3.1]⟩
    · exact ⟨k, by rw [Bool.eq_not_iff.2 hc]; exact ⟨by linarith [ha1.2, hb3.1], le_rfl⟩⟩
  · obtain ⟨hc1, -, -, hc2⟩ := hfeet i c
    have htouch : g i c = e ∨ g i c = finRotate M.c e → Touches M e (w i) := by
      intro h
      cases c
      · exact h.elim Or.inl fun h => Or.inr (Or.inr (Or.inl h))
      · exact h.elim (fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr (Or.inr h))
    -- a point of the arc on an edge is the foot
    have hsame : ∀ (e' : Fin M.c) (n : ℤ),
        x i c + n * (2 * Real.pi) ∈ Ioo (s e'.castSucc) (s e'.succ) →
        g i c = e' ∧ x i c + n * (2 * Real.pi) = x i c := by
      intro e' n hz
      constructor
      · by_contra hne
        exact PeriodicArcs.not_exists_int_of_mem_Ioo hP.strictMono hP.last hne hc1 hz
          ⟨-n, by push_cast; ring⟩
      · have h1 := hP.mem_Ico_of_mem_Ioo hc1
        have h2 := hP.mem_Ico_of_mem_Ioo hz
        exact PeriodicArcs.eq_of_sub_eq_int_mul (k := n) (by ring) (by linarith [h1.2, h2.1])
          (by linarith [h1.1, h2.2])
    rcases lt_trichotomy (x i c + n * (2 * Real.pi)) (s e.succ) with hlt | heq | hgt
    · obtain ⟨h1, h2⟩ := hsame e n ⟨by linarith [hz.1, hρs e], hlt⟩
      rw [h2] at hlt hz
      have h3 := hc2 e.succ ⟨by linarith [hz.1], by linarith⟩
      have h4 := hP.abs_height_sub_succ_le ha1.1.le hz.1 hlt.le
      rw [h3, ha3, ← hlev] at h4
      exact ⟨h4, htouch (Or.inl h1)⟩
    · exact absurd ⟨-n, by rw [← heq]; push_cast; ring⟩
        (PeriodicArcs.not_exists_int_of_mem_Ioo_succ hP.strictMono hP.last (g i c) e hc1)
    · have hcast : x i c + ((n - k : ℤ) : ℝ) * (2 * Real.pi) =
          x i c + n * (2 * Real.pi) - k * (2 * Real.pi) := by
        push_cast
        ring
      have h0 := hρs (finRotate M.c e)
      obtain ⟨h1, h2⟩ := hsame (finRotate M.c e) (n - k)
        ⟨by rw [hcast]; linarith, by rw [hcast]; linarith [hz.2]⟩
      rw [hcast] at h2
      have h5 : x i c ≤ x j (!b) := by linarith [hz.2]
      have h6 : s (finRotate M.c e).castSucc ≤ x i c := by linarith
      have h3 := hc2 (finRotate M.c e).castSucc ⟨by linarith, by linarith⟩
      have h4 := hP.abs_height_sub_castSucc_le h6 h5 hb3.2.le
      rw [h3, hb5, ← hlev'] at h4
      exact ⟨h4, htouch (Or.inr h1)⟩

/-- **Guards.**  Let `M` be the picture of a Morse knot `K`.  For some `δ > 0`, in every diagram
without isolated chord of chords between `K` and a copy of it, with the critical parameters of `K`
and its height near them, a chord which joins the two edges at a critical point and lies at a
distance less than `δ` from the critical level has a guard: a chord nearer to the critical level
that touches one of these two edges and does not join them. -/
theorem exists_guard (hP : M.PresentsBy K s) (hM : M.IsMorseLike) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (K' : Knot3) (ζ : Fin M.c → ℝ → ℂ),
      Picture.PresentsBy { M with pos := ζ } K' s →
      (∀ j, ∀ x ∈ Ioo (s j - η) (s j + η), K'.height 0 x = K.height 0 x) →
      ∀ {m : ℕ} (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ), StrictAnti τ →
      (∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) →
      ¬ (mixedDiagram K K' s w τ).HasIsolatedChord →
      ∀ (e : Fin M.c) (j : Fin m), IsTip M e (w j) → |τ j - M.tipLevel e| < δ →
        ∃ i, (if M.up e then i < j else j < i) ∧ Touches M e (w i) ∧ ¬ IsTip M e (w i) := by
  have hlt : ∀ e : Fin M.c, s e.castSucc < s e.succ := fun e => hP.strictMono Fin.castSucc_lt_succ
  obtain ⟨ρ, hρ, hρ1, hρη, hρs⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ < η ∧
      ∀ e : Fin M.c, ρ < s e.succ - s e.castSucc := by
    obtain ⟨ρ, hρ, hle⟩ := Finite.exists_pos_forall_le
      (f := fun e : Fin M.c => (s e.succ - s e.castSucc) / 2) fun e => half_pos (sub_pos.2 (hlt e))
    refine ⟨min ρ (min (η / 2) 1), lt_min hρ (lt_min (half_pos hη) one_pos),
      (min_le_right _ _).trans (min_le_right _ _),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη), fun e => ?_⟩
    have h1 := hle e
    have h2 := sub_pos.2 (hlt e)
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨δ, hδ, hδle⟩ := Finite.exists_pos_forall_le
    (f := fun e : Fin M.c => min |K.height 0 (s e.succ - ρ) - K.height 0 (s e.succ)|
      |K.height 0 (s e.castSucc + ρ) - K.height 0 (s e.castSucc)|) fun e => by
        have h1 := hρs e
        have h2 := hP.injOn_Icc_height e
        refine lt_min (abs_pos.2 (sub_ne_zero.2 fun h => ?_))
          (abs_pos.2 (sub_ne_zero.2 fun h => ?_))
        · linarith [h2 ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (hlt e).le) h]
        · linarith [h2 ⟨by linarith, by linarith⟩ (left_mem_Icc.2 (hlt e).le) h]
  refine ⟨δ, hδ, fun K' ζ hP' hK m w τ hτ ha hD e j hj hjδ => ?_⟩
  classical
  -- an edge of the letter at the critical point is there at the height of the letter
  have halive : ∀ i, Touches M e (w i) → ∃ g, (g = e ∨ g = finRotate M.c e) ∧ M.Alive g (τ i) := by
    intro i hi
    rcases hi with h | h | h | h
    · exact ⟨_, Or.inl h, (ha i).1⟩
    · exact ⟨_, Or.inl h, (ha i).2⟩
    · exact ⟨_, Or.inr h, (ha i).1⟩
    · exact ⟨_, Or.inr h, (ha i).2⟩
  have htouch : ∀ i, IsTip M e (w i) → Touches M e (w i) := fun i hi =>
    hi.elim (fun h => Or.inl (congrArg Prod.fst h)) fun h => Or.inr (Or.inl (congrArg Prod.snd h))
  have horder : ∀ i i', Touches M e (w i) → Touches M e (w i') → i ≠ i' →
      |τ i - M.tipLevel e| ≤ |τ i' - M.tipLevel e| → if M.up e then i < i' else i' < i := by
    intro i i' hi hi' hne hle
    obtain ⟨g, hg, hgi⟩ := halive i hi
    obtain ⟨g', hg', hgi'⟩ := halive i' hi'
    have hne' : τ i ≠ τ i' := fun h => hne (hτ.injective h)
    cases hu : M.up e
    · have h1 := hM.tipLevel_lt hg hgi hu
      have h2 := hM.tipLevel_lt hg' hgi' hu
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at hle
      have h3 : τ i < τ i' := lt_of_le_of_ne (by linarith) hne'
      simpa using hτ.lt_iff_gt.1 h3
    · have h1 := hM.lt_tipLevel hg hgi hu
      have h2 := hM.lt_tipLevel hg' hgi' hu
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at hle
      have h3 : τ i' < τ i := lt_of_le_of_ne (by linarith) hne'.symm
      simpa using hτ.lt_iff_gt.1 h3
  -- the nearest letter that joins the two edges
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun i => IsTip M e (w i) ∧
    |τ i - M.tipLevel e| ≤ |τ j - M.tipLevel e|).exists_min_image (fun i => |τ i - M.tipLevel e|)
    ⟨j, by simp [hj]⟩
  rw [Finset.mem_filter] at hi
  obtain ⟨i', hne, hle, ht⟩ := exists_nearer hP hP' hρ hρ1 hρs
    (fun j x hx => hK j x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun e => ⟨(hδle e).trans (min_le_left _ _), (hδle e).trans (min_le_right _ _)⟩) ha hD e i
    hi.2.1 (hi.2.2.trans_lt hjδ)
  have hnot : ¬ IsTip M e (w i') := by
    intro h
    have h1 := hmin i' (by simp [h, hle.trans hi.2.2])
    have h2 := horder i' i ht (htouch i hi.2.1) hne hle
    have h3 := horder i i' (htouch i hi.2.1) ht hne.symm h1
    cases hu : M.up e <;> simp only [hu, if_true, Bool.false_eq_true, if_false] at h2 h3
    · exact lt_asymm h2 h3
    · exact lt_asymm h2 h3
  refine ⟨i', horder i' j ht (htouch j hj) (fun h => hnot (h ▸ hj)) (hle.trans hi.2.2), ht, hnot⟩

end Pushoff

end Kontsevich

end
