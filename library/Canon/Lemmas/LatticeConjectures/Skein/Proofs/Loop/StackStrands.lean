/-
The strands above the crossing at a vertex at the end of the move.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.StackRoll

/-!
# The strands above the crossing at a vertex

Above the crossing a strand starts at each point of the rows, except at the entries on corners,
where the roll from the exit on the other side ends. It is that roll at an exit on a corner and a
vertical at every other point. Strands of different points keep apart, and their images in space
are the parts of the moved loop above the crossing.

## Main definitions

* `LatticeConjectures.Skein.StackLabel.corner`: whether a point of the rows is capped.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_topStrand`: the strand that starts at a point.
* `LatticeConjectures.Skein.ThickGraph.topStrand_ne`: strands of two points are apart.
* `LatticeConjectures.Skein.ThickGraph.loopArc_corner_eq`,
  `LatticeConjectures.Skein.ThickGraph.loopArc_exit_eq`,
  `LatticeConjectures.Skein.ThickGraph.loopArc_entry_eq`: their images in space.
-/

open CombinatorialMapB CategoryTheory Set RibbonGraphB Real Filter
open LatticeConjectures.Modular (isExit pointLabel pointLabel_joinPoint)
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u w v'

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {v : V}

/-- Whether a point of the rows at a vertex is capped above the crossing: it is on a corner. -/
def StackLabel.corner (i : StackLabel L p v) : Bool :=
  Sum.elim (fun q => q.1.2.1) (fun _ => false) i

/-- A capped point of the rows is the end of a chord on a corner. -/
theorem StackLabel.exists_of_corner {i : StackLabel L p v} (h : i.corner = true) :
    ∃ q : LoopEnd L p v, i = Sum.inl q ∧ q.1.2.1 = true := by
  rcases i with q | d
  · exact ⟨q, rfl, h⟩
  · exact absurd h Bool.false_ne_true

/-- A point at which a loop leaves is the end of one of its chords. -/
theorem exists_chordAt_of_isExit (q : LoopEnd L p v) (hq : isExit L q.1 = true) :
    ∃ k : ChordAt L p v, q.1 = L.chord (ThickGraph.loopPoint L p (k.1 : ℤ)) := by
  obtain ⟨k, hk | hk⟩ := exists_chordAt q
  · rw [hk, ThickGraph.isExit_loopPoint] at hq
    simp at hq
  · exact ⟨k, hk⟩

/-- A point at which a loop enters is one of its points. -/
theorem exists_chordAt_of_not_isExit (q : LoopEnd L p v) (hq : isExit L q.1 = false) :
    ∃ k : ChordAt L p v, q.1 = ThickGraph.loopPoint L p (k.1 : ℤ) := by
  obtain ⟨k, hk | hk⟩ := exists_chordAt q
  · exact ⟨k, hk⟩
  · rw [hk, ThickGraph.isExit_chord_loopPoint] at hq
    simp at hq

/-- The other side of a corner is a point of the loop at the same vertex, of the opposite kind. -/
theorem exists_cornerSide (q : LoopEnd L p v) (h : q.1.2.1 = true) :
    ∃ q' : LoopEnd L p v, q'.1 = joinPoint q.1 ∧ q'.1.2.1 = true ∧
      isExit L q'.1 = !isExit L q.1 := by
  obtain ⟨hd, hc, -⟩ := joinPoint_corner h
  have hp := congrArg Prod.snd (pointLabel_joinPoint (L := L) id q.1)
  have hp' := congrArg Prod.fst (pointLabel_joinPoint (L := L) id q.1)
  exact ⟨⟨joinPoint q.1, hp'.trans q.2.1, (congrArg Γ.vert hd).trans q.2.2⟩, rfl, hc, hp⟩

/-- Two starts of strands on corners are not the two sides of one corner. -/
theorem ne_joinPoint_of_start {i j : StackLabel L p v}
    (hi : ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true)
    (hj : ∀ q, j = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true) (hne : i ≠ j)
    {q : LoopEnd L p v} (hq : i = Sum.inl q) (hc : q.1.2.1 = true) {q' : LoopEnd L p v}
    (hq' : j = Sum.inl q') : q'.1 ≠ q.1 ∧ q'.1 ≠ joinPoint q.1 := by
  refine ⟨fun e => hne (by rw [hq, hq', Subtype.ext e]), fun e => ?_⟩
  obtain ⟨q'', hq'', hc'', hx⟩ := exists_cornerSide q hc
  obtain rfl : q' = q'' := Subtype.ext (e.trans hq''.symm)
  rw [hi q hq hc, hj q' hq' hc''] at hx
  exact Bool.noConfusion hx

namespace ThickGraph

variable {G : ThickGraph Γ}

/-- **The strand that starts at a point of the rows above the crossing**: the cap from an exit on
a corner and a vertical at any other point. -/
theorem exists_topStrand (K : StackProfile) (hK : 17 / 16 < K.upright 1) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hu' : ∀ s, 0 < deriv u s)
    (hum : ∀ s, u s ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16)))
    (hu0 : u 0 = crossTime (61 / 64)) (hu1 : u 1 = 41 / 10 - crossTime (61 / 64))
    (i : StackLabel L p v) :
    ∃ r t : ℝ → ℝ, ContDiff ℝ ∞ r ∧ ContDiff ℝ ∞ t ∧
      (∀ s, r s ∈ Ioo (0 : ℝ) 1) ∧ (∀ s ∈ Ioo (0 : ℝ) 1, t s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s, deriv t s = 0 → deriv r s ≠ 0) ∧
      (∀ s, deriv t s = 0 → iteratedDeriv 2 t s < 0) ∧
      (∀ s s', deriv t s = 0 → deriv t s' = 0 → s = s') ∧
      (∀ s s', r s = r s' → t s = t s' → s = s') ∧
      (∀ b, ∀ᶠ s in 𝓝 (level b), r s = r (level b)) ∧
      (r 0 = K.rowAt (G.topPosition i) ∧ t 0 = 0) ∧
      (i.corner = false → r = (fun _ => K.rowAt (G.topPosition i)) ∧ t = id) ∧
      (∀ q : LoopEnd L p v, i = Sum.inl q → q.1.2.1 = true →
        isExit L q.1 = true →
        (r 1 = K.rowAt (G.slotEnd L (joinPoint q.1)) ∧ t 1 = 0) ∧
        (∀ s, |K.across (r s) - cornerBase (G.pointAcross q.1)| ≤ G.collarGap L / 32) ∧
        ∀ s, (K.across (r s), K.upright ((1 + t s) / 2), (0 : ℝ)) =
          G.rollMove L 1 q.1 (u s)) := by
  by_cases h : i.corner = true
  · obtain ⟨q, rfl, hc⟩ := StackLabel.exists_of_corner h
    obtain ⟨r, t, hr, ht, hroll, hbase, hopen, hindep, hneg, huniq, hinj,
      ⟨⟨hr0, hev0⟩, hr1, hev1⟩, ht0, ht1⟩ := exists_capCurve (G := G) K hK hu hu' hum hu0 hu1 hc
    refine ⟨r, t, hr, ht, fun s => (hbase s).1, hopen, hindep, hneg, huniq, hinj,
      fun b => by cases b <;> assumption, ⟨hr0, ht0⟩, fun h' => absurd h (by simp [h']), ?_⟩
    rintro q' hq' - -
    obtain rfl := Sum.inl.inj hq'
    exact ⟨⟨hr1, ht1⟩, fun s => (hbase s).2, hroll⟩
  · refine ⟨fun _ => K.rowAt (G.topPosition i), id, contDiff_const, contDiff_id,
      fun _ => K.rowAt_mem_Ioo (topPosition_mem_box i), fun s hs => hs, ?_, ?_, ?_,
      fun s s' _ h => h, fun b => Eventually.of_forall fun _ => rfl, ⟨rfl, rfl⟩,
      fun _ => ⟨rfl, rfl⟩, fun q hq hc => absurd (hq ▸ hc) h⟩ <;>
      simp

/-- **Strands that start at two points keep apart.** -/
theorem topStrand_ne (K : StackProfile) {i j : StackLabel L p v}
    (hi : ∀ q, i = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true)
    (hj : ∀ q, j = Sum.inl q → q.1.2.1 = true → isExit L q.1 = true) (hne : i ≠ j) {x : ℝ}
    (hxi : i.corner = false → x = K.rowAt (G.topPosition i))
    (hxi' : ∀ q : LoopEnd L p v, i = Sum.inl q → q.1.2.1 = true →
      |K.across x - cornerBase (G.pointAcross q.1)| ≤ G.collarGap L / 32)
    (hxj : j.corner = false → x = K.rowAt (G.topPosition j))
    (hxj' : ∀ q : LoopEnd L p v, j = Sum.inl q → q.1.2.1 = true →
      |K.across x - cornerBase (G.pointAcross q.1)| ≤ G.collarGap L / 32) : False := by
  have hbox := fun i : StackLabel L p v =>
    K.across_rowAt (K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box (G := G) i)))
  by_cases hci : i.corner = true
  · obtain ⟨q, hq, hc⟩ := StackLabel.exists_of_corner hci
    have hb := hxi' q hq hc
    by_cases hcj : j.corner = true
    · obtain ⟨q', hq', hc'⟩ := StackLabel.exists_of_corner hcj
      obtain ⟨p₁, p₂⟩ := ne_joinPoint_of_start hi hj hne hq hc hq'
      have hb' := hxj' q' hq' hc'
      have := cornerBase_pointAcross_separated (G := G) hc hc' p₁ p₂
      rcases le_abs.1 this with h | h <;>
        linarith [abs_le.1 hb, abs_le.1 hb', (G.collarGap_spec L).1]
    · rw [hxj (by simpa using hcj), hbox] at hb
      exact (cornerBase_separated (G := G) q hc j fun q' hq' =>
        ne_joinPoint_of_start hi hj hne hq hc hq').not_ge hb
  · have hx := hxi (by simpa using hci)
    by_cases hcj : j.corner = true
    · obtain ⟨q, hq, hc⟩ := StackLabel.exists_of_corner hcj
      have hb := hxj' q hq hc
      rw [hx, hbox] at hb
      exact (cornerBase_separated (G := G) q hc i fun q' hq' =>
        ne_joinPoint_of_start hj hi hne.symm hq hc hq').not_ge hb
    · refine hne (topPosition_injective (G := G) ?_)
      rw [← hbox i, ← hbox j, ← hx, ← hxj (by simpa using hcj)]

variable {C : Type w} [Category.{v'} C]

/-- **The arc of the loop over a corner** is the image of its cap. -/
theorem loopArc_corner_eq (K : StackProfile) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hu' : ∀ s, 0 < deriv u s)
    (hum : ∀ s, u s ∈ Ioo (crossTime (15 / 16)) (41 / 10 - crossTime (15 / 16)))
    (hu0 : u 0 = crossTime (61 / 64)) (hu1 : u 1 = 41 / 10 - crossTime (61 / 64))
    {q : LoopEnd L p v} {k : ℤ} (hk : q.1 = L.chord (loopPoint L p k)) (hq : q.1.2.1 = true)
    {r t : ℝ → ℝ} (hroll : ∀ s, (K.across (r s), K.upright ((1 + t s) / 2), (0 : ℝ)) =
      G.rollMove L 1 q.1 (u s)) (X : C) (dir : Bool) :
    G.loopArc L p X dir (Icc (chordMidTime k + crossTime (61 / 64))
        (chordMidTime (k + 1) - crossTime (61 / 64))) =
      curveFigureOn (Icc 0 1) (K.topCurve G v r t) (K.topFraming G v r t) (outward dir) X := by
  have hd : Differentiable ℝ (G.movedLoop L p 1) :=
    ((contDiff_movedLoop (G := G) (L := L) p (σ := fun _ => (1 : ℝ)) contDiff_const
      fun _ => right_mem_Icc.2 zero_le_one).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp)
  have hm : ∀ s, K.topCurve G v r t s = G.movedLoop L p 1 (chordMidTime k + u s) ∧
      K.topFraming G v r t s = G.movedFraming L p 1 (chordMidTime k + u s) := fun s => by
    obtain ⟨h₁, h₂⟩ := movedLoop_one_corner (G := G) (L := L) p k (hk ▸ hq) (hum s)
    simp only [← hk, q.2.2] at h₁ h₂
    simp only [StackProfile.topCurve, StackProfile.topFraming, hroll s]
    exact ⟨h₁.symm, h₂.symm⟩
  have hcont : Continuous fun s => chordMidTime k + u s := continuous_const.add hu.continuous
  refine (curveFigureOn_eq_of_change (h := fun s => chordMidTime k + u s) ?_ _
    fun s _ => ⟨(hm s).1, ⟨deriv u s, ?_, ?_⟩, 1, one_pos,
      (hm s).2.trans (one_smul ℝ _).symm⟩).symm
  · rw [hcont.continuousOn.image_Icc_of_monotoneOn zero_le_one fun a _ b _ hab =>
        add_le_add le_rfl ((strictMono_of_deriv_pos hu').monotone hab), hu0, hu1]
    congr 1
    simp only [chordMidTime]
    push_cast
    ring
  · have := hu' s
    cases dir <;> simp [outward, this]
  · rw [funext fun s => (hm s).1]
    exact ((hd _).hasDerivAt.scomp s
      ((hu.differentiable (by simp) s).hasDerivAt.const_add _)).deriv

/-- **The arc of the loop after an exit that is not on a corner** is the image of a vertical. -/
theorem loopArc_exit_eq (K : StackProfile) (hK : 17 / 16 < K.upright 1) {q : LoopEnd L p v}
    {k : ℤ} (hk : q.1 = L.chord (loopPoint L p k)) (hq : q.1.2.1 = false) (X : C) (dir : Bool) :
    G.loopArc L p X dir (Icc (chordMidTime k + crossTime (61 / 64))
        (chordMidTime k + crossTime (K.upright 1))) =
      curveFigureOn (Icc 0 1) (K.topCurve G v (fun _ => K.rowAt (G.slotEnd L q.1)) id)
        (K.topFraming G v (fun _ => K.rowAt (G.slotEnd L q.1)) id) (outward dir) X := by
  have htop : K.upright 1 ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith, by linarith [(K.upright_mem 1).2]⟩
  obtain ⟨-, -, hw2⟩ := crossTime_spec htop
  obtain ⟨-, ha, -⟩ := crossTime_spec (Y := 15 / 16) (by norm_num)
  have haw := (image_legHeight (Y := 15 / 16) (Y' := 61 / 64) (by norm_num) (by norm_num)
    (by norm_num)).1
  have himg := (image_legHeight (Y := 61 / 64) (by norm_num) htop (by linarith)).2.1
  refine K.curveFigureOn_eq_vertical G v
    (K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box (Sum.inl q : StackLabel L p v))))
    (f := fun θ => legHeight (θ - chordMidTime k)) ?_ (fun θ hθ => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ?_) X
  · rw [show (fun θ => legHeight (θ - chordMidTime k)) =
        legHeight ∘ fun θ => θ - chordMidTime k from rfl, image_comp,
      image_sub_const_Icc, add_sub_cancel_left, add_sub_cancel_left, himg]
  all_goals have hkn : ¬(L.chord (loopPoint L p k)).2.1 = true := by rw [← hk, hq]; simp
  all_goals have hθw : θ - chordMidTime k ∈ Ioo (crossTime (15 / 16)) 2 :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hθw)] with w hw
    have h₁ := (movedLoop_one_exit (G := G) (L := L) p k hw).1
    simp only [liftEnd, ← hk, ← L.chord_vert (loopPoint L p k), q.2.2, if_neg hkn] at h₁
    simpa [chordMidTime, topPosition] using h₁
  · have h₁ := (movedLoop_one_exit (G := G) (L := L) p k hθw).2
    simp only [liftEnd, ← hk, ← L.chord_vert (loopPoint L p k), q.2.2, if_neg hkn] at h₁
    simpa [chordMidTime, topPosition] using h₁
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_legHeight (θ - chordMidTime k)
    refine ⟨c * (θ - chordMidTime k), ?_, hd.comp_sub_const⟩
    have : 0 < c * (θ - chordMidTime k) := mul_pos hc (by linarith [hθw.1])
    cases dir <;> simp [outward, this]

/-- **The arc of the loop before an entry that is not on a corner** is the image of a vertical. -/
theorem loopArc_entry_eq (K : StackProfile) (hK : 17 / 16 < K.upright 1) {q : LoopEnd L p v}
    {k : ℤ} (hk : q.1 = loopPoint L p k) (hq : q.1.2.1 = false) (X : C) (dir : Bool) :
    G.loopArc L p X dir (Icc (chordMidTime k - crossTime (K.upright 1))
        (chordMidTime k - crossTime (61 / 64))) =
      curveFigureOn (Icc 0 1) (K.topCurve G v (fun _ => K.rowAt (G.slotEnd L q.1)) id)
        (K.topFraming G v (fun _ => K.rowAt (G.slotEnd L q.1)) id) (outward (!dir)) X := by
  have htop : K.upright 1 ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    ⟨by linarith, by linarith [(K.upright_mem 1).2]⟩
  obtain ⟨-, -, hw2⟩ := crossTime_spec htop
  obtain ⟨-, ha, -⟩ := crossTime_spec (Y := 15 / 16) (by norm_num)
  have haw := (image_legHeight (Y := 15 / 16) (Y' := 61 / 64) (by norm_num) (by norm_num)
    (by norm_num)).1
  have himg := (image_legHeight (Y := 61 / 64) (by norm_num) htop (by linarith)).2.2
  refine K.curveFigureOn_eq_vertical G v
    (K.mem_range_across (Ioo_subset_Icc_self (topPosition_mem_box (Sum.inl q : StackLabel L p v))))
    (f := fun θ => legHeight (θ - chordMidTime k)) ?_ (fun θ hθ => ?_) (fun θ hθ => ?_)
    (fun θ hθ => ?_) X
  · rw [show (fun θ => legHeight (θ - chordMidTime k)) =
        legHeight ∘ fun θ => θ - chordMidTime k from rfl, image_comp,
      image_sub_const_Icc, sub_sub_cancel_left, sub_sub_cancel_left, himg]
  all_goals have hkn : ¬(loopPoint L p k).2.1 = true := by rw [← hk, hq]; simp
  all_goals have hθw : θ - chordMidTime k ∈ Ioo (-2) (-crossTime (15 / 16)) :=
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · filter_upwards [(continuous_id.sub continuous_const).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hθw)] with w hw
    have h₁ := (movedLoop_one_entry (G := G) (L := L) p k (Ioo_subset_Ico_self hw)).1
    simp only [liftEnd, ← hk, q.2.2, if_neg hkn] at h₁
    simpa [chordMidTime, topPosition] using h₁
  · have h₁ := (movedLoop_one_entry (G := G) (L := L) p k (Ioo_subset_Ico_self hθw)).2
    simp only [liftEnd, ← hk, q.2.2, if_neg hkn] at h₁
    simpa [chordMidTime, topPosition] using h₁
  · obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_legHeight (θ - chordMidTime k)
    refine ⟨c * (θ - chordMidTime k), ?_, hd.comp_sub_const⟩
    have : c * (θ - chordMidTime k) < 0 := mul_neg_of_pos_of_neg hc (by linarith [hθw.2])
    cases dir <;> simp [outward, this]

end ThickGraph

end LatticeConjectures.Skein
