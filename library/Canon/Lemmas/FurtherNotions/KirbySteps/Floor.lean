/-
The vertical strands near the bottom of a framed tangle.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.TurnedTangle
import Canon.Lemmas.Tangle.BlackboardFlat
import Canon.Lemmas.Tangle.FramedStraighten
import Canon.Lemmas.Tangle.ProductUnit

/-!
# Framed tangles near the bottom of their box

A framed tangle that is vertical near its ends, with the framing `(0, -1, 0)` there, consists of
vertical strands with this framing below some height.

## Main results

* `FurtherNotions.KirbySteps.exists_floor`: the list of these strands.
-/

open Set TangleB

noncomputable section

namespace FurtherNotions.KirbySteps

variable {a c : ℕ}

/-- The points of the framing of a framed tangle are the points of its oriented image. -/
theorem exists_mem_framing_iff (S : FramedTangleB a c) {p : ℝ × ℝ × ℝ} :
    (∃ ν, (p, ν) ∈ S.framing) ↔ ∃ v, (p, v) ∈ S.toTangleB.orientedCarrier := by
  constructor
  · rintro ⟨ν, ⟨i, t, ht, e⟩ | ⟨j, t, e⟩⟩
    · rw [(Prod.mk.inj e).1]
      exact ⟨_, S.toTangleB.mem_orientedCarrier_arc i ht one_pos⟩
    · rw [(Prod.mk.inj e).1]
      exact ⟨_, S.toTangleB.mem_orientedCarrier_circle j t one_pos⟩
  · rintro ⟨v, ⟨i, t, ht, k, -, e⟩ | ⟨j, t, k, -, e⟩⟩
    · rw [(Prod.mk.inj e).1]
      exact ⟨_, S.mem_framing_arc i ht⟩
    · rw [(Prod.mk.inj e).1]
      exact ⟨_, S.mem_framing_circle j t⟩

/-- Below some height a framed tangle in normal form near its ends consists of vertical strands with
the framing `(0, -1, 0)`, one over each end point on the bottom of the box.  The list contains the
first coordinates of these points, from left to right, and says which strands run downwards. -/
theorem exists_floor (S : FramedTangleB a c) (hv : S.toTangleB.HasVerticalEnds)
    (hb : S.HasBlackboardEnds) :
    ∃ (L : List (ℝ × Bool)) (ζ : ℝ), 0 < ζ ∧ ζ < S.height ∧ (L.Pairwise fun q q' => q.1 < q'.1) ∧
      (∀ b ∈ L, 0 < b.1 ∧ b.1 < S.width) ∧ (∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ s, (x, s) ∈ L) ∧
      S.botWord = L.map Prod.snd ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ → (q ∈ S.toTangleB.orientedCarrier ↔
        ∃ b ∈ L, q ∈ Curve.graphRays ζ (fun _ => (b.1, 0)) b.2)) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ≤ ζ → (q ∈ S.framing ↔
        ∃ b ∈ L, q ∈ Curve.graphFrames ζ (fun _ => (b.1, 0)) fun _ => 0) := by
  obtain ⟨T, hST, hT, hTv, hTb, -⟩ := S.exists_isReparam_hasStraightEnds hv hb
  have hd : ∀ i, ((deriv (T.arc i) 0).1 = 0 ∧ (deriv (T.arc i) 0).2.1 = 0) ∧
      (deriv (T.arc i) 1).1 = 0 ∧ (deriv (T.arc i) 1).2.1 = 0 := fun i => by
    obtain ⟨ε, hε, h⟩ := hTv i
    exact ⟨h 0 (Or.inl ⟨le_rfl, hε.le⟩), h 1 (Or.inr ⟨by linarith, le_rfl⟩)⟩
  obtain ⟨ε, hε, hεh, hup, hdown⟩ := hT.exists_collar hd (Or.inl rfl)
  obtain ⟨ρ, hρ, hflat⟩ := hTb.isFlatAt (Or.inl rfl)
  obtain ⟨L, hL, hmem, hword⟩ := T.toTangleB.exists_list_faceWord_eq_map_snd false
  have hζ : 0 < min ε ρ / 2 := by positivity
  have hζε : min ε ρ / 2 < ε := by linarith [min_le_left ε ρ]
  have hζρ : min ε ρ / 2 < ρ := by linarith [min_le_right ε ρ]
  -- the strands over the entries of the list
  have hstrand : ∀ b ∈ L, ∀ k : ℝ, 0 < k → ∀ z ∈ Icc 0 (min ε ρ / 2),
      ((b.1, 0, z), (0, 0, if b.2 then -k else k)) ∈ T.toTangleB.orientedCarrier := by
    rintro ⟨x, s⟩ hb k hk z hz
    refine hup x _ z ?_ ⟨hz.1, by linarith [hz.2]⟩
      (by rw [sub_zero, abs_of_nonneg hz.1]; linarith [hz.2])
    obtain ⟨i, hi⟩ := (hmem x s).1 hb
    have hdi := hT.deriv_snd_snd i
    cases s
    · have h0 : T.arc i 0 = (x, 0, 0) := by simpa using hi
      have h1 := hdi.1 (by rw [h0])
      refine Or.inl ⟨i, 0, ⟨le_rfl, zero_le_one⟩, k / (deriv (T.arc i) 0).2.2, div_pos hk h1, ?_⟩
      rw [h0, show deriv (T.arc i) 0 = (0, 0, (deriv (T.arc i) 0).2.2) from
        Prod.ext (hd i).1.1 (Prod.ext (hd i).1.2 rfl)]
      simp [h1.ne']
    · have h0 : T.arc i 1 = (x, 0, 0) := by simpa using hi
      have h1 := hdi.2.2.1 (by rw [h0])
      refine Or.inl ⟨i, 1, ⟨zero_le_one, le_rfl⟩, -k / (deriv (T.arc i) 1).2.2,
        div_pos_of_neg_of_neg (neg_neg_of_pos hk) h1, ?_⟩
      rw [h0, show deriv (T.arc i) 1 = (0, 0, (deriv (T.arc i) 1).2.2) from
        Prod.ext (hd i).2.1 (Prod.ext (hd i).2.2 rfl)]
      simp [h1.ne]
  -- every point is of this form
  have hpoint : ∀ q ∈ T.toTangleB.orientedCarrier, q.1.2.2 ≤ min ε ρ / 2 →
      ∃ b ∈ L, ∃ k : ℝ, 0 < k ∧ q = ((b.1, 0, q.1.2.2), (0, 0, if b.2 then -k else k)) := by
    rintro ⟨p, v⟩ hq hz
    have hp := T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hq
    obtain ⟨hy, h0⟩ := hdown p v hq
      (by rw [sub_zero, abs_of_nonneg hp.1]; exact lt_of_le_of_lt hz hζε)
    obtain ⟨i, t, ht, hpt, k, hk, hv⟩ :=
      (T.toTangleB.mem_orientedCarrier_face_iff (Or.inl rfl)).1 h0
    have hp' : p = (p.1, 0, p.2.2) := Prod.ext rfl (Prod.ext hy rfl)
    have hdi := hT.deriv_snd_snd i
    obtain rfl | rfl := ht
    · have h1 := hdi.1 (by rw [hpt])
      refine ⟨(p.1, false), (hmem _ _).2 ⟨i, by simpa using hpt⟩, k * (deriv (T.arc i) 0).2.2,
        mul_pos hk h1, Prod.ext hp' ?_⟩
      rw [hv, show deriv (T.arc i) 0 = (0, 0, (deriv (T.arc i) 0).2.2) from
        Prod.ext (hd i).1.1 (Prod.ext (hd i).1.2 rfl)]
      simp
    · have h1 := hdi.2.2.1 (by rw [hpt])
      refine ⟨(p.1, true), (hmem _ _).2 ⟨i, by simpa using hpt⟩, k * -(deriv (T.arc i) 1).2.2,
        mul_pos hk (neg_pos.2 h1), Prod.ext hp' ?_⟩
      rw [hv, show deriv (T.arc i) 1 = (0, 0, (deriv (T.arc i) 1).2.2) from
        Prod.ext (hd i).2.1 (Prod.ext (hd i).2.2 rfl)]
      simp
  rw [← hST.toTangleB.orientedCarrier_eq, hST.framing_eq]
  have hmem0 : ∀ x, (x, 0, 0) ∈ T.carrier ↔ ∃ s, (x, s) ∈ L := fun x => by
    rw [← T.toTangleB.image_fst_orientedCarrier]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨b, hb, k, -, e'⟩ := hpoint q hq (by rw [e]; exact hζ.le)
      rw [e'] at e
      have hx : b.1 = x := congrArg (·.1) e
      exact ⟨b.2, by rwa [← hx]⟩
    · rintro ⟨s, hs⟩
      exact ⟨_, hstrand _ hs 1 one_pos 0 ⟨le_rfl, hζ.le⟩, rfl⟩
  refine ⟨L, min ε ρ / 2, hζ, ?_, hL, fun b hb => ?_, ?_, hST.toTangleB.botWord_eq.trans hword,
    fun q hq => ?_, fun q hq => ?_⟩
  · rw [hST.toTangleB.height_eq]
    linarith
  · rw [hST.toTangleB.width_eq]
    exact T.toTangleB.fst_mem_Ioo_of_mem_orientedCarrier
      (hstrand b hb 1 one_pos 0 ⟨le_rfl, hζ.le⟩)
  · rw [hST.toTangleB.carrier_eq]
    exact hmem0
  · constructor
    · intro h
      obtain ⟨b, hb, k, hk, e⟩ := hpoint q h hq
      refine ⟨b, hb, q.1.2.2,
        ⟨(T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier h).1, hq⟩, k, hk, ?_⟩
      rw [e]
      split_ifs <;> simp
    · rintro ⟨b, hb, z, hz, k, hk, rfl⟩
      have := hstrand b hb k hk z hz
      convert this using 2
      split_ifs <;> simp
  · constructor
    · intro h
      obtain ⟨v, hv⟩ := (exists_mem_framing_iff T).1 ⟨_, h⟩
      have hp := T.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier hv
      obtain ⟨b, hb, k, hk, e⟩ := hpoint _ hv hq
      have e1 : q.1 = (b.1, 0, q.1.2.2) := congrArg Prod.fst e
      refine ⟨b, hb, q.1.2.2, ⟨hp.1, hq⟩, Prod.ext e1 ?_⟩
      rw [hflat q h (by rw [sub_zero, abs_of_nonneg hp.1]; exact lt_of_le_of_lt hq hζρ)]
      simp
    · rintro ⟨b, hb, z, hz, rfl⟩
      obtain ⟨ν, hν⟩ := (exists_mem_framing_iff T).2 ⟨_, hstrand b hb 1 one_pos z hz⟩
      have e := hflat _ hν (by
        show |z - 0| < ρ
        rw [sub_zero, abs_of_nonneg hz.1]
        exact lt_of_le_of_lt hz.2 hζρ)
      have e' : ν = (0, -1, 0) := e
      rw [e'] at hν
      simpa using hν

/-- An increasing list without the entry `t` is cut at `t`. -/
theorem exists_append_of_pairwise {L : List (ℝ × Bool)} (hL : L.Pairwise fun q q' => q.1 < q'.1)
    {t : ℝ} (ht : ∀ b ∈ L, b.1 ≠ t) :
    ∃ A B, L = A ++ B ∧ (∀ b ∈ A, b.1 < t) ∧ ∀ b ∈ B, t < b.1 := by
  induction L with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b L ih =>
    obtain ⟨hb, hL⟩ := List.pairwise_cons.1 hL
    obtain h | h := (ht b List.mem_cons_self).lt_or_gt
    · obtain ⟨A, B, rfl, hA, hB⟩ := ih hL fun b hb => ht b (List.mem_cons_of_mem _ hb)
      exact ⟨b :: A, B, rfl, List.forall_mem_cons.2 ⟨h, hA⟩, hB⟩
    · exact ⟨[], b :: L, rfl, by simp,
        List.forall_mem_cons.2 ⟨h, fun b' hb' => h.trans (hb b' hb')⟩⟩

/-- The strands near the bottom of a framed tangle, seen from a vertical cylinder. -/
theorem exists_isSpunCollar (S : FramedTangleB a c) (hv : S.toTangleB.HasVerticalEnds)
    (hb : S.HasBlackboardEnds) {x₀ R : ℝ} (hR : 0 < R)
    (hx : ∀ x, (x, 0, 0) ∈ S.carrier → |x - x₀| ≠ R) :
    ∃ (Lc cable Rc : List (ℝ × Bool)) (ζ : ℝ), 0 < ζ ∧ ζ < S.height ∧
      S.IsSpunCollar Lc cable Rc x₀ R (fun _ => 0) ζ ∧
      (∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ s, (x, s) ∈ Lc ++ cable ++ Rc) ∧
      S.botWord = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) := by
  obtain ⟨L, ζ, hζ, hζh, hL, hbox, hmem, hword, hoc, hfr⟩ := exists_floor S hv hb
  have hne : ∀ b ∈ L, |b.1 - x₀| ≠ R := fun b hb => hx _ ((hmem _).2 ⟨_, hb⟩)
  obtain ⟨A, Rc, rfl, hA, hRc⟩ := exists_append_of_pairwise hL (t := x₀ + R) fun b hb e =>
    hne b hb (by rw [e, add_sub_cancel_left, abs_of_pos hR])
  obtain ⟨Lc, cable, rfl, hLc, hcable⟩ := exists_append_of_pairwise
    (List.pairwise_append.1 hL).1 (t := x₀ - R) fun b hb e =>
    hne b (List.mem_append_left _ hb) (by rw [e, sub_sub_cancel_left, abs_neg, abs_of_pos hR])
  refine ⟨Lc, cable, Rc, ζ, hζ, hζh, ⟨hL, fun b hb => ⟨(hbox b ?_).1, hLc b hb⟩, fun b hb =>
    abs_lt.2 ⟨?_, ?_⟩, fun b hb => ⟨hRc b hb, (hbox b ?_).2⟩, fun q hq => ?_, fun q hq => ?_⟩,
    hmem, ?_⟩
  · simp [hb]
  · linarith [hcable b hb]
  · linarith [hA b (List.mem_append_right _ hb)]
  · simp [hb]
  · rw [hoc q hq]
    simp only [spunPath_zero, mem_union, mem_iUnion, exists_prop, List.mem_append]
    grind
  · rw [hfr q hq]
    simp only [bandFrames_zero, mem_union, mem_iUnion, exists_prop, List.mem_append]
    grind
  · simpa using hword

end FurtherNotions.KirbySteps

end
