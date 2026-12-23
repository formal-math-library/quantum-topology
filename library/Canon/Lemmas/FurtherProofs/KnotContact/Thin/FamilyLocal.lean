/-
For structures near the quadric the discs over a thin knot see only the letters near them.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.NearDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts

/-!
# The discs of a family of thin knots are local

For a structure near that of the quadric the boundaries of discs over a thin knot stay near the ends
of their chords, or they go over half of the circle.  So the flat discs of a step depend on its
letters alone, and the half turns over the resting half on nothing.

## Main results

* `KnotContact.Thin.eventually_one_le_length_iff`: the lengths of short and long chords.
* `KnotContact.Thin.KnotFamily.eventually_isFamilyLocal`: the counts are local.
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m q : ℕ}

/-- **The lengths of the chords** tell the short ones from the long ones. -/
theorem eventually_one_le_length_iff {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (hm : 0 < m) (h : IsConfLoop ρ r z) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {σ : ZMod (2 * m) → Equiv.Perm (Fin n)} {K : SpaceKnot} {N : SlicedChord n m → ReebChord K},
        IsNaming r z ε σ N → ∀ y, 1 ≤ (N y).length ↔ y.IsLong := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le (fun i => (h.contDiff_r i).continuous) h.shift_r
  obtain ⟨D, hD⟩ := exists_forall_abs_le (fun i => (h.contDiff_z i).continuous) h.shift_z
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (2 * C + 2 * D) < 1 :=
    nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0
      (zero_mul _)).eventually_lt_const one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with ε h1 (hε : 0 < ε) σ K N hN y
  have hl : (N y).length = ‖(N y).finish.1 - (N y).start.1‖ := by
    obtain ⟨-, -, h2, -⟩ := (N y).start_mem
    simp [ReebChord.finish, reebFlow, norm_smul, h2, abs_of_pos (N y).length_pos]
  obtain ⟨h2, h3⟩ := y.finishAt_angle hm σ
  rw [hl, hN.start, hN.finish]
  by_cases hy : y.IsLong
  · obtain ⟨k, hk⟩ := h3 hy
    rw [show (y.finishAt σ).2 = (y.startAt σ).2 + Real.pi + k * (2 * Real.pi) by linarith,
      point_add h, point_add_pi_sub_point]
    refine iff_of_true ((?_ : (1 : ℝ) ≤ _).trans (abs_fst_le_norm_cyl _ _)) hy
    have h4 := mul_pos hε (h.pos (y.startAt σ).1 (y.startAt σ).2)
    have h5 := mul_pos hε (h.pos ((ρ ^ k) (y.finishAt σ).1) ((y.startAt σ).2 + Real.pi))
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  · rw [h2 hy, point_sub_point]
    refine iff_of_false (not_le.2 ((norm_cyl_le _ _).trans_lt (lt_of_le_of_lt ?_ h1))) hy
    rw [abs_mul, abs_mul, abs_of_pos hε, ← mul_add]
    have h4 := hC (y.finishAt σ).1 (y.startAt σ).2
    have h5 := hC (y.startAt σ).1 (y.startAt σ).2
    have h6 := hD (y.finishAt σ).1 (y.startAt σ).2
    have h7 := hD (y.startAt σ).1 (y.startAt σ).2
    gcongr
    · exact (abs_sub _ _).trans (by linarith)
    · exact (abs_sub _ _).trans (by linarith)

/-- Steps near the ends of the word and over the resting half have no letters. -/
theorem Blocks.IsClosed.letter_eq_none {M : ℕ} {β : Blocks n} (hβ : β.IsClosed M) (hq : 0 < q)
    {s : ZMod (2 * m)} (hs : s.val < q ∨ (M - 1) * q ≤ s.val) : β.letter q s = none := by
  rw [letter]
  obtain hs | hs := hs
  · rw [Nat.div_eq_of_lt hs, hβ.first]
  · obtain h1 | h1 := ((Nat.le_div_iff_mul_le hq).2 hs).eq_or_lt
    · rw [← h1, hβ.last]
    · exact List.getD_eq_default _ _ (by rw [hβ.length_eq]; omega)

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}

/-- The places over the angles near the steps with the same letters. -/
private theorem strandsOver_subset (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) {I : Set ℝ}
    (hI : ∀ θ ∈ I, ∃ (s : ZMod (2 * (M * q))) (g : ℝ) (k : ℤ), β.letter q s = β'.letter q s ∧
      |g| ≤ 2 * Real.pi / (M * q : ℕ) ∧ θ = wideAngle s + g + k * (2 * Real.pi)) :
    strandsOver (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) ε I ⊆
      commonPart M q δ b ε β β' := by
  intro x hx
  obtain ⟨i, θ, hθ, rfl⟩ := mem_strandsOver.1 hx
  obtain ⟨s, g, k, hs, hg, rfl⟩ := hI θ hθ
  refine ⟨s, hs, g, (β.strandAt q s).symm ((β.slot M ^ k) i), hg, ?_⟩
  rw [place, Equiv.apply_symm_apply, point_add (hT.isSliced β hβ).toIsConfLoop]

end KnotFamily

private theorem _root_.KnotContact.ConeDisc.IsOver.mono {K : SpaceKnot}
    {J : Phase → Phase →L[ℝ] Phase} {D : ConeDisc K J} {U V : Set Space} (h : D.IsOver U)
    (hUV : U ⊆ V) : D.IsOver V :=
  ⟨h.positive.imp (@hUV _) (@hUV _), fun i => (h.negative i).imp (@hUV _) (@hUV _),
    fun s hs => hUV (h.boundary s hs)⟩

namespace KnotFamily

variable {M : ℕ} (T : KnotFamily n M q) (δ b ε : ℝ)

/-- What is known of the discs of the thin knots for one structure near the model: where their
boundaries lie, and their words. -/
structure IsNear (J : Phase → Phase →L[ℝ] Phase) : Prop where
  isOver : ∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) J) (i : Fin n) (θ : ℝ),
    let r := ripple (M * q) b (b ^ 2) (β.radius δ)
    let z := ripple (M * q) b 0 (β.height δ)
    let w := Real.pi / (2 * (M * q : ℕ))
    point r z ε i θ = D.positive.finish.1 →
      (D.positive.length < 1 → D.IsOver (strandsOver r z ε (Icc (θ - 3 * w) (θ + 3 * w)))) ∧
      ((∃ j, 1 ≤ (D.negative j).length) → D.IsOver (strandsOver r z ε
        (Icc (θ - 3 * w) (θ + 3 * w) ∪ Icc (θ + Real.pi - 3 * w) (θ + Real.pi + 3 * w)))) ∧
      (1 ≤ D.positive.length → (∀ j, (D.negative j).length < 1) → ∃ σ : ℤˣ,
        D.IsOver (strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-(6 * w)) (Real.pi + 6 * w))))
  isListed : ∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) J) (x : SlicedChord n (M * q))
    (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
      (∀ i, D.negative i = T.name β (y i)) → D.IsRigid → T.IsListed β D x y

variable {T δ b ε} {β β' : Blocks n} {J : Phase → Phase →L[ℝ] Phase}

section

variable (hT : T.IsThin δ b ε) (h : T.IsNear δ b ε J) (hm : 0 < M * q)
  (hlen : ∀ β, β.IsClosed M → ∀ y, 1 ≤ (T.name β y).length ↔ y.IsLong)
  (hβ : β.IsClosed M) {D : ConeDisc (T.knot β) J} {s : ZMod (2 * (M * q))}
  (hs : β.letter q s = β'.letter q s)
include hT h hm hlen hβ hs

/-- The discs of a short chord stay near its step. -/
private theorem IsNear.isOver_b {p : OffDiag (Fin n)} (hD : D.positive = T.name β (.b s p)) :
    D.IsOver (commonPart M q δ b ε β β') := by
  have h1 := (h.isOver β hβ D (β.strandAt q s p.1.1) (wideAngle s)
    (by rw [hD, (hT.isNaming β hβ).finish]; rfl)).1
    (by rw [hD, ← not_le, hlen β hβ]; exact id)
  refine h1.mono (strandsOver_subset hT hβ fun θ hθ => ⟨s, θ - wideAngle s, 0, hs, ?_, by simp⟩)
  have h2 : 3 * (Real.pi / (2 * (M * q : ℕ))) ≤ 2 * Real.pi / (M * q : ℕ) := by
    have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hm']
    nlinarith [mul_pos Real.pi_pos hm']
  rw [abs_le]
  constructor <;> linarith [hθ.1, hθ.2]

omit hlen in
/-- The discs between long chords of a step stay near its two ends. -/
private theorem IsNear.isOver_e (hs' : β.letter q (opposite s) = β'.letter q (opposite s))
    {i j : Fin n} (hD : D.positive = T.name β (.e s i j)) (hneg : ∃ l, 1 ≤ (D.negative l).length) :
    D.IsOver (commonPart M q δ b ε β β') := by
  have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
  have h1 := (h.isOver β hβ D (β.strandAt q (opposite s) i) (wideAngle (opposite s))
    (by rw [hD, (hT.isNaming β hβ).finish]; rfl)).2.1 hneg
  have h2 : 3 * (Real.pi / (2 * (M * q : ℕ))) ≤ 2 * Real.pi / (M * q : ℕ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hm']
    nlinarith [mul_pos Real.pi_pos hm']
  obtain ⟨k, hk⟩ := ((SlicedChord.e s i j).finishAt_angle hm (β.strandAt q)).2 trivial
  replace hk : wideAngle (opposite s) - (wideAngle s + Real.pi) = k * (2 * Real.pi) := hk
  refine h1.mono (strandsOver_subset hT hβ ?_)
  rintro θ (hθ | hθ)
  · refine ⟨opposite s, θ - wideAngle (opposite s), 0, hs', ?_, by simp⟩
    rw [abs_le]
    constructor <;> linarith [hθ.1, hθ.2]
  · refine ⟨s, θ - (wideAngle (opposite s) + Real.pi), k + 1, hs, ?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith [hθ.1, hθ.2]
    · push_cast
      linarith

end

end KnotFamily

/-- The angles over the resting half, and a little beyond, lie near steps without letters. -/
private theorem exists_rest_step {M : ℕ} (hM : 0 < M) (hq : 24 ≤ q) {φ : ℝ}
    (h : φ ∈ Icc (Real.pi - 6 * (Real.pi / (2 * (M * q : ℕ))))
      (2 * Real.pi + 8 * (Real.pi / (2 * (M * q : ℕ))))) :
    ∃ (s : ZMod (2 * (M * q))) (g : ℝ) (k : ℤ), (s.val < q ∨ (M - 1) * q ≤ s.val) ∧
      |g| ≤ 2 * Real.pi / (M * q : ℕ) ∧ φ = wideAngle s + g + k * (2 * Real.pi) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  obtain ⟨m, hm⟩ : ∃ m, m = M.succ * q := ⟨_, rfl⟩
  rw [← hm] at h ⊢
  rw [Nat.succ_mul] at hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hpi := Real.pi_pos
  obtain ⟨v, hv⟩ : ∃ v, v = Real.pi / m := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ by positivity
  have hpv : Real.pi = m * v := by rw [hv]; field_simp
  have h1 : Real.pi / (2 * m) = v / 2 := by rw [hv]; ring
  rw [h1, hpv] at h
  have h2 := Int.floor_le (φ / v)
  have h3 := Int.lt_floor_add_one (φ / v)
  set t := ⌊φ / v⌋
  rw [le_div_iff₀ hv0] at h2
  rw [div_lt_iff₀ hv0] at h3
  have h4 : (m : ℤ) - 3 ≤ t := by
    have h5 : ((m : ℝ) - 4) < t := by
      by_contra h5
      nlinarith [h.1, mul_le_mul_of_nonneg_right (not_lt.1 h5) hv0.le]
    have h6 : (m : ℤ) - 4 < t := by exact_mod_cast h5
    omega
  have h5 : t ≤ 2 * m + 4 := by
    have h6 : (t : ℝ) ≤ 2 * m + 4 := le_of_mul_le_mul_right (by linarith [h.2]) hv0
    exact_mod_cast h6
  have h6 : |φ - t * v| ≤ 2 * Real.pi / m := by
    rw [mul_div_assoc, ← hv, abs_le]
    constructor <;> linarith
  have key (N : ℕ) (hN : N < 2 * m) : wideAngle ((N : ℕ) : ZMod (2 * m)) = (N + 1) * v := by
    rw [wideAngle, ZMod.val_natCast_of_lt hN, h1]
    ring
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain h7 | h7 := le_or_gt t (2 * m)
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t - 1 by omega)
    refine ⟨(N : ZMod (2 * m)), φ - t * v, 0, .inr ?_, h6, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega), Nat.succ_sub_one]
      omega
    · have h8 : (t : ℝ) = N + 1 := by
        have : t = N + 1 := by omega
        exact_mod_cast this
      rw [key N (by omega), h8]
      push_cast
      ring
  · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t - 1 - 2 * m by omega)
    refine ⟨(N : ZMod (2 * m)), φ - t * v, 1, .inl ?_, h6, ?_⟩
    · rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    · have h8 : (t : ℝ) = N + 1 + 2 * m := by
        have : t = N + 1 + 2 * m := by omega
        exact_mod_cast this
      rw [key N (by omega), h8, hpv]
      push_cast
      ring

/-- The angles of a half turn over the resting half. -/
private theorem exists_rest_angle (hm : 0 < m) (σ : ℤˣ) : ∃ k : ℤ, ∀ a ∈
    Icc (-(6 * (Real.pi / (2 * m)))) (Real.pi + 6 * (Real.pi / (2 * m))),
      narrowAngle (opposite (restSlice m σ)) + σ * a + k * (2 * Real.pi) ∈
        Icc (Real.pi - 6 * (Real.pi / (2 * m))) (2 * Real.pi + 8 * (Real.pi / (2 * m))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hw : 0 < Real.pi / (2 * m) := by positivity
  obtain rfl | rfl := Int.units_eq_one_or σ
  · refine ⟨0, fun a ha => ?_⟩
    have h1 : narrowAngle (opposite (restSlice m 1)) = Real.pi + Real.pi / (2 * m) := by
      rw [restSlice, if_pos rfl, opposite, zero_add, narrowAngle, ZMod.val_natCast_of_lt (by omega)]
      field_simp
    rw [h1]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  · refine ⟨1, fun a ha => ?_⟩
    have h1 : narrowAngle (opposite (restSlice m (-1))) = Real.pi / (2 * m) := by
      have h2 : (m : ZMod (2 * m)) + m = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      rw [restSlice, if_neg (by decide), opposite, h2, narrowAngle, ZMod.val_zero]
      simp
    rw [h1]
    push_cast
    constructor <;> linarith [ha.1, ha.2]

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}
  {J : Phase → Phase →L[ℝ] Phase}

/-- The half turns over the resting half stay there. -/
private theorem IsNear.isOver_c (hT : T.IsThin δ b ε) (h : T.IsNear δ b ε J) (hM : 0 < M)
    (hq : 24 ≤ q) (hε : 0 < ε) (hlen : ∀ β, β.IsClosed M → ∀ y, 1 ≤ (T.name β y).length ↔ y.IsLong)
    (hβ : β.IsClosed M) (hβ' : β'.IsClosed M) {D : ConeDisc (T.knot β) J} {σ : ℤˣ}
    {i j : Fin n} (hD : D.positive = T.name β (.c (restSlice (M * q) σ) i j))
    (hσ : D.RotatesBy ((σ : ℤ) * Real.pi)) (hneg : ∀ l, (D.negative l).length < 1) :
    D.IsOver (commonPart M q δ b ε β β') := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have hm' : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 hm
  have hc := (hT.isSliced β hβ).toIsConfLoop
  have hN := hT.isNaming β hβ
  have hfin : point (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) ε
      (β.strandAt q (opposite (restSlice (M * q) σ)) i)
        (narrowAngle (opposite (restSlice (M * q) σ))) = D.positive.finish.1 := by
    rw [hD, hN.finish]
    rfl
  obtain ⟨σ', hσ'⟩ := (h.isOver β hβ D _ _ hfin).2.2 (hD ▸ (hlen β hβ _).2 trivial) hneg
  have h1 : D.RotatesBy (σ' * Real.pi) := by
    refine rotatesBy_of_isOver hc hε.le ?_ hσ' ⟨_, hfin⟩ ?_ fun l => ?_
    · rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) two_pos]
      have h2 : (24 : ℝ) ≤ (M * q : ℕ) := by
        exact_mod_cast hq.trans (Nat.le_mul_of_pos_left q hM)
      nlinarith [Real.pi_pos]
    · obtain ⟨k, hk⟩ := ((SlicedChord.c (restSlice (M * q) σ) i j).finishAt_angle hm
        (β.strandAt q)).2 trivial
      replace hk : narrowAngle (opposite (restSlice (M * q) σ)) -
        (narrowAngle (restSlice (M * q) σ) + Real.pi) = k * (2 * Real.pi) := hk
      refine ⟨(β.slot M ^ (-(k + 1))) (β.strandAt q (restSlice (M * q) σ) j), ?_⟩
      rw [hD, hN.start, ← point_add hc]
      simp only [SlicedChord.startAt]
      congr 1
      push_cast
      linarith
    · obtain ⟨y, hy⟩ := hN.bijective.surjective (D.negative l)
      have h2 : ¬ y.IsLong := by
        rw [← hlen β hβ, hy, not_le]
        exact hneg l
      have h3 := (y.finishAt_angle hm (β.strandAt q)).1 h2
      exact ⟨_, _, _, by rw [← hy, hN.start], by rw [← hy, hN.finish, h3]⟩
  obtain rfl : σ' = σ := by
    have h2 : ((σ' : ℤ) : ℝ) = (σ : ℤ) := mul_right_cancel₀ Real.pi_ne_zero (h1.eq hσ)
    exact Units.ext (by exact_mod_cast h2)
  obtain ⟨k, hk⟩ := exists_rest_angle hm σ'
  refine hσ'.mono (strandsOver_subset hT hβ ?_)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, g, k', hs, hg, he⟩ := exists_rest_step hM hq (hk a ha)
  refine ⟨s, g, k' - k, ?_, hg, ?_⟩
  · rw [hβ.letter_eq_none (by omega) hs, hβ'.letter_eq_none (by omega) hs]
  · push_cast
    linarith

end KnotFamily

/-- The letters of the flat words of a short chord. -/
private theorem Blocks.FlatWord.mem_beside {β : Blocks n} {length : SlicedChord n m → ℝ}
    {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {w : List (SlicedChord n m)}
    (h : β.FlatWord q length (.b s p) w) : ∀ x ∈ w, ∃ p, x ∈ β.beside q s p := by
  cases h with
  | refl => exact fun x hx => ⟨p, List.mem_singleton.1 hx ▸ .inr (.inl rfl)⟩
  | short mem => exact fun x hx => ⟨p, List.mem_singleton.1 hx ▸ mem⟩
  | split letter ne ne' two_le mem => exact fun x hx => (mem x hx).imp fun _ h => h.2

private theorem isLong_of_mem {β : Blocks n} {s : ZMod (2 * m)} {i j : Fin n} {x : SlicedChord n m}
    (hx : x ∈ β.besideLong q s i j) : x.IsLong := by
  obtain rfl | rfl | rfl := hx <;> trivial

/-- The letters of the flat words of a long chord. -/
private theorem Blocks.FlatWord.mem_besideLong {β : Blocks n} {length : SlicedChord n m → ℝ}
    {s : ZMod (2 * m)} {i j : Fin n} {w : List (SlicedChord n m)}
    (h : β.FlatWord q length (.e s i j) w) : (∃ x ∈ w, x.IsLong) ∧ ∀ x ∈ w,
      (∃ p, x ∈ β.beside q s p) ∨ (∃ p, x ∈ β.beside q (opposite s) p) ∨
        ∃ i j, x ∈ β.besideLong q s i j := by
  cases h with
  | refl =>
    exact ⟨⟨_, List.mem_singleton_self _, trivial⟩,
      fun x hx => .inr (.inr ⟨i, j, List.mem_singleton.1 hx ▸ .inr (.inl rfl)⟩)⟩
  | long mem =>
    exact ⟨⟨_, List.mem_singleton_self _, isLong_of_mem mem⟩,
      fun x hx => .inr (.inr ⟨i, j, List.mem_singleton.1 hx ▸ mem⟩)⟩
  | finish letter mem mem' =>
    refine ⟨⟨_, .tail _ (.head _), isLong_of_mem mem'⟩, fun x hx => ?_⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · exact .inr (.inl ⟨_, mem⟩)
    · exact .inr (.inr ⟨_, _, List.mem_singleton.1 hx ▸ mem'⟩)
  | start letter mem mem' =>
    refine ⟨⟨_, .head _, isLong_of_mem mem⟩, fun x hx => ?_⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · exact .inr (.inr ⟨_, _, mem⟩)
    · exact .inl ⟨_, List.mem_singleton.1 hx ▸ mem'⟩

private theorem opposite_opposite (s : ZMod (2 * m)) : opposite (opposite s) = s := by
  rw [opposite, opposite, add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]

/-- The letters of the half turns over the resting half. -/
private theorem exists_mem_beside_of_mem_halfChords {M : ℕ} {β : Blocks n} (hM : 0 < M)
    (hq : 24 ≤ q) {σ : ℤˣ} {i j : Fin n} {x : SlicedChord n (M * q)}
    (hx : x ∈ (SlicedChord.c (restSlice (M * q) σ) i j).halfChords σ) :
    ∃ s : ZMod (2 * (M * q)), (s.val < q ∨ (M - 1) * q ≤ s.val) ∧ ∃ p, x ∈ β.beside q s p := by
  have hs : (if σ = 1 then opposite (restSlice (M * q) σ) else restSlice (M * q) σ) =
      ((M * q : ℕ) : ZMod (2 * (M * q))) := by
    split_ifs with h
    · rw [restSlice, if_pos h, opposite, zero_add]
    · rw [restSlice, if_neg h]
  have key (k : ℕ) (hk : k ≤ M * q + 2) :
      (((M * q : ℕ) : ZMod (2 * (M * q))) - 1 + k).val < q ∨
        (M - 1) * q ≤ (((M * q : ℕ) : ZMod (2 * (M * q))) - 1 + k).val := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    obtain ⟨m, hm⟩ : ∃ m, m = M.succ * q := ⟨_, rfl⟩
    rw [← hm] at hk ⊢
    rw [Nat.succ_mul] at hm
    have : NeZero (2 * m) := ⟨by omega⟩
    have h1 : ((m : ℕ) : ZMod (2 * m)) - 1 + k = ((m - 1 + k : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1, ZMod.val_natCast, Nat.succ_sub_one]
    obtain h2 | h2 := lt_or_ge (m - 1 + k) (2 * m)
    · rw [Nat.mod_eq_of_lt h2]
      omega
    · rw [Nat.mod_eq_sub_mod h2, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [SlicedChord.halfChords, hs] at hx
  obtain ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩ := hx
  · exact ⟨_, key k hk, p, .inl rfl⟩
  · exact ⟨_, key k hk.le, p, .inr (.inl rfl)⟩

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}
  {J : Phase → Phase →L[ℝ] Phase}

/-- The words of the flat discs, and their weights. -/
private theorem IsNear.exists_flat (hT : T.IsThin δ b ε) (h : T.IsNear δ b ε J)
    (hβ : β.IsClosed M) {x : SlicedChord n (M * q)} {D : ConeDisc (T.knot β) J}
    (hD : T.Counts β x 0 D) : ∃ y : Fin D.arity → SlicedChord n (M * q),
      (∀ i, D.negative i = T.name β (y i)) ∧
      β.FlatWord q (fun x => (T.name β x).length) x (List.ofFn y) ∧
      D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β)
        (β.flatClass x (List.ofFn y)) := by
  have hN := (hT.isNaming β hβ).bijective
  choose y hy using fun i => hN.surjective (D.negative i)
  obtain ⟨-, h1, h2⟩ | ⟨σ, -, -, h1, -⟩ :=
    h.isListed β hβ D x y hD.1.1 (fun i => (hy i).symm) hD.1.2
  · exact ⟨y, fun i => (hy i).symm, h1, h2⟩
  · have h2 := h1.eq hD.2
    exact absurd h2 (mul_ne_zero (by exact_mod_cast σ.ne_zero) Real.pi_ne_zero)

/-- **The counts for structures near the model are local.** -/
theorem IsNear.isFamilyLocal (hT : T.IsThin δ b ε) (h : T.IsNear δ b ε J)
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 24 ≤ q) (hε : 0 < ε)
    (hlen : ∀ β, β.IsClosed M → ∀ y, 1 ≤ (T.name β y).length ↔ y.IsLong)
    {cap : ∀ β, ReebChord (T.knot β) → EndOperator} (hcap : T.IsCapping cap J)
    {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))}
    (hd : T.IsDifferential cap J flat half) : IsFamilyLocal flat half := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  refine ⟨fun β β' hβ hβ' s p hs1 hs => ?_, fun β β' hβ hβ' s i j hs1 hs1' hs hs' => ?_,
    fun β β' hβ hβ' σ i j => ?_⟩
  · have hclass (β : Blocks n) (w : List (SlicedChord n (M * q))) :
        β.flatClass (.b s p) w = 0 := if_neg (by simp [hs1])
    have key {β β' : Blocks n} (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
        (hs : β.letter q s = β'.letter q s) {D : ConeDisc (T.knot β) J}
        (hD : T.Counts β (.b s p) 0 D) : T.IsLocal δ b ε β β' D ∧
          D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) 0 := by
      obtain ⟨y, hy, hflat, hw⟩ := h.exists_flat hT hβ hD
      refine ⟨⟨h.isOver_b hT hm hlen hβ hs hD.1.1, fun i y' hy' => ?_⟩, hclass β _ ▸ hw⟩
      obtain rfl := (hT.isNaming β hβ).bijective.injective ((hy i).symm.trans hy')
      obtain ⟨p', hp'⟩ := hflat.mem_beside _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      exact isCommon_of_mem_beside hT hβ hβ' hm hs hp'
    refine part_eq_of_isLocal hT hδ hM hq hε hβ hβ' hcap (isCommon_of_mem_beside hT hβ hβ' hm hs
      (.inr (.inl rfl))) (fun D hD => (key hβ hβ' hs hD).1) (fun D hD => (key hβ' hβ hs.symm hD).1)
      (fun D D' hD hD' _ m hm => ?_) (hd.flat β hβ _) (hd.flat β' hβ' _)
    exact hasFramedWeight_eq D hm (key hβ hβ' hs hD).2 ▸ (key hβ' hβ hs.symm hD').2
  · have hclass (β : Blocks n) (w : List (SlicedChord n (M * q))) :
        β.flatClass (.e s i j) w = 0 := if_neg (by
      rintro (⟨p, h⟩ | ⟨i', j', h | h⟩)
      · cases h
      · cases h
        exact hs1 rfl
      · cases h
        exact hs1' (opposite_opposite 1))
    have key {β β' : Blocks n} (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
        (hs : β.letter q s = β'.letter q s)
        (hs' : β.letter q (opposite s) = β'.letter q (opposite s))
        {D : ConeDisc (T.knot β) J} (hD : T.Counts β (.e s i j) 0 D) :
        T.IsLocal δ b ε β β' D ∧
          D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) 0 := by
      obtain ⟨y, hy, hflat, hw⟩ := h.exists_flat hT hβ hD
      obtain ⟨⟨x, hx, hxl⟩, hmem⟩ := hflat.mem_besideLong
      obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
      refine ⟨⟨h.isOver_e hT hm hβ hs hs' hD.1.1 ⟨l, hy l ▸ (hlen β hβ _).2 hxl⟩,
        fun i y' hy' => ?_⟩, hclass β _ ▸ hw⟩
      obtain rfl := (hT.isNaming β hβ).bijective.injective ((hy i).symm.trans hy')
      obtain ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨i', j', hp⟩ := hmem _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      · exact isCommon_of_mem_beside hT hβ hβ' hm hs hp
      · exact isCommon_of_mem_beside hT hβ hβ' hm hs' hp
      · exact isCommon_of_mem_besideLong hT hβ hβ' hm hs hs' hp
    refine part_eq_of_isLocal hT hδ hM hq hε hβ hβ' hcap
      (isCommon_of_mem_besideLong hT hβ hβ' hm hs hs' (.inr (.inl rfl)))
      (fun D hD => (key hβ hβ' hs hs' hD).1)
      (fun D hD => (key hβ' hβ hs.symm hs'.symm hD).1)
      (fun D D' hD hD' _ m hm => ?_) (hd.flat β hβ _) (hd.flat β' hβ' _)
    exact hasFramedWeight_eq D hm (key hβ hβ' hs hs' hD).2 ▸ (key hβ' hβ hs.symm hs'.symm hD').2
  · have hrest (s : ZMod (2 * (M * q))) (hs : s.val < q ∨ (M - 1) * q ≤ s.val) {β β' : Blocks n}
        (hβ : β.IsClosed M) (hβ' : β'.IsClosed M) : β.letter q s = β'.letter q s := by
      rw [hβ.letter_eq_none (by omega) hs, hβ'.letter_eq_none (by omega) hs]
    have key {β β' : Blocks n} (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
        {D : ConeDisc (T.knot β) J}
        (hD : T.Counts β (.c (restSlice (M * q) σ) i j) ((σ : ℤ) * Real.pi) D) :
        T.IsLocal δ b ε β β' D ∧ ∃ (υ : ℤˣ) (τ : ℝ), D.TiltsBy τ ∧ |τ - (υ : ℤ) * Real.pi| < 1 ∧
          D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) (turnClass σ υ) := by
      have hN := (hT.isNaming β hβ).bijective
      choose y hy using fun i => hN.surjective (D.negative i)
      obtain ⟨h1, -⟩ | ⟨σ', υ, τ, h1, h2, h3, -, h4, h5⟩ :=
        h.isListed β hβ D _ y hD.1.1 (fun i => (hy i).symm) hD.1.2
      · exact absurd (hD.2.eq h1) (mul_ne_zero (by exact_mod_cast σ.ne_zero) Real.pi_ne_zero)
      obtain rfl : σ' = σ := by
        have h6 : ((σ' : ℤ) : ℝ) = (σ : ℤ) := mul_right_cancel₀ Real.pi_ne_zero (h1.eq hD.2)
        exact Units.ext (by exact_mod_cast h6)
      have h6 (l) := exists_mem_beside_of_mem_halfChords (β := β) hM hq (h4 l)
      refine ⟨⟨h.isOver_c hT hM hq hε hlen hβ hβ' hD.1.1 hD.2 fun l => ?_, fun l y' hy' => ?_⟩,
        υ, τ, h2, h3, (h5 i j rfl).1⟩
      · obtain ⟨s, -, p, hp⟩ := h6 l
        rw [← hy, ← not_le, hlen β hβ]
        obtain hp | hp | hp := hp <;> rw [hp] <;> exact id
      · obtain rfl := hN.injective ((hy l).trans hy')
        obtain ⟨s, hs, p, hp⟩ := h6 l
        exact isCommon_of_mem_beside hT hβ hβ' hm (hrest s hs hβ hβ') hp
    have hx : T.IsCommon δ b ε β β' (.c (restSlice (M * q) σ) i j) := by
      have : NeZero (2 * (M * q)) := ⟨by omega⟩
      have h1 : M * q = (M - 1) * q + q := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hM]
      have h2 (s : ZMod (2 * (M * q))) (hs : s = 0 ∨ s = ((M * q : ℕ) : ZMod (2 * (M * q)))) :
          s.val < q ∨ (M - 1) * q ≤ s.val := by
        obtain rfl | rfl := hs
        · exact .inl (by rw [ZMod.val_zero]; omega)
        · exact .inr (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
      refine isCommon_of_mem_besideLong hT hβ hβ' hm (hrest _ (h2 _ ?_) hβ hβ')
        (hrest _ (h2 _ ?_) hβ hβ') (.inl rfl)
      · rw [restSlice]
        split_ifs
        exacts [.inl rfl, .inr rfl]
      · rw [restSlice]
        split_ifs
        · exact .inr (by rw [opposite, zero_add])
        · exact .inl (by rw [opposite, ← Nat.cast_add, ← two_mul, ZMod.natCast_self])
    refine part_eq_of_isLocal hT hδ hM hq hε hβ hβ' hcap hx (fun D hD => (key hβ hβ' hD).1)
      (fun D hD => (key hβ' hβ hD).1) (fun D D' hD hD' htilt m hm => ?_) (hd.half β hβ σ _)
      (hd.half β' hβ' σ _)
    obtain ⟨-, υ, τ, h1, h2, h3⟩ := key hβ hβ' hD
    obtain ⟨-, υ', τ', h1', h2', h3'⟩ := key hβ' hβ hD'
    obtain rfl := h1.eq ((htilt _ _).1 h1')
    obtain rfl : υ' = υ := by
      have hpi := Real.pi_gt_three
      rw [abs_lt] at h2 h2'
      obtain rfl | rfl := Int.units_eq_one_or υ <;> obtain rfl | rfl := Int.units_eq_one_or υ' <;>
        push_cast at h2 h2' <;> first | rfl | linarith [h2.1, h2.2, h2'.1, h2'.2]
    exact hasFramedWeight_eq D hm h3 ▸ h3'

end KnotFamily

namespace KnotFamily

variable {M : ℕ} {δ : ℝ}

/-- **The counts of a family of thin knots are local**, for structures near the model. -/
theorem eventually_isFamilyLocal (hM : 0 < M) (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) (hq : 24 ≤ q) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      ∀ {cap : ∀ β, ReebChord (T.knot β) → EndOperator} {J : ℕ → Phase → Phase →L[ℝ] Phase}
        {flat : ℕ → Blocks n → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))}
        {half : ℕ → Blocks n → ℤˣ → SlicedChord n (M * q) →
          FreeAlgebra Coefficient (SlicedChord n (M * q))},
      T.IsApproximation cap J flat half → (∀ j, T.IsCapping cap (J j)) →
      (∀ᶠ j in atTop, ∀ β, β.IsClosed M → ∀ (D : ConeDisc (T.knot β) (J j))
        (x : SlicedChord n (M * q)) (y : Fin D.arity → SlicedChord n (M * q)),
        D.positive = T.name β x → (∀ i, D.negative i = T.name β (y i)) → D.IsRigid →
          T.IsListed β D x y) →
      ∀ᶠ j in atTop, IsFamilyLocal (flat j) (half j) := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  have h1 := (eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
    fun hβ : β.IsClosed M ∧ IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
        (ripple (M * q) b 0 (β.height δ)) =>
      (hβ.2.eventually_isOver hm hβ.1.sameCycle).and
        (eventually_one_le_length_iff hm hβ.2.toIsConfLoop)
  filter_upwards [h1, self_mem_nhdsWithin] with ε h1 hε T hT cap J flat half h hcap hlist
  replace h1 {β : Blocks n} (hβ : β.IsClosed M) := h1 β hβ.length_eq ⟨hβ, hT.isSliced β hβ⟩
  have h2 := (eventually_all_finite hfin).2 fun β _ => eventually_imp_distrib_left.2
    fun hβ : β.IsClosed M => (h1 hβ).1 (T.knot β) ⟨_, hT.knot_eq β hβ⟩ J h.tendsto
      fun l => ((h.isDifferential l).isRegular β hβ).admissible.1
  filter_upwards [h2, hlist] with j h2 hlist
  exact IsNear.isFamilyLocal hT ⟨fun β hβ => h2 β hβ.length_eq hβ, hlist⟩ hδ hM hq hε
    (fun β hβ => (h1 hβ).2 (hT.isNaming β hβ)) (hcap j) (h.isDifferential j)

end KnotFamily

end KnotContact.Thin

end
