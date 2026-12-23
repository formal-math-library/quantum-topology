/-
The framed tangle above standing 1-handles that change places.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.FootMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.MovedTangle
import Canon.Lemmas.Tangle.CurveLevels
import Canon.Lemmas.Tangle.FramedProductIsotopy
import Canon.Lemmas.Tangle.Ribbon.SlabSplit

/-!
# Framed tangles above moving feet

When the standing 1-handles of a relative 2-handlebody in standard form change places, the framed
tangle above them is moved along near its lower ends.

## Main definitions

* `FurtherNotions.KirbySteps.IsFloor S L ζ`: below the height `ζ` the framed tangle `S` consists of
  vertical strands over the entries of the list `L`.

## Main results

* `FurtherNotions.KirbySteps.exists_isFloor`: every framed tangle in normal form near its ends is of
  this form near the bottom.
* `FurtherNotions.KirbySteps.IsFootMotion.exists_isMovedTo`: the framed tangle after the motion.
* `FurtherNotions.KirbySteps.IsFootMotion.exists_isIsotopic`: the relative 2-handlebody after the
  motion.
-/

open Set Function Metric Manifold TangleB Topology
open FarFloer.HaydenSundberg (hump contDiff_hump hump_eq_one hump_eq_zero)
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

open RelativeHandlebody RelativeHandlebody.Handlebody

variable {a c : ℕ} {S S' : FramedTangleB a c} {L : List (ℝ × Bool)} {ζ : ℝ}

/-- Below the height `ζ` the framed tangle `S` consists of vertical strands in the plane `y = 0`
with the framing `(0, -1, 0)`.  They stand over the first entries of the list `L`, which increase;
the second entries say which of them run downwards. -/
structure IsFloor (S : FramedTangleB a c) (L : List (ℝ × Bool)) (ζ : ℝ) : Prop where
  pos : 0 < ζ
  lt_height : ζ < S.height
  sorted : L.Pairwise fun q q' => q.1 < q'.1
  mem_iff : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ ζ →
    (p ∈ S.carrier ↔ 0 ≤ p.2.2 ∧ ∃ b ∈ L, (p.1, p.2.1) = (b.1, 0))
  vertical : ∀ q ∈ S.toTangleB.orientedCarrier, q.1.2.2 ≤ ζ → q.2.1 = 0 ∧ q.2.2.1 = 0
  flat : ∀ q ∈ S.framing, q.1.2.2 ≤ ζ → q.2 = (0, -1, 0)
  mem_arc_iff : ∀ x s, (x, s) ∈ L ↔ ∃ i, S.arc i (if s = false then 0 else 1) = (x, 0, 0)

/-- **The floor of a framed tangle** in normal form near its ends. -/
theorem exists_isFloor (S : FramedTangleB a c) (hv : S.toTangleB.HasVerticalEnds)
    (hb : S.HasBlackboardEnds) : ∃ L ζ, IsFloor S L ζ := by
  obtain ⟨L, ζ, hζ, hζh, hL, -, hmem, hword, hoc, hfr⟩ := exists_floor S hv hb
  obtain ⟨L', hL', hmem', hword'⟩ := S.toTangleB.exists_list_faceWord_eq_map_snd false
  have e : L = L' := by
    have h1 : L.map Prod.fst = L'.map Prod.fst := by
      refine (List.pairwise_map.2 hL).eq_of_mem_iff (List.pairwise_map.2 hL') fun x => ?_
      simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
      rw [← hmem, mem_carrier_iff_of_face S.toTangleB (Or.inl rfl)]
      simp [hmem', exists_or]
    have h2 : L.map Prod.snd = L'.map Prod.snd := hword.symm.trans hword'
    rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_eq_map, List.unzip_eq_map, h1, h2]
  subst e
  refine ⟨L, ζ, hζ, hζh, hL, fun p hp => ?_, fun q hq hz => ?_, fun q hq hz => ?_, fun x s =>
    (hmem' x s).trans (by simp)⟩
  · rw [← S.toTangleB.image_fst_orientedCarrier]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨b, hb, z, hz, k, -, rfl⟩ := (hoc q hp).1 hq
      exact ⟨hz.1, b, hb, rfl⟩
    · rintro ⟨h0, b, hb, e⟩
      refine ⟨(p, (0, 0, if b.2 then -1 else 1)), (hoc _ hp).2 ⟨b, hb, p.2.2, ⟨h0, hp⟩, 1, one_pos,
        ?_⟩, rfl⟩
      rw [Prod.mk.injEq] at e
      refine Prod.ext (Prod.ext e.1 (Prod.ext e.2 rfl)) ?_
      split_ifs <;> simp
  · obtain ⟨b, hb, z, -, k, -, rfl⟩ := (hoc q hz).1 hq
    split_ifs <;> simp
  · obtain ⟨b, hb, z, -, rfl⟩ := (hfr q hz).1 hq
    simp

/-! ### The image of the framed tangle -/

/-- A map that keeps the heights and rests above some height moves no vectors there. -/
theorem mem_image_iff_of_eventuallyEq {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ζ₀ : ℝ}
    (hz : ∀ p, (Φ p).2.2 = p.2.2) (hid : ∀ p : ℝ × ℝ × ℝ, ζ₀ ≤ p.2.2 → Φ =ᶠ[𝓝 p] id)
    {A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : ζ₀ ≤ q.1.2.2) :
    q ∈ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (Φ q.1, fderiv ℝ Φ q.1 q.2)) '' A ↔ q ∈ A := by
  have key : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ζ₀ ≤ q.1.2.2 → (Φ q.1, fderiv ℝ Φ q.1 q.2) = q :=
    fun q hq => by
      rw [(hid _ hq).eq_of_nhds, (hid _ hq).fderiv_eq, fderiv_id]
      rfl
  refine ⟨?_, fun hA => ⟨q, hA, key q hq⟩⟩
  rintro ⟨q', hA, rfl⟩
  have e := key q' (by rwa [hz] at hq)
  exact (congrArg (· ∈ A) e).mpr hA

namespace IsMovedTo

variable {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The carrier of the moved tangle is the image of the carrier. -/
theorem carrier_eq (h : IsMovedTo Φ S S') : S'.carrier = Φ '' S.carrier := by
  rw [← S.toTangleB.image_fst_orientedCarrier, ← S'.toTangleB.image_fst_orientedCarrier,
    h.orientedCarrier_eq, image_image, image_image]

variable {ζ₀ : ℝ} (h : IsMovedTo Φ S S') (hz : ∀ p, (Φ p).2.2 = p.2.2)
  (hid : ∀ p : ℝ × ℝ × ℝ, ζ₀ ≤ p.2.2 → Φ =ᶠ[𝓝 p] id)
include h hz hid

/-- Where the map rests, the oriented image is the same. -/
theorem mem_orientedCarrier_iff {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : ζ₀ ≤ q.1.2.2) :
    q ∈ S'.toTangleB.orientedCarrier ↔ q ∈ S.toTangleB.orientedCarrier := by
  rw [h.orientedCarrier_eq]
  exact mem_image_iff_of_eventuallyEq hz hid hq

/-- Where the map rests, the framing is the same. -/
theorem mem_framing_iff {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : ζ₀ ≤ q.1.2.2) :
    q ∈ S'.framing ↔ q ∈ S.framing := by
  rw [h.framing_eq]
  exact mem_image_iff_of_eventuallyEq hz hid hq

end IsMovedTo

namespace IsFootMotion

variable {s t m : ℕ} {π : Equiv.Perm ℕ} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℕ → ℝ → ℝ × ℝ}
  {k : ℕ → ℕ} (h : IsFootMotion s m π Θ d)
include h

/-- The motion keeps the sides of the box. -/
theorem boxMotion_mem {w : ℝ} (hw : 2 * ((s : ℝ) + m) ≤ w) {χ : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (h0 : 0 < p.1) (h1 : p.1 < w) (h2 : |p.2.1| < 1) :
    0 < (boxMotion Θ χ p).1 ∧ (boxMotion Θ χ p).1 < w ∧ |(boxMotion Θ χ p).2.1| < 1 := by
  obtain ⟨O, hO, hmem⟩ := h.exists_support
  by_cases hp : (p.1, p.2.1) ∈ O
  · obtain ⟨h3, h4, h5⟩ := hmem _ (hO.mapsTo (χ p.2.2) hp)
    exact ⟨lt_of_le_of_lt (by positivity) h3, h4.trans_le hw, h5⟩
  · rw [boxMotion_of_eq (hO.eq_of_notMem (χ p.2.2) hp)]
    exact ⟨h0, h1, h2⟩

variable (hS : IsPlaced s t m k S) (hL : IsFloor S L ζ)
include hS hL

/-- Each strand near the bottom is moved by translations, with the segments along the framing. -/
theorem exists_boxMotion_eq {b : ℝ × Bool} (hb : b ∈ L) :
    ∃ e : ℝ → ℝ × ℝ, (e 1).2 = 0 ∧ ∀ (χ : ℝ → ℝ) (z r : ℝ), |r| ≤ 1 / 4 →
      boxMotion Θ χ ((b.1, 0, z) + r • (0, -1, 0)) =
        (b.1, 0, z) + r • (0, -1, 0) + ((e (χ z)).1, (e (χ z)).2, 0) := by
  have h1 : (b.1, 0, 0) ∈ S.carrier := (hL.mem_iff _ hL.pos.le).2 ⟨le_rfl, b, hb, rfl⟩
  obtain ⟨-, -, N, hN, -⟩ := exists_of_mem_lowerLegs zero_le_one ((hS.bottom b.1).1 h1)
  obtain ⟨e, he, h2⟩ := h.exists_translation (x := b.1) (N := N)
    (le_trans hN (by norm_num))
  refine ⟨e, he, fun χ z r hr => boxMotion_of_eq_add ?_⟩
  have h3 := h2 (0 + r • -1) (by simpa using hr) (χ (z + r • 0))
  simpa using h3

/-- The framing near the bottom stays the same. -/
theorem fderiv_boxMotion {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {b : ℝ × Bool} (hb : b ∈ L) (z : ℝ) :
    fderiv ℝ (boxMotion Θ χ) (b.1, 0, z) (0, -1, 0) = (0, -1, 0) := by
  obtain ⟨O, hO, -⟩ := h.exists_support
  obtain ⟨e, -, he⟩ := h.exists_boxMotion_eq hS hL hb
  refine fderiv_boxMotion_apply hO hχ (w := ((e (χ z)).1, (e (χ z)).2, 0)) ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hr
  exact he χ z r hr.le

end IsFootMotion

/-- The stage of the motion at a height in the box: the whole motion up to `ζ / 3`, and none from
`2 ζ / 3` on. -/
def boxStage (ζ : ℝ) : ℝ → ℝ :=
  hump (ζ / 3) (2 * ζ / 3)

/-- The stage of the motion depends smoothly on the height. -/
theorem contDiff_boxStage (ζ : ℝ) : ContDiff ℝ ∞ (boxStage ζ) :=
  contDiff_hump

/-- Up to the height `ζ / 3` the stage is that of the whole motion. -/
theorem boxStage_of_le (hζ : 0 < ζ) {z : ℝ} (hz : z ≤ ζ / 3) : boxStage ζ z = 1 :=
  hump_eq_one (by linarith) hz

/-- From the height `2 * ζ / 3` on the stage is zero. -/
theorem boxStage_of_ge (hζ : 0 < ζ) {z : ℝ} (hz : 2 * ζ / 3 ≤ z) : boxStage ζ z = 0 :=
  hump_eq_zero (by linarith) hz

/-- The motion of the front face in the coordinates of the box of the tangle. -/
theorem levelMotion_raise (Θ : ℝ → ℝ × ℝ → ℝ × ℝ) {p : Space} (hp : 0 ≤ p 2) :
    levelMotion Θ (turnHeight 1 ζ) 1 (raise 1 p) =
      raise 1 !₂[(boxMotion Θ (boxStage ζ) (p 0, p 1, p 2)).1,
        (boxMotion Θ (boxStage ζ) (p 0, p 1, p 2)).2.1, p 2] := by
  have h2 : raise 1 p 2 = p 2 + 1 := by simp [raise]
  have e : turnHeight 1 ζ (p 2 + 1) = boxStage ζ (p 2) := by
    rw [turnHeight, boxStage, Real.smoothTransition.one_of_one_le (by linarith), Int.cast_one,
      one_mul, one_mul, hump, hump]
    ring_nf
  ext i
  fin_cases i <;> simp [levelMotion, boxMotion, h2, e]

namespace IsFootMotion

variable {s t m : ℕ} {π : Equiv.Perm ℕ} {Θ : ℝ → ℝ × ℝ → ℝ × ℝ} {d : ℕ → ℝ → ℝ × ℝ}
  {k : ℕ → ℕ} (h : IsFootMotion s m π Θ d)
include h

/-- The points from the height `2 * ζ / 3` on are not moved. -/
theorem boxMotion_of_ge (hζ : 0 < ζ) {p : ℝ × ℝ × ℝ} (hp : 2 * ζ / 3 ≤ p.2.2) :
    boxMotion Θ (boxStage ζ) p = p := by
  obtain ⟨O, hO, -⟩ := h.exists_support
  exact boxMotion_of_eq (by rw [boxStage_of_ge hζ hp, hO.2.1])

/-- Near a point whose height is at least `3 * ζ / 4` the motion is the identity. -/
theorem boxMotion_eventuallyEq (hζ : 0 < ζ) (p : ℝ × ℝ × ℝ) (hp : 3 * ζ / 4 ≤ p.2.2) :
    boxMotion Θ (boxStage ζ) =ᶠ[𝓝 p] id := by
  have h1 : 2 * ζ / 3 < p.2.2 := by linarith
  filter_upwards [continuous_snd.snd.continuousAt.eventually (lt_mem_nhds h1)] with q hq
  exact h.boxMotion_of_ge hζ hq.le

variable (hS : IsPlaced s t m k S) (hL : IsFloor S L ζ) (hw : 2 * ((s : ℝ) + m) ≤ S.width)
include hS hL hw

/-- **The framed tangle moved along with the feet.** -/
theorem exists_isMovedTo : ∃ S' : FramedTangleB a c,
    IsMovedTo (boxMotion Θ (boxStage ζ)) S S' ∧ IsPlaced s t m (k ∘ π.symm) S' := by
  obtain ⟨O, hO, hmem⟩ := h.exists_support
  have hχ := contDiff_boxStage ζ
  have hz : ∀ p, (boxMotion Θ (boxStage ζ) p).2.2 = p.2.2 := fun _ => rfl
  have hζ := hL.pos
  have hid := h.boxMotion_eventuallyEq hζ
  obtain ⟨S', hS'⟩ := KirbySteps.exists_isMovedTo S (contDiff_boxMotion hO.1 hχ)
    (injective_boxMotion hO hχ) (injective_fderiv_boxMotion hO hχ)
    (fun p _ ⟨h0, h1, h2, h3, h4⟩ => by
      obtain ⟨h5, h6, h7⟩ := h.boxMotion_mem hw (χ := boxStage ζ) h0 h1 (abs_lt.2 ⟨h2, h3⟩)
      exact ⟨h5, h6, (abs_lt.1 h7).1, (abs_lt.1 h7).2, h4⟩)
    (fun p hp ⟨h0, h1, h2, h3⟩ => by
      obtain h3 | h3 := h3
      · obtain ⟨-, b, hb, e⟩ := (hL.mem_iff p (h3.trans_le hζ.le)).1 hp
        have hp' : p = (b.1, 0, 0) := Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext h2 h3)
        obtain ⟨e, he, hΦ⟩ := h.exists_boxMotion_eq hS hL hb
        obtain ⟨h5, h6, -⟩ := h.boxMotion_mem hw (χ := boxStage ζ) h0 h1 (by rw [h2]; simp)
        have hΦ' := hΦ (boxStage ζ) 0 0 (by norm_num)
        rw [zero_smul, add_zero, boxStage_of_le hζ (by linarith), he, ← hp'] at hΦ'
        refine ⟨⟨h5, h6, ?_, Or.inl h3⟩, hp' ▸ h.fderiv_boxMotion hS hL hχ hb 0⟩
        rw [hΦ']
        simp [h2]
      · have h4 : 3 * ζ / 4 ≤ p.2.2 := by linarith [hL.lt_height]
        rw [(hid p h4).fderiv_eq, (hid p h4).eq_of_nhds, fderiv_id]
        exact ⟨⟨h0, h1, h2, Or.inr h3⟩, rfl⟩)
  have hH := hL.lt_height
  have hHS : S'.height = S.height := hS'.height_eq
  -- the strands near the bottom of the image
  have hbot : ∀ q : ℝ × ℝ × ℝ, q.2.2 ≤ ζ / 3 → (q ∈ S'.carrier ↔
      0 ≤ q.2.2 ∧ q.2.1 = 0 ∧ ∃ b ∈ L, Θ 1 (b.1, 0) = (q.1, 0)) := fun q hq => by
    rw [hS'.carrier_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hz] at hq
      obtain ⟨h0, b, hb, e⟩ := (hL.mem_iff p (by linarith)).1 hp
      have hΘ : Θ (boxStage ζ p.2.2) (p.1, p.2.1) = Θ 1 (b.1, 0) := by
        rw [e, boxStage_of_le hζ hq]
      obtain ⟨e', he', hΦ⟩ := h.exists_boxMotion_eq hS hL hb
      have hΦ' := hΦ (fun _ => 1) 0 0 (by norm_num)
      rw [zero_smul, add_zero, he'] at hΦ'
      have h2 : (Θ 1 (b.1, 0)).2 = 0 := by simpa [boxMotion] using congrArg (fun p => p.2.1) hΦ'
      refine ⟨h0, ?_, b, hb, ?_⟩
      · rw [boxMotion, hΘ, h2]
      · rw [boxMotion, hΘ]
        exact Prod.ext rfl h2
    · rintro ⟨h0, h1, b, hb, e⟩
      refine ⟨(b.1, 0, q.2.2), (hL.mem_iff _ (by simp only; linarith)).2 ⟨h0, b, hb, rfl⟩, ?_⟩
      rw [boxMotion, boxStage_of_le hζ hq, e]
      exact Prod.ext rfl (Prod.ext h1.symm rfl)
  have hflat := hS.hasBlackboardEnds.isFlatAt (z₀ := S.height) (Or.inr rfl)
  obtain ⟨δ, hδ, hflat⟩ := hflat
  refine ⟨S', hS', hasVerticalEnds_of_isVerticalAt
    (S'.toTangleB.isVerticalAt_zero_of_lines (ζ := ζ / 3) (by linarith) fun q hq hqz => ?_)
    (FramedTangleB.isVerticalAt_of_orientedCarrier_iff (T := S) (ζ₀ := 3 * ζ / 4) (by linarith)
      (fun q hq => (hS'.mem_orientedCarrier_iff hz hid hq).symm)
      (hHS ▸ hS.hasVerticalEnds.isVerticalAt (Or.inr rfl))),
    FramedTangleB.hasBlackboardEnds_of_forall_mem_framing
      (ρ := min ζ (min δ (S.height - ζ))) (lt_min hζ (lt_min hδ (by linarith)))
      fun q hq hqz => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨-, h1, h2⟩ := (hbot q hqz.le).1 hq
    exact ⟨h1, fun z h3 h4 => (hbot (q.1, 0, z) h4.le).2 ⟨h3.le, rfl, h2⟩⟩
  · obtain hqz | hqz := hqz
    · rw [hS'.framing_eq] at hq
      obtain ⟨q, hq, rfl⟩ := hq
      have h1 : q.1.2.2 ≤ ζ := (lt_of_lt_of_le hqz (min_le_left _ _)).le
      obtain ⟨v, hv⟩ := (exists_mem_framing_iff S).1 ⟨q.2, hq⟩
      obtain ⟨-, b, hb, e⟩ := (hL.mem_iff q.1 h1).1 (by
        rw [← S.toTangleB.image_fst_orientedCarrier]
        exact ⟨_, hv, rfl⟩)
      have e1 : q.1 = (b.1, 0, q.1.2.2) :=
        Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (Prod.ext_iff.1 e).2 rfl)
      show fderiv ℝ _ q.1 q.2 = _
      rw [hL.flat q hq h1, e1]
      exact h.fderiv_boxMotion hS hL hχ hb _
    · have h1 := (min_le_right ζ (min δ (S.height - ζ))).trans (min_le_left _ _)
      have h2 := (min_le_right ζ (min δ (S.height - ζ))).trans (min_le_right _ _)
      rw [hHS] at hqz
      rw [hS'.mem_framing_iff hz hid (by linarith)] at hq
      have h3 := S.toTangleB.snd_snd_mem_Icc_of_mem_orientedCarrier
        ((exists_mem_framing_iff S).1 ⟨q.2, hq⟩).choose_spec
      exact hflat q hq (abs_lt.2 ⟨by linarith, by linarith [h3.2]⟩)
  · rw [hbot (x, 0, 0) (by simp only; linarith), h.mem_lowerLegs_iff (by simp)]
    constructor
    · rintro ⟨-, -, b, hb, e⟩
      exact ⟨!₂[b.1, 0, 1], (hS.bottom b.1).1 ((hL.mem_iff _ hζ.le).2 ⟨le_rfl, b, hb, rfl⟩), rfl,
        rfl, e⟩
    · rintro ⟨p, hp, h1, h2, e⟩
      have e' : p = !₂[p 0, 0, 1] := by
        ext i
        fin_cases i
        · rfl
        · exact h1
        · exact h2
      rw [e'] at hp
      obtain ⟨-, b, hb, e''⟩ := (hL.mem_iff (p 0, 0, 0) hζ.le).1 ((hS.bottom _).2 hp)
      refine ⟨le_rfl, rfl, b, hb, ?_⟩
      have h3 : p 0 = b.1 := (Prod.ext_iff.1 e'').1
      have h4 : p 1 = 0 := h1
      rw [h3, h4] at e
      exact e
  · rw [hHS, ← hS.top x, hS'.carrier_eq]
    have key : ∀ x : ℝ, boxMotion Θ (boxStage ζ) (x, 0, S.height) = (x, 0, S.height) := fun x =>
      h.boxMotion_of_ge hζ (by simp only; linarith)
    exact ⟨fun ⟨p, hp, e⟩ => (injective_boxMotion hO hχ (e.trans (key x).symm)) ▸ hp,
      fun hp => ⟨_, hp, key x⟩⟩

omit hw in
/-- Each strand near the bottom is moved to the plane `y = 0` by the whole motion. -/
theorem apply_one_snd {b : ℝ × Bool} (hb : b ∈ L) : (Θ 1 (b.1, 0)).2 = 0 := by
  obtain ⟨e, he, hΦ⟩ := h.exists_boxMotion_eq hS hL hb
  have hΦ' := hΦ (fun _ => 1) 0 0 (by norm_num)
  rw [zero_smul, add_zero, he] at hΦ'
  simpa [boxMotion] using congrArg (fun p => p.2.1) hΦ'

omit hw in
/-- **The lower word after the motion.** -/
theorem botWord_eq (hS' : IsMovedTo (boxMotion Θ (boxStage ζ)) S S') {L' : List (ℝ × Bool)}
    (hmem : ∀ b, b ∈ L' ↔ b ∈ L)
    (hsort : L'.Pairwise fun b b' => (Θ 1 (b.1, 0)).1 < (Θ 1 (b'.1, 0)).1) :
    S'.botWord = L'.map Prod.snd := by
  have hζ := hL.pos
  refine (S'.toTangleB.faceWord_eq_map_snd false
    (L := L'.map fun b => ((Θ 1 (b.1, 0)).1, b.2)) (List.pairwise_map.2 hsort) fun x σ => ?_).trans
      (by simp [Function.comp_def])
  have key : ∀ x : ℝ, boxMotion Θ (boxStage ζ) (x, 0, 0) =
      ((Θ 1 (x, 0)).1, (Θ 1 (x, 0)).2, 0) := fun x => by
    rw [boxMotion, boxStage_of_le hζ (by simp only; linarith)]
  simp only [List.mem_map, Prod.mk.injEq, hS'.arc, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩
    have hb := (hmem b).1 hb
    obtain ⟨i, hi⟩ := (hL.mem_arc_iff b.1 b.2).1 hb
    exact ⟨i, by rw [hi, key, h.apply_one_snd hS hL hb]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨p, hp⟩ : ∃ p, p = S.arc i (if σ = false then 0 else 1) := ⟨_, rfl⟩
    rw [← hp] at hi
    have h0 : p.2.2 = 0 := congrArg (fun p => p.2.2) hi
    have h1 : p.2.1 = 0 := by
      rw [hp]
      split_ifs
      · exact (S.arc_zero_mem i).2.2.1
      · exact (S.arc_one_mem i).2.2.1
    have h2 : p = (p.1, 0, 0) := Prod.ext rfl (Prod.ext h1 h0)
    refine ⟨(p.1, σ), (hmem _).2 ((hL.mem_arc_iff _ _).2 ⟨i, hp.symm.trans h2⟩), ?_, rfl⟩
    rw [h2, key] at hi
    exact congrArg Prod.fst hi

omit hS hw in
/-- The upper word stays the same. -/
theorem topWord_eq (hS' : IsMovedTo (boxMotion Θ (boxStage ζ)) S S') :
    S'.topWord = S.topWord := by
  obtain ⟨L', hL', hmem', hword'⟩ := S.toTangleB.exists_list_faceWord_eq_map_snd true
  refine (S'.toTangleB.faceWord_eq_map_snd true hL' fun x σ => ?_).trans hword'.symm
  have hζ := hL.pos
  obtain ⟨O, hO, -⟩ := h.exists_support
  have key : boxMotion Θ (boxStage ζ) (x, 0, S.height) = (x, 0, S.height) :=
    h.boxMotion_of_ge hζ (by simp only; linarith [hL.lt_height])
  rw [hmem', hS'.height_eq]
  simp only [if_true, hS'.arc]
  exact exists_congr fun i => ⟨fun e => by rw [e, key], fun e =>
    injective_boxMotion hO (contDiff_boxStage ζ) (e.trans key.symm)⟩

omit hw in
/-- The motion is affine along the segments of a thin ribbon. -/
theorem exists_forall_boxMotion_eq :
    ∃ ε₀ ∈ Ioc (0 : ℝ) (1 / 4), ∀ q ∈ S.framing, ∀ r, |r| ≤ ε₀ →
      boxMotion Θ (boxStage ζ) (q.1 + r • q.2) = boxMotion Θ (boxStage ζ) q.1 +
        r • fderiv ℝ (boxMotion Θ (boxStage ζ)) q.1 q.2 := by
  have hζ := hL.pos
  obtain ⟨M, hM⟩ := S.isCompact_framing.exists_bound_of_continuousOn
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.2.2.2) (by fun_prop)
  refine ⟨min (1 / 4) (ζ / (4 * (|M| + 1))), ⟨lt_min (by norm_num) (by positivity),
    min_le_left _ _⟩, fun q hq r hr => ?_⟩
  obtain hz | hz := le_or_gt q.1.2.2 ζ
  · obtain ⟨v, hv⟩ := (exists_mem_framing_iff S).1 ⟨q.2, hq⟩
    obtain ⟨-, b, hb, e⟩ := (hL.mem_iff q.1 hz).1 (by
      rw [← S.toTangleB.image_fst_orientedCarrier]
      exact ⟨_, hv, rfl⟩)
    have e1 : q.1 = (b.1, 0, q.1.2.2) :=
      Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (Prod.ext_iff.1 e).2 rfl)
    obtain ⟨e, -, he⟩ := h.exists_boxMotion_eq hS hL hb
    have h0 := he (boxStage ζ) q.1.2.2 0 (by norm_num)
    rw [zero_smul, add_zero] at h0
    rw [hL.flat q hq hz, e1, he _ _ _ (hr.trans (min_le_left _ _)), h0,
      h.fderiv_boxMotion hS hL (contDiff_boxStage ζ) hb]
    abel
  · have h1 : |r * q.2.2.2| ≤ ζ / 4 := by
      have h2 : |q.2.2.2| ≤ |M| + 1 := (hM q hq).trans (by linarith [le_abs_self M])
      have h3 := hr.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h3
      rw [abs_mul]
      nlinarith [abs_nonneg r, abs_nonneg q.2.2.2]
    have h2 : 3 * ζ / 4 ≤ (q.1 + r • q.2).2.2 := by
      show 3 * ζ / 4 ≤ q.1.2.2 + r * q.2.2.2
      linarith [(abs_le.1 h1).1]
    have h3 := h.boxMotion_eventuallyEq hζ q.1 (by linarith)
    rw [(h.boxMotion_eventuallyEq hζ _ h2).eq_of_nhds, h3.eq_of_nhds, h3.fderiv_eq, fderiv_id]
    rfl

/-- **The relative 2-handlebody after the motion.** -/
theorem exists_isIsotopic (hS' : IsMovedTo (boxMotion Θ (boxStage ζ)) S S')
    (hp : IsPlaced s t m (k ∘ π.symm) S') : ∃ ε₀ > 0, ∀ (W : Handlebody s t) (ε : ℝ),
      W.IsBuiltFrom m k S → IsThin ε S → ε ≤ ε₀ →
        W.trace = (W.region.outside : Set Space) ∩
          (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε) →
        ∃ W', W.IsIsotopic W' ∧ W'.IsBuiltFrom m (k ∘ π.symm) S' := by
  obtain ⟨ε₀, ⟨h0, h1⟩, haff⟩ := h.exists_forall_boxMotion_eq hS hL
  refine ⟨ε₀, h0, fun W ε hW hε hε₀ htr => ?_⟩
  have hζ := hL.pos
  have hH : W.height = S.height + 2 := hW.height_eq
  have haff' : ∀ q ∈ S.framing, ∀ r, |r| ≤ ε → boxMotion Θ (boxStage ζ) (q.1 + r • q.2) =
      boxMotion Θ (boxStage ζ) q.1 + r • fderiv ℝ (boxMotion Θ (boxStage ζ)) q.1 q.2 :=
    fun q hq r hr => haff q hq r (hr.trans hε₀)
  have hF := h.isFaceIsotopy (t := t) hζ (H := W.height) (by linarith [hL.lt_height])
  have hlegs : ∀ {k : ℕ → ℕ} {p : Space}, p ∈ lowerLegs s m k ε →
      |p 1| ≤ 1 / 4 ∧ p 2 ≤ 1 := fun {k p} hp =>
    let ⟨h2, h3, _⟩ := exists_of_mem_lowerLegs hε.pos.le hp
    ⟨h3.trans (hε₀.trans h1), h2⟩
  -- the motion of the legs
  have hmove : ∀ {p : Space}, p ∈ lowerLegs s m k ε → levelMotion Θ (turnHeight 1 ζ) 1 p =
      !₂[(Θ 1 (p 0, p 1)).1, (Θ 1 (p 0, p 1)).2, p 2] := fun {p} hp => by
    obtain ⟨h2, h3, N, hN, hNs⟩ := exists_of_mem_lowerLegs hε.pos.le hp
    by_cases hN' : 2 * s ≤ N
    · exact levelMotion_eq Θ hζ (by linarith [hNs hN']) (by linarith)
    · have hN'' : (N : ℝ) + 1 ≤ 2 * s := by exact_mod_cast not_le.1 hN'
      have h4 : ∀ u, Θ u (p 0, p 1) = (p 0, p 1) := fun u =>
        h.apply_eq_self (Or.inl (by simp only; linarith [(abs_le.1 hN).2])) u
      rw [levelMotion, h4, h4]
  have hlow : levelMotion Θ (turnHeight 1 ζ) 1 '' lowerLegs s m k ε =
      lowerLegs s m (k ∘ π.symm) ε := by
    ext p'
    constructor
    · rintro ⟨p, hp, rfl⟩
      have e := hmove hp
      obtain ⟨h2, h3⟩ := hlegs hp
      obtain ⟨-, -, N, hN, -⟩ := exists_of_mem_lowerLegs hε.pos.le hp
      obtain ⟨e', he', hΘ⟩ := h.exists_translation (hN.trans (by norm_num))
      have h4 : (Θ 1 (p 0, p 1)).2 = p 1 := by rw [hΘ _ h2, Prod.snd_add, he', add_zero]
      rw [h4] at e
      rw [e]
      exact (h.mem_lowerLegs_iff (p' := !₂[(Θ 1 (p 0, p 1)).1, p 1, p 2]) h2).2
        ⟨p, hp, rfl, rfl, Prod.ext rfl h4⟩
    · intro hp'
      obtain ⟨p, hp, h2, h3, e⟩ := (h.mem_lowerLegs_iff (hlegs hp').1).1 hp'
      refine ⟨p, hp, (hmove hp).trans ?_⟩
      rw [e, h3]
      ext i
      fin_cases i <;> rfl
  have hthin : IsThin ε S' := hS'.isThin haff' hε fun p hp => by
    obtain ⟨h2, h3, h4, h5⟩ := hε.mem_box p hp
    obtain ⟨h6, h7, h8⟩ := h.boxMotion_mem hw (χ := boxStage ζ) (p := (p 0, p 1, p 2)) h2 h3 h4
    exact ⟨h6, h7, h8, h5⟩
  have himage : levelMotion Θ (turnHeight 1 ζ) 1 '' (raise 1 '' ribbon ε S) =
      raise 1 '' ribbon ε S' := by
    ext p'
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [levelMotion_raise Θ (hε.mem_box p hp).2.2.2.1]
      exact mem_image_of_mem _ ((hS'.mem_ribbon_iff haff').2 ⟨p, hp, rfl⟩)
    · rintro ⟨p', hp', rfl⟩
      obtain ⟨p, hp, e⟩ := (hS'.mem_ribbon_iff haff').1 hp'
      refine ⟨_, mem_image_of_mem _ hp, ?_⟩
      rw [levelMotion_raise Θ (hε.mem_box p hp).2.2.2.1, ← e]
      congr 1
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact (congrArg (fun p => p.2.2) e).symm
  have hup : ∀ p ∈ upperLegs t W.height ε, levelMotion Θ (turnHeight 1 ζ) 1 p = p := fun p hp => by
    obtain ⟨O, hO, -⟩ := h.exists_support
    refine levelMotion_of_eq ?_
    rw [turnHeight_of_ge 1 hζ (by linarith [hp.1, hL.lt_height]), mul_zero, hO.2.1]
  obtain ⟨W', h2, h3, -⟩ := hW.exists_isIsotopic_of_isCarriedTo htr hF
    (h.isCarriedTo hζ hW.handles_eq) hlow hup hp hS'.height_eq hthin himage
  exact ⟨W', h2, h3⟩

end IsFootMotion

end FurtherNotions.KirbySteps

end
