/-
The places of the strands of a cable, two of which cross.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CrossingPlane
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.MovedStrands

/-!
# Strands which cross

Two neighbouring strands of a cable change places, and one passes over the other.  In coordinates
round the crossing they are the model of a crossing, the straight strands are one of its smoothings,
and the strands turning back are the other one.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.crossPlace`, `FurtherTheorems.GraphLikeBasis.crossHeight`: the places
  and the heights of the strands.
* `FurtherTheorems.GraphLikeBasis.IsCrossPiece`: a set which is a model round the crossing and
  consists of straight strands elsewhere.

## Main results

* `FurtherTheorems.GraphLikeBasis.isCrossPiece_crossed`,
  `FurtherTheorems.GraphLikeBasis.isCrossPiece_straight`,
  `FurtherTheorems.GraphLikeBasis.isCrossPiece_turnback`
-/

noncomputable section

open Filter Function GilmerMasbaum Set
open Canon.Skein (bend crossingModel modelBox smoothingModelA smoothingModelB)
open Canon.Skein.LineKink (Space)
open scoped ContDiff Topology

namespace FurtherTheorems.GraphLikeBasis

variable {n : ℕ} (k k' : Fin n)

/-- The places of the strands of a cable at the level `v`: the strands `k` and `k'` cross at the
level `7 / 2`, and at the upper end each strand is in its own place. -/
def crossPlace (r : Fin n) (v : ℝ) : ℝ :=
  if r = k' then armPlace (strandPlace n k 0) (strandPlace n k' 0)
    ((v - 7 / 2) / armWidth (v - 7 / 2))
  else if r = k then armPlace (strandPlace n k 0) (strandPlace n k' 0)
    (-((v - 7 / 2) / armWidth (v - 7 / 2)))
  else strandPlace n r 0

/-- The heights of the strands at the level `v`: the strand `k'` passes over the other one. -/
def crossHeight (r : Fin n) (v : ℝ) : ℝ := if r = k' then bend ((v - 7 / 2) ^ 2) else 0

variable {k k'}

theorem contDiff_crossHeight (r : Fin n) : ContDiff ℝ ∞ (crossHeight k' r) := by
  unfold crossHeight
  split_ifs
  · exact contDiff_bend_sq.comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const

theorem contDiff_crossPlace (r : Fin n) : ContDiff ℝ ∞ (crossPlace k k' r) := by
  have h : ContDiff ℝ ∞ fun v : ℝ => (v - 7 / 2) / armWidth (v - 7 / 2) :=
    (contDiff_id.sub contDiff_const).div (contDiff_armWidth.comp (contDiff_id.sub contDiff_const))
      fun v => (armWidth_pos _).ne'
  unfold crossPlace
  split_ifs
  exacts [contDiff_armPlace.comp h, contDiff_armPlace.comp h.neg, contDiff_const]

/-- Above the crossing each strand is in its own place. -/
theorem crossPlace_of_ge (r : Fin n) {v : ℝ} (hv : 4 ≤ v) :
    crossPlace k k' r v = strandPlace n r 0 ∧ crossHeight k' r v = 0 := by
  have h : 1 / 2 ≤ |v - 7 / 2| := (by linarith : 1 / 2 ≤ v - 7 / 2).trans (le_abs_self _)
  have h1 : (v - 7 / 2) / armWidth (v - 7 / 2) = 1 := by
    rw [armWidth_of_le_abs h, abs_of_pos (by linarith), div_self (by linarith)]
  rw [crossPlace, crossHeight, h1, armPlace_one, armPlace_neg_one, bend_of_le_abs h]
  constructor <;> split_ifs <;> simp_all

/-- Below the crossing the two strands have changed places. -/
theorem crossPlace_of_le (r : Fin n) {v : ℝ} (hv : v ≤ 3) :
    crossPlace k k' r v = strandPlace n (Equiv.swap k k' r) 0 ∧ crossHeight k' r v = 0 := by
  have h : 1 / 2 ≤ |v - 7 / 2| := (by linarith : 1 / 2 ≤ -(v - 7 / 2)).trans (neg_le_abs _)
  have h1 : (v - 7 / 2) / armWidth (v - 7 / 2) = -1 := by
    rw [armWidth_of_le_abs h, abs_of_neg (by linarith), div_neg, div_self (by linarith)]
  rw [crossPlace, crossHeight, h1, neg_neg, armPlace_one, armPlace_neg_one, bend_of_le_abs h]
  constructor
  · split_ifs with h1 h2
    · rw [h1, Equiv.swap_apply_right]
    · rw [h2, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  · split_ifs <;> rfl

/-- Away from the crossing a strand stays in one place. -/
theorem exists_crossPlace_eq (r : Fin n) {v₀ : ℝ} (h : 20 < |v₀|) :
    ∃ r', ∀ᶠ v in 𝓝 v₀, crossPlace k k' r v = strandPlace n r' 0 ∧ crossHeight k' r v = 0 := by
  rcases lt_abs.1 h with h | h
  · exact ⟨r, (eventually_gt_nhds h).mono fun v hv => crossPlace_of_ge r (by linarith)⟩
  · exact ⟨Equiv.swap k k' r, (eventually_lt_nhds (by linarith : v₀ < -20)).mono fun v hv =>
      crossPlace_of_le r (by linarith)⟩

/-- The distance of two places. -/
theorem strandPlace_sub (r r' : Fin n) :
    strandPlace n r 0 - strandPlace n r' 0 = 4 * halfWidth n * ((r : ℝ) - r') := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.pos.ne'
  simp only [strandPlace, Skein.cableStrand, Skein.cableCentre, halfWidth]
  field_simp
  ring

/-- Different strands are apart. -/
theorem eq_of_abs_strandPlace_sub_le {r r' : Fin n}
    (h : |strandPlace n r 0 - strandPlace n r' 0| ≤ 2 * halfWidth n) : r = r' := by
  have hw := halfWidth_pos r
  rw [strandPlace_sub] at h
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have l : ((r : ℕ) : ℝ) < (r' : ℕ) + 1 := by nlinarith
  have u : ((r' : ℕ) : ℝ) < (r : ℕ) + 1 := by nlinarith
  have l' : (r : ℕ) < r' + 1 := by exact_mod_cast l
  have u' : (r' : ℕ) < r + 1 := by exact_mod_cast u
  exact Fin.ext (by omega)

/-- The two strands are at places between theirs, and the other ones in their own places. -/
theorem crossPlace_cases (r : Fin n) (v : ℝ) : (r = k ∨ r = k') ∧
      (∃ a, crossPlace k k' r v = armPlace (strandPlace n k 0) (strandPlace n k' 0) a) ∨
    r ≠ k ∧ r ≠ k' ∧ crossPlace k k' r v = strandPlace n r 0 := by
  unfold crossPlace
  split_ifs with h1 h2
  exacts [.inl ⟨.inr h1, _, rfl⟩, .inl ⟨.inl h2, _, rfl⟩, .inr ⟨h2, h1, rfl⟩]

variable (hk : (k : ℕ) + 1 = k')
include hk

theorem strandPlace_lt : strandPlace n k 0 < strandPlace n k' 0 := by
  have h := strandPlace_sub k' k
  rw [← hk] at h
  push_cast at h
  linarith [halfWidth_pos k]

/-- The places between two neighbouring strands are away from the other ones. -/
theorem halfWidth_lt_abs_sub {r : Fin n} (h1 : r ≠ k) (h2 : r ≠ k') (a : ℝ) :
    2 * halfWidth n <
      |armPlace (strandPlace n k 0) (strandPlace n k' 0) a - strandPlace n r 0| := by
  have h := strandPlace_sub k' k
  rw [← hk] at h
  push_cast at h
  have hw := halfWidth_pos k
  obtain ⟨l, u⟩ := abs_lt.1 (abs_armPlace_sub_lt (strandPlace_lt hk) a)
  have hr := strandPlace_sub r k
  rcases lt_or_gt_of_ne (fun e => h1 (Fin.ext e) : (r : ℕ) ≠ k) with hlt | hgt
  · have : (r : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    nlinarith
  · have : (k : ℝ) + 2 ≤ r := by
      have : (k : ℕ) + 1 ≠ r := fun e => h2 (Fin.ext (e.symm.trans hk))
      exact_mod_cast (by omega : (k : ℕ) + 2 ≤ r)
    refine lt_of_lt_of_le ?_ (neg_le_abs _)
    nlinarith

/-- The places between two neighbouring strands are not far. -/
theorem abs_armPlace_le (a : ℝ) :
    |armPlace (strandPlace n k 0) (strandPlace n k' 0) a| ≤ 20 := by
  obtain ⟨l, u⟩ := abs_lt.1 (abs_armPlace_sub_lt (strandPlace_lt hk) a)
  obtain ⟨h1, h2⟩ := strandPlace_mem k (t := 0) (by norm_num)
  obtain ⟨h3, h4⟩ := strandPlace_mem k' (t := 0) (by norm_num)
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The strands are not far, and not high. -/
theorem abs_crossPlace_le (r : Fin n) (v : ℝ) :
    |crossPlace k k' r v| ≤ 20 ∧ |crossHeight k' r v| ≤ 20 := by
  constructor
  · rcases crossPlace_cases (k := k) (k' := k') r v with ⟨-, a, ha⟩ | ⟨-, -, ha⟩
    · rw [ha]
      exact abs_armPlace_le hk a
    · rw [ha]
      obtain ⟨h1, h2⟩ := strandPlace_mem r (t := 0) (by norm_num)
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · unfold crossHeight
    split_ifs
    exacts [(abs_bend_lt_one _).le.trans (by norm_num), by norm_num]

/-- The strands are disjoint at every level. -/
theorem eq_of_crossPlace_eq (v : ℝ) (r r' : Fin n) {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-1 : ℝ) 1) (h : crossPlace k k' r v - halfWidth n * t =
      crossPlace k k' r' v - halfWidth n * t') (hh : crossHeight k' r v = crossHeight k' r' v) :
    r = r' := by
  have hw := halfWidth_pos k
  have hd : |crossPlace k k' r v - crossPlace k k' r' v| ≤ 2 * halfWidth n := by
    rw [show crossPlace k k' r v - crossPlace k k' r' v = halfWidth n * (t - t') by linarith,
      abs_mul, abs_of_pos hw, mul_comm]
    gcongr
    exact abs_le.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩
  rcases le_or_gt 4 v with hv | hv
  · rw [(crossPlace_of_ge r hv).1, (crossPlace_of_ge r' hv).1] at hd
    exact eq_of_abs_strandPlace_sub_le hd
  rcases le_or_gt v 3 with hv' | hv'
  · rw [(crossPlace_of_le r hv').1, (crossPlace_of_le r' hv').1] at hd
    exact (Equiv.swap k k').injective (eq_of_abs_strandPlace_sub_le hd)
  have hb : bend ((v - 7 / 2) ^ 2) ≠ 0 :=
    (bend_pos_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)).ne'
  rcases crossPlace_cases (k := k) (k' := k') r v with ⟨h1, a, ha⟩ | ⟨h1, h2, ha⟩ <;>
    rcases crossPlace_cases (k := k) (k' := k') r' v with ⟨h1', a', ha'⟩ | ⟨h1', h2', ha'⟩
  · have hkk : k ≠ k' := fun e => by rw [e] at hk; omega
    unfold crossHeight at hh
    rcases h1 with rfl | rfl <;> rcases h1' with rfl | rfl <;> simp_all
  · rw [ha, ha'] at hd
    exact absurd hd (halfWidth_lt_abs_sub hk h1' h2' a).not_ge
  · rw [ha, ha', abs_sub_comm] at hd
    exact absurd hd (halfWidth_lt_abs_sub hk h1 h2 a').not_ge
  · rw [ha, ha'] at hd
    exact eq_of_abs_strandPlace_sub_le hd

/-! ### Round the crossing -/

omit hk in
/-- The points round the crossing. -/
theorem mem_crossMap_modelBox {x y u d : ℝ} {c : Space} (h0 : c 0 = armPlace x y (d / armWidth u))
    (h1 : c 1 = 7 / 2 + u) (hu : |u| < 1) (hd : |d| < 1) (h2 : |c 2| < 1) :
    c ∈ crossMap x y '' modelBox := by
  obtain ⟨u1, u2⟩ := abs_lt.1 hu
  obtain ⟨d1, d2⟩ := abs_lt.1 hd
  refine ⟨!₂[(u + d) / 2, (u - d) / 2, c 2], fun i => ?_, ?_⟩
  · fin_cases i
    exacts [abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩,
      abs_lt.2 ⟨by simp; linarith, by simp; linarith⟩, h2]
  · have e1 : (u + d) / 2 - (u - d) / 2 = d := by ring
    have e2 : (u + d) / 2 + (u - d) / 2 = u := by ring
    ext i
    fin_cases i
    · simp [crossMap, e1, e2, h0]
    · simp [crossMap, e2, h1]
    · simp [crossMap]

/-- Where the places between two neighbouring strands are places of strands. -/
theorem armPlace_eq_strandPlace_iff {r : Fin n} {a : ℝ} :
    armPlace (strandPlace n k 0) (strandPlace n k' 0) a = strandPlace n r 0 ↔
      r = k ∧ a = -1 ∨ r = k' ∧ a = 1 := by
  have hinj := (strictMono_armPlace (strandPlace_lt hk)).injective
  constructor
  · intro h
    by_cases h1 : r = k
    · exact .inl ⟨h1, hinj (by rw [h, h1, armPlace_neg_one])⟩
    by_cases h2 : r = k'
    · exact .inr ⟨h2, hinj (by rw [h, h2, armPlace_one])⟩
    have := halfWidth_lt_abs_sub hk h1 h2 a
    rw [h, sub_self, abs_zero] at this
    linarith [halfWidth_pos k]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [armPlace_neg_one, armPlace_one]

/-- The lines of the plane `T` in space. -/
def flatLines (T : Set (ℝ × ℝ)) : Set Space := {c | c 2 = 0 ∧ (c 0, c 1) ∈ T}

/-- The strands of which `k` and `k'` cross in space. -/
def crossedLines (k k' : Fin n) : Set Space :=
  {c | ∃ r, c 0 = crossPlace k k' r (c 1) ∧ c 2 = crossHeight k' r (c 1)}

/-- A set of space is the model `D` round the crossing of the strands `k` and `k'` and consists of
the straight strands elsewhere. -/
structure IsCrossPiece (k k' : Fin n) (D T : Set Space) : Prop where
  /-- In the coordinates round the crossing the set is the model. -/
  inside : ∀ p ∈ modelBox,
    crossMap (strandPlace n k 0) (strandPlace n k' 0) p ∈ T ↔ p ∈ D
  /-- Elsewhere it consists of the straight strands. -/
  outside : ∀ c ∉ crossMap (strandPlace n k 0) (strandPlace n k' 0) '' modelBox, |c 1| ≤ 24 →
    (c ∈ T ↔ c 2 = 0 ∧ ∃ r, c 0 = strandPlace n r 0)

omit hk in
/-- The two places at a level near the crossing belong to the coordinates round it. -/
theorem mem_of_strandPlace {c : Space} (h2 : c 2 = 0) (hu : |c 1 - 7 / 2| < 1 / 2) {r : Fin n}
    (hr : r = k ∨ r = k') (h0 : c 0 = strandPlace n r 0) :
    c ∈ crossMap (strandPlace n k 0) (strandPlace n k' 0) '' modelBox := by
  set u := c 1 - 7 / 2 with hu'
  have hw := armWidth_pos u
  have hlt : armWidth u < 1 := (armWidth_le u).trans_lt (by linarith)
  have h1 : c 1 = 7 / 2 + u := by linarith
  have h2' : |c 2| < 1 := by rw [h2]; norm_num
  rcases hr with rfl | rfl
  · refine mem_crossMap_modelBox (d := -armWidth u) ?_ h1 (by linarith) ?_ h2'
    · rw [neg_div, div_self hw.ne', armPlace_neg_one, h0]
    · rwa [abs_neg, abs_of_pos hw]
  · refine mem_crossMap_modelBox (d := armWidth u) ?_ h1 (by linarith) ?_ h2'
    · rw [div_self hw.ne', armPlace_one, h0]
    · rwa [abs_of_pos hw]

/-- **The strands which cross** are the model of a crossing. -/
theorem isCrossPiece_crossed : IsCrossPiece k k' crossingModel (crossedLines k k') := by
  have hkk : k ≠ k' := fun e => by rw [e] at hk; omega
  have hinj := (strictMono_armPlace (strandPlace_lt hk)).injective
  refine ⟨fun p _ => ?_, fun c hc _ => ?_⟩
  · have h1 : crossMap (strandPlace n k 0) (strandPlace n k' 0) p 1 - 7 / 2 = p 0 + p 1 :=
      add_sub_cancel_left _ _
    have hw := (armWidth_pos (p 0 + p 1)).ne'
    constructor
    · rintro ⟨r, ha, hb⟩
      rw [crossPlace, h1] at ha
      rw [crossHeight, h1] at hb
      split_ifs at ha hb with e1 e2
      · have := hinj ha
        rw [div_left_inj' hw] at this
        have hp1 : p 1 = 0 := by linarith
        rw [hp1, add_zero] at hb
        exact .inl ⟨hp1, hb⟩
      · have := hinj ha
        rw [← neg_div, div_left_inj' hw] at this
        exact .inr ⟨by linarith, hb⟩
      · rcases (armPlace_eq_strandPlace_iff hk).1 ha with h | h
        exacts [absurd h.1 e2, absurd h.1 e1]
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · refine ⟨k', ?_, ?_⟩
        · rw [crossPlace, if_pos rfl, h1]
          simp [crossMap, ha]
        · rw [crossHeight, if_pos rfl, h1, ha, add_zero]
          exact hb
      · refine ⟨k, ?_, ?_⟩
        · rw [crossPlace, if_neg hkk, if_pos rfl, h1]
          simp [crossMap, ha, neg_div]
        · rw [crossHeight, if_neg hkk]
          exact hb
  · rcases le_or_gt 4 (c 1) with hv | hv
    · refine ⟨fun ⟨r, h0, h2⟩ => ?_, fun ⟨h2, r, h0⟩ => ⟨r, ?_⟩⟩
      · rw [(crossPlace_of_ge r hv).1] at h0
        exact ⟨h2.trans (crossPlace_of_ge (k := k) r hv).2, r, h0⟩
      · rw [(crossPlace_of_ge r hv).1, (crossPlace_of_ge (k := k) r hv).2]
        exact ⟨h0, h2⟩
    rcases le_or_gt (c 1) 3 with hv' | hv'
    · refine ⟨fun ⟨r, h0, h2⟩ => ?_, fun ⟨h2, r, h0⟩ => ⟨Equiv.swap k k' r, ?_⟩⟩
      · rw [(crossPlace_of_le r hv').1] at h0
        exact ⟨h2.trans (crossPlace_of_le (k := k) r hv').2, _, h0⟩
      · rw [(crossPlace_of_le _ hv').1, (crossPlace_of_le (k := k) _ hv').2, Equiv.swap_apply_self]
        exact ⟨h0, h2⟩
    have hu : |c 1 - 7 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    constructor
    · rintro ⟨r, h0, h2⟩
      unfold crossPlace at h0
      unfold crossHeight at h2
      have h1 : c 1 = 7 / 2 + (c 1 - 7 / 2) := by ring
      split_ifs at h0 h2 with e1 e2
      · exact absurd (mem_crossMap_modelBox h0 h1 (by linarith) (by linarith)
          (h2 ▸ abs_bend_lt_one _)) hc
      · rw [← neg_div] at h0
        exact absurd (mem_crossMap_modelBox h0 h1 (by linarith) (by rw [abs_neg]; linarith)
          (by rw [h2]; norm_num)) hc
      · exact ⟨h2, r, h0⟩
    · rintro ⟨h2, r, h0⟩
      by_cases h : r = k ∨ r = k'
      · exact absurd (mem_of_strandPlace h2 hu h h0) hc
      · obtain ⟨h1', h2'⟩ := not_or.1 h
        refine ⟨r, ?_, ?_⟩
        · rw [crossPlace, if_neg h2', if_neg h1', h0]
        · rw [crossHeight, if_neg h2', h2]

/-- **The straight strands** are the first smoothing. -/
theorem isCrossPiece_straight : IsCrossPiece k k' smoothingModelA
    (flatLines (strandLines n (Icc (-24) 24))) := by
  refine ⟨fun p hp => ?_, fun c _ hv => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩⟩
  · have hw := armWidth_pos (p 0 + p 1)
    have hs := armWidth_sq (p 0 + p 1)
    have key : p ∈ smoothingModelA ↔ p 2 = 0 ∧ ((p 0 - p 1) / armWidth (p 0 + p 1) = -1 ∨
        (p 0 - p 1) / armWidth (p 0 + p 1) = 1) := by
      rw [div_eq_iff hw.ne', div_eq_iff hw.ne', neg_one_mul, one_mul, or_comm,
        ← sq_eq_sq_iff_eq_or_eq_neg, hs]
      exact ⟨fun h => ⟨h.2, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], h.1⟩⟩
    have h1 : 7 / 2 + (p 0 + p 1) ∈ Icc (-24 : ℝ) 24 := by
      have h0 := abs_lt.1 (hp 0)
      have h1 := abs_lt.1 (hp 1)
      constructor <;> linarith
    rw [key]
    constructor
    · rintro ⟨h2, -, r, hr⟩
      exact ⟨h2, ((armPlace_eq_strandPlace_iff hk).1 hr).imp (·.2) (·.2)⟩
    · rintro ⟨h2, h | h⟩
      · exact ⟨h2, h1, k, (armPlace_eq_strandPlace_iff hk).2 (.inl ⟨rfl, h⟩)⟩
      · exact ⟨h2, h1, k', (armPlace_eq_strandPlace_iff hk).2 (.inr ⟨rfl, h⟩)⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hv
    exact ⟨by show -24 ≤ c 1; linarith, by show c 1 ≤ 24; linarith⟩

/-- **The strands which turn back** are the second smoothing. -/
theorem isCrossPiece_turnback : IsCrossPiece k k' smoothingModelB
    (flatLines (turnbackLines n k k')) := by
  have hinj := (strictMono_armPlace (strandPlace_lt hk)).injective
  refine ⟨fun p hp => ?_, fun c hc hv => ?_⟩
  · have hlev : crossMap (strandPlace n k 0) (strandPlace n k' 0) p 1 - 7 / 2 = p 0 + p 1 :=
      add_sub_cancel_left _ _
    have h1 : 7 / 2 + (p 0 + p 1) ∈ Icc (-24 : ℝ) 24 := by
      have h0 := abs_lt.1 (hp 0)
      have h1 := abs_lt.1 (hp 1)
      constructor <;> linarith
    have hw : ∀ {τ}, |p 0 + p 1| = armWidth τ → armWidth (armWidth τ) = armWidth (p 0 + p 1) :=
      fun {τ} h => by rw [← h, armWidth_abs]
    have key : p ∈ smoothingModelB ↔ p 2 = 0 ∧ |p 0 + p 1| = armWidth (p 0 - p 1) := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (armWidth_pos _).le, sq_abs, armWidth_sq]
      exact ⟨fun h => ⟨h.2, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], h.1⟩⟩
    rw [key]
    constructor
    · rintro ⟨h2, -, ⟨r, hr1, hr2, hr⟩ | ⟨τ, hτ, h⟩⟩
      · rcases (armPlace_eq_strandPlace_iff hk).1 hr with h | h
        exacts [absurd h.1 hr1, absurd h.1 hr2]
      · rw [hlev] at hτ
        have := hinj h
        rw [hw hτ, div_left_inj' (armWidth_pos _).ne'] at this
        exact ⟨h2, this ▸ hτ⟩
    · rintro ⟨h2, h⟩
      refine ⟨h2, h1, .inr ⟨p 0 - p 1, ?_, ?_⟩⟩
      · rw [hlev, h]
      · rw [hw h]
        rfl
  · have h1 : c 1 = 7 / 2 + (c 1 - 7 / 2) := by ring
    obtain ⟨v1, v2⟩ := abs_le.1 hv
    constructor
    · rintro ⟨h2, -, ⟨r, -, -, hr⟩ | ⟨τ, hτ, h⟩⟩
      · exact ⟨h2, r, hr⟩
      rcases lt_or_ge |τ| (1 / 2) with hlt | hge
      · refine absurd (mem_crossMap_modelBox (u := c 1 - 7 / 2) (d := τ) ?_ h1 ?_ (by linarith)
          (by rw [h2]; norm_num)) hc
        · exact h.trans (by rw [← hτ, armWidth_abs])
        · rw [hτ]
          exact (armWidth_le τ).trans_lt (by linarith)
      · have h0 : 0 < |τ| := by linarith
        rw [armWidth_of_le_abs hge, armWidth_of_le_abs (by rwa [abs_abs]), abs_abs] at h
        rcases le_total 0 τ with hτ0 | hτ0
        · rw [abs_of_nonneg hτ0, div_self (by rintro rfl; simp at h0), armPlace_one] at h
          exact ⟨h2, k', h⟩
        · rw [abs_of_nonpos hτ0, div_neg, div_self (by rintro rfl; simp at h0),
            armPlace_neg_one] at h
          exact ⟨h2, k, h⟩
    · rintro ⟨h2, r, hr⟩
      refine ⟨h2, ⟨by show -24 ≤ c 1; linarith, by show c 1 ≤ 24; linarith⟩, ?_⟩
      by_cases h : r = k ∨ r = k'
      · have hu : 1 / 2 ≤ |c 1 - 7 / 2| := not_lt.1 fun hu =>
          hc (mem_of_strandPlace h2 hu h hr)
        have hw := armWidth_of_le_abs hu
        have h0 : |c 1 - 7 / 2| ≠ 0 := by linarith
        rcases h with rfl | rfl
        · refine .inr ⟨-|c 1 - 7 / 2|, ?_, ?_⟩
          · rw [← armWidth_abs, abs_neg, abs_abs, armWidth_abs, hw]
          · rw [← armWidth_abs (-_), abs_neg, abs_abs, armWidth_abs, hw, armWidth_abs, hw, neg_div,
              div_self h0, armPlace_neg_one, hr]
        · refine .inr ⟨|c 1 - 7 / 2|, ?_, ?_⟩
          · rw [armWidth_abs, hw]
          · rw [armWidth_abs, hw, armWidth_abs, hw, div_self h0, armPlace_one, hr]
      · obtain ⟨h1', h2'⟩ := not_or.1 h
        exact .inl ⟨r, h1', h2', hr⟩

end FurtherTheorems.GraphLikeBasis
