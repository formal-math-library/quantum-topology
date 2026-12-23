/-
The crossings of the circles of a winding with the lower circles.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Windings

/-!
# The crossings of a winding

A circle of the family of `A` meets the lower circles either in a straight crossing, at an angle
of a level of its band, or, when it is wound, on a winding piece at an angle of a radius and a
level of turns.  The index of a crossing does not depend on the translate.

## Main definitions

* `FloerTheory.TorsionNonvanishing.Crossing`: the indices.
* `FloerTheory.TorsionNonvanishing.WindFrame.crossings`: those of one upper and one lower circle.
* `FloerTheory.TorsionNonvanishing.WindFrame.crossingPoint`: their points.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.bijOn_crossingPoint`: the indices
  are in bijection with the points.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.crosses_lower_family`: the circles
  are transverse.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- The index of a crossing: straight at an angle of the band, or wound in the dual band `i` on a
piece, at an angle and a level of turns. -/
inductive Crossing (k : ℕ)
  | straight (s : ℝ)
  | wound (i : Fin k) (P : Piece) (x : ℝ) (l : ℤ)

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The angles of a lower circle in the part of a dual band with a piece. -/
def pieceLevel (P : Piece) (i : Fin k) (a : Fin d) : Set ℝ :=
  if P = Piece.far then F.farLevel i a else F.nearLevel i a

open scoped Classical in
/-- The angles of the straight crossings of a circle of the family of `A` with a lower circle. -/
def straightLevel (A : Finset (Fin k)) (j a : Fin d) : Set ℝ :=
  extend F.idx (fun i => if i ∈ A then F.level (F.idx i) a else F.nearLevel i a)
    (fun j => F.level j a) j

/-- The indices of the crossings of the upper circle `j` of `A` with the lower circle `a`. -/
def crossings (A : Finset (Fin k)) (n : ℤ) (j a : Fin d) : Set (Crossing k) :=
  {c | match c with
    | .straight s => s ∈ Ico 0 (2 * π) ∧ s ∈ F.straightLevel A j a
    | .wound i P x l => i ∈ A ∧ F.idx i = j ∧ x ∈ Ico 0 (2 * π) ∧ x ∈ F.pieceLevel P i a ∧
        l ∈ P.levels n}

/-- The height of the wound translate on a piece at an angle and a level of turns. -/
def crossingHeight (n : ℤ) (h : Fin d → ℝ → ℝ) (i : Fin k) (P : Piece) (x : ℝ) (l : ℤ) : ℝ :=
  invFunOn (F.windAngle n h i) P.heights (x + l * (2 * π))

/-- The point of a crossing of the translates by `h`. -/
def crossingPoint (A : Finset (Fin k)) (n : ℤ) (h : Fin d → ℝ → ℝ) (j : Fin d) : Crossing k → X
  | .straight s => F.windBand A n j (s, h j s)
  | .wound i P x l => F.dual i (x, F.crossingHeight n h i P x l)

/-- The indices of generators: a bijection to the lower circles and a crossing on each upper
circle. -/
def GeneratorIndex (A : Finset (Fin k)) (n : ℤ) : Type :=
  {c : Equiv.Perm (Fin d) × (Fin d → Crossing k) // ∀ j, c.2 j ∈ F.crossings A n j (c.1 j)}

/-- The part of a dual band with a piece, as a band in which the lower circles are radii. -/
theorem exists_pieceBand (P : Piece) (i : Fin k) : ∃ e : ℝ, |e| + 1 / 4 ≤ 1 ∧
    (∀ t ∈ Icc P.lo P.hi, |4 * (t - e)| < 1) ∧
    IsRadialFamily (subBand (F.dual i) e (1 / 4)) F.lower
      (F.pieceLevel P i) := by
  unfold pieceLevel
  rcases P with _ | _ | _
  · refine ⟨-3 / 4, by norm_num, fun t ht => ?_, by simpa using F.isRadial_near i⟩
    simp only [Piece.lo, Piece.hi, mem_Icc] at ht
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine ⟨-3 / 4, by norm_num, fun t ht => ?_, by simpa using F.isRadial_near i⟩
    simp only [Piece.lo, Piece.hi, mem_Icc] at ht
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine ⟨3 / 4, by norm_num, fun t ht => ?_, by simpa using F.isRadial_far i⟩
    simp only [Piece.lo, Piece.hi, mem_Icc] at ht
    exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The angles of a piece are outside the gap. -/
theorem gap_lt_of_mem_pieceLevel {P : Piece} {i : Fin k} {a : Fin d} {x : ℝ}
    (hx : x ∈ F.pieceLevel P i a) (l : ℤ) : F.gap < |x - l * (2 * π)| := by
  unfold pieceLevel at hx
  split_ifs at hx
  · exact F.far_gap i a x hx l
  · exact F.near_gap i a x hx l

/-- They repeat with the period. -/
theorem add_mem_pieceLevel_iff (P : Piece) (i : Fin k) (a : Fin d) (x : ℝ) (m : ℤ) :
    x + m * (2 * π) ∈ F.pieceLevel P i a ↔ x ∈ F.pieceLevel P i a := by
  obtain ⟨e, he, -, hrad⟩ := F.exists_pieceBand P i
  exact hrad.add_int_mul_mem_iff (isBand_subBand (F.isBand_dual i) (by norm_num) he) a x m

/-- On a piece a point of a dual band is on a lower circle at the angles of the piece. -/
theorem dual_mem_lower_iff {P : Piece} {i : Fin k} {a : Fin d} {x t : ℝ} (ht : t ∈ P.heights) :
    F.dual i (x, t) ∈ range (F.lower a) ↔ x ∈ F.pieceLevel P i a := by
  obtain ⟨e, -, hu, hrad⟩ := F.exists_pieceBand P i
  rw [← hrad.mem_iff a (x, 4 * (t - e)) (hu t (Ioo_subset_Icc_self ht)), subBand,
    show (1 / 4 : ℝ) * (4 * (t - e)) + e = t by ring]

variable {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- The straight angles of a wound circle are those of its upper circle. -/
theorem straightLevel_idx_of_mem {i : Fin k} (hi : i ∈ A) (a : Fin d) :
    F.straightLevel A (F.idx i) a = F.level (F.idx i) a := by
  rw [straightLevel, F.idx.injective.extend_apply, if_pos hi]

/-- In the band of a circle that is not wound the lower circles are radii at the straight
angles. -/
theorem isRadialFamily_windBand (n : ℤ) {j : Fin d} (hj : ∀ i ∈ A, F.idx i ≠ j) :
    IsRadialFamily (F.windBand A n j) F.lower (F.straightLevel A j) := by
  by_cases hr : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hr
    have hi : i ∉ A := fun hi => hj i hi rfl
    rw [F.windBand_of_notMem n hi, show F.straightLevel A (F.idx i) = F.nearLevel i from
      funext fun a => by rw [straightLevel, F.idx.injective.extend_apply, if_neg hi]]
    exact F.isRadial_near i
  · rw [F.windBand_of_notMem_range A n hr, show F.straightLevel A j = F.level j from
      funext fun a => extend_apply' _ _ _ hr]
    exact F.isRadial_band j

/-- The straight angles repeat with the period. -/
theorem add_mem_straightLevel_iff (A : Finset (Fin k)) [RiemannSurface X] (j a : Fin d) (s : ℝ)
    (m : ℤ) : s + m * (2 * π) ∈ F.straightLevel A j a ↔ s ∈ F.straightLevel A j a := by
  by_cases hj : ∀ i ∈ A, F.idx i ≠ j
  · exact (F.isRadialFamily_windBand 0 hj).add_int_mul_mem_iff (F.isBand_windBand A 0 j) a s m
  · push Not at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [F.straightLevel_idx_of_mem hi]
    exact (F.isRadial_band _).add_int_mul_mem_iff (F.isBand_band _) a s m

/-- At a straight angle the band of a winding is on the lower circle. -/
theorem windBand_mem_lower {j a : Fin d} {s y : ℝ} (hs : s ∈ F.straightLevel A j a)
    (hy : |y| < 1) : F.windBand A n j (s, y) ∈ range (F.lower a) := by
  by_cases hj : ∀ i ∈ A, F.idx i ≠ j
  · exact ((F.isRadialFamily_windBand n hj).mem_iff a (s, y) hy).2 hs
  · push Not at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [F.straightLevel_idx_of_mem hi] at hs
    rw [F.windBand_eq_band_of_mem_level hi hs hy]
    exact ((F.isRadial_band _).mem_iff a (s, y) hy).2 hs

namespace IsSmallTranslate

variable {F} (hh : F.IsSmallTranslate n h)

include hh

/-- The height of a wound crossing. -/
theorem crossingHeight_spec {i : Fin k} {P : Piece} {a : Fin d} {x : ℝ} {l : ℤ}
    (hx : x ∈ Ico 0 (2 * π)) (hxP : x ∈ F.pieceLevel P i a) (hl : l ∈ P.levels n) :
    F.crossingHeight n h i P x l ∈ P.heights ∧
      F.windAngle n h i (F.crossingHeight n h i P x l) = x + l * (2 * π) := by
  obtain ⟨t, ht, -⟩ := hh.existsUnique_height i P
    (F.mem_Ioo_of_gap hx (F.gap_lt_of_mem_pieceLevel hxP)) hl
  exact ⟨invFunOn_mem ⟨t, ht⟩, invFunOn_eq ⟨t, ht⟩⟩

/-- A wound circle meets the lower circles at straight angles, where it runs as the upper circle
near by, or on the pieces. -/
theorem eq_straight_or_wound [RiemannSurface X] {i : Fin k} (hi : i ∈ A) {a : Fin d} {s : ℝ}
    (hmem : F.family A n h (F.idx i) (Circle.exp s) ∈ range (F.lower a)) :
    (s ∈ F.level (F.idx i) a ∧ ∀ᶠ r in 𝓝 s,
        F.family A n h (F.idx i) (Circle.exp r) = F.band (F.idx i) (r, h (F.idx i) r)) ∨
      ∃ (P : Piece) (x t : ℝ) (l : ℤ), x ∈ Ico 0 (2 * π) ∧ x ∈ F.pieceLevel P i a ∧
        l ∈ P.levels n ∧ t ∈ P.heights ∧ F.windAngle n h i t = x + l * (2 * π) ∧
        F.family A n h (F.idx i) (Circle.exp s) = F.dual i (x, t) := by
  have hev : ∀ r, F.family A n h (F.idx i) (Circle.exp r) =
      F.twist n i (F.band (F.idx i) (r, h (F.idx i) r)) := fun r => by
    rw [F.family_exp A n (hh.periodic _), F.windBand_of_mem n hi]; rfl
  have hstr : F.band (F.idx i) (s, h (F.idx i) s) ∈ range (F.lower a) →
      s ∈ F.level (F.idx i) a ∧ ∀ᶠ r in 𝓝 s,
        F.family A n h (F.idx i) (Circle.exp r) = F.band (F.idx i) (r, h (F.idx i) r) := by
    intro hb
    have hs : s ∈ F.level (F.idx i) a :=
      ((F.isRadial_band _).mem_iff a (s, h (F.idx i) s) (hh.abs_lt _ s)).1 hb
    obtain ⟨p, hp, he⟩ := F.level_middle i a s hs _ (hh.abs_lt (F.idx i) s)
    have hV : F.dual i '' (univ ×ˢ Ioo (-13 / 20 : ℝ) (13 / 20)) ∈
        𝓝 (F.band (F.idx i) (s, h (F.idx i) s)) :=
      ((Isotopy.isBandSystem F.isBand_dual F.dual_disjoint).isOpen_image i _
        (isOpen_univ.prod isOpen_Ioo)
        (prod_mono Subset.rfl (Ioo_subset_Ioo (by norm_num) (by norm_num)))).mem_nhds
        ⟨p, ⟨trivial, by linarith [(_root_.abs_lt.1 hp).1],
          by linarith [(_root_.abs_lt.1 hp).2]⟩, he.symm⟩
    refine ⟨hs, ?_⟩
    filter_upwards [((F.isBand_band _).contMDiff.continuous.comp
      (continuous_id.prodMk (hh.contDiff (F.idx i)).continuous)).continuousAt.preimage_mem_nhds hV]
      with r hr
    obtain ⟨q, ⟨-, hq₁, hq₂⟩, hq⟩ := hr
    rw [hev r, show F.band (F.idx i) (r, h (F.idx i) r) = F.dual i q from hq.symm,
      F.twist_dual_middle n i (abs_le.2 ⟨by linarith, by linarith⟩)]
  rw [hev s] at hmem
  by_cases hd : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ F.band (F.idx i) (s, h (F.idx i) s)
  · rw [F.twist_eq_self n i hd] at hmem
    exact Or.inl (hstr hmem)
  push Not at hd
  obtain ⟨q, hq, he⟩ := hd
  have hq' : |q.2| < 39 / 40 := hq.trans (by norm_num)
  rcases le_or_gt |q.2| (13 / 20) with hmid | hmid
  · rw [← he, F.twist_dual_middle n i hmid, he] at hmem
    exact Or.inl (hstr hmem)
  rw [← he, F.twist_dual n i (hq.trans (by norm_num))] at hmem
  set x₀ := q.1 + turnShift n q.2
  obtain ⟨l₀, hl₀⟩ := (hh.dual_mem_family_iff hi (p := (x₀, q.2)) hq').1 ⟨Circle.exp s, by
    rw [hev s, ← he, F.twist_dual n i (hq.trans (by norm_num))]⟩
  obtain ⟨m, hm⟩ := exists_add_mem_Ico x₀
  have hout : ∀ l' : ℤ, F.gap < |x₀ + m * (2 * π) - l' * (2 * π)| := by
    intro l'
    have hx₀ : (∃ b, x₀ ∈ F.nearLevel i b) ∨ ∃ b, x₀ ∈ F.farLevel i b := by
      rcases lt_abs.1 hmid with hf | hf
      · refine Or.inr ⟨a, ((F.isRadial_far i).mem_iff a (x₀, 4 * (q.2 - 3 / 4)) (_root_.abs_lt.2
          ⟨by linarith [(_root_.abs_lt.1 hq).1], by linarith [(_root_.abs_lt.1 hq).2]⟩)).1 ?_⟩
        rw [subBand, show (1 / 4 : ℝ) * (4 * (q.2 - 3 / 4)) + 3 / 4 = q.2 by ring]
        exact hmem
      · refine Or.inl ⟨a, ((F.isRadial_near i).mem_iff a (x₀, 4 * (q.2 + 3 / 4)) (_root_.abs_lt.2
          ⟨by linarith [(_root_.abs_lt.1 hq).1], by linarith [(_root_.abs_lt.1 hq).2]⟩)).1 ?_⟩
        rw [subBand, show (1 / 4 : ℝ) * (4 * (q.2 + 3 / 4)) + -3 / 4 = q.2 by ring]
        exact hmem
    rw [show x₀ + m * (2 * π) - l' * (2 * π) = x₀ - ((l' - m : ℤ) : ℝ) * (2 * π) by
      push_cast; ring]
    rcases hx₀ with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact F.near_gap i b _ hb _
    · exact F.far_gap i b _ hb _
  simp only at hl₀
  have hw : F.windAngle n h i q.2 = x₀ + m * (2 * π) + ((-l₀ - m : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  obtain ⟨P, hP, hlev⟩ := hh.exists_piece i (F.mem_Ioo_of_gap hm hout) hq' hw
  exact Or.inr ⟨P, _, q.2, _, hm,
    (F.add_mem_pieceLevel_iff P i a x₀ m).2 ((F.dual_mem_lower_iff hP).1 hmem), hlev, hP, hw,
    by rw [hev s, ← he, F.twist_dual n i (hq.trans (by norm_num)),
      (F.isBand_dual i).periodic_int]⟩

/-- **The indices of crossings are in bijection with the crossings.** -/
theorem bijOn_crossingPoint [RiemannSurface X] (A : Finset (Fin k)) (j a : Fin d) :
    BijOn (F.crossingPoint A n h j) (F.crossings A n j a)
      (range (F.family A n h j) ∩ range (F.lower a)) := by
  have hsw : ∀ {s : ℝ} {i : Fin k} {P : Piece} {x : ℝ} {l : ℤ},
      Crossing.straight s ∈ F.crossings A n j a → Crossing.wound i P x l ∈ F.crossings A n j a →
      F.crossingPoint A n h j (.straight s) ≠ F.crossingPoint A n h j (.wound i P x l) := by
    rintro s i P x l ⟨-, hs⟩ ⟨hi, rfl, hx, hxP, hl⟩ e
    rw [F.straightLevel_idx_of_mem hi] at hs
    obtain ⟨p, hp, he⟩ := F.level_middle i a s hs _ (hh.abs_lt (F.idx i) s)
    have ht := (hh.crossingHeight_spec hx hxP hl).1
    rw [crossingPoint, crossingPoint,
      F.windBand_eq_band_of_mem_level hi hs (hh.abs_lt _ _), he] at e
    have h2 := ((F.isBand_dual i).injective p (x, F.crossingHeight n h i P x l)
      (hp.trans (by norm_num))
      ((Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht)).trans (by norm_num)) e).1
    have := Piece.lt_abs_of_mem_heights ht
    simp only at h2
    rw [← h2] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro (s | ⟨i, P, x, l⟩) hc
    · exact ⟨⟨Circle.exp s, F.family_exp A n (hh.periodic j) s⟩,
        F.windBand_mem_lower hc.2 (hh.abs_lt j s)⟩
    · obtain ⟨hi, rfl, hx, hxP, hl⟩ := hc
      obtain ⟨ht, hw⟩ := hh.crossingHeight_spec hx hxP hl
      exact ⟨(hh.dual_mem_family_iff hi (p := (x, F.crossingHeight n h i P x l))
        (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht))).2
        ⟨-l, by simp only [hw]; push_cast; ring⟩, (F.dual_mem_lower_iff ht).2 hxP⟩
  · rintro (s | ⟨i, P, x, l⟩) hc (s' | ⟨i', P', x', l'⟩) hc' e
    · obtain ⟨-, m, hm⟩ := (F.isBand_windBand A n j).injective (s, h j s) (s', h j s')
        (hh.abs_lt j s) (hh.abs_lt j s') e
      rw [eq_of_mem_Ico hc.1 hc'.1 hm]
    · exact absurd e (hsw hc hc')
    · exact absurd e.symm (hsw hc' hc)
    · obtain ⟨hi, rfl, hx, hxP, hl⟩ := hc
      obtain ⟨-, hii, hx', hxP', hl'⟩ := hc'
      obtain rfl := F.idx.injective hii
      obtain ⟨ht, hw⟩ := hh.crossingHeight_spec hx hxP hl
      obtain ⟨ht', hw'⟩ := hh.crossingHeight_spec hx' hxP' hl'
      rw [crossingPoint, crossingPoint] at e
      obtain ⟨h2, m, hm⟩ := (F.isBand_dual i').injective (x, F.crossingHeight n h i' P x l)
        (x', F.crossingHeight n h i' P' x' l')
        ((Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht)).trans (by norm_num))
        ((Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht')).trans (by norm_num)) e
      simp only at h2 hm
      obtain rfl := eq_of_mem_Ico hx hx' hm
      obtain rfl := Piece.eq_of_mem_heights (h2 ▸ ht) ht'
      rw [h2, hw'] at hw
      have : ((l' : ℤ) : ℝ) = l := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
      obtain rfl : l' = l := by exact_mod_cast this
      rfl
  · rintro _ ⟨⟨u, rfl⟩, hlow⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    suffices key : s ∈ F.straightLevel A j a ∨ ∃ (i : Fin k) (P : Piece) (x : ℝ) (l : ℤ),
        Crossing.wound i P x l ∈ F.crossings A n j a ∧
          F.crossingPoint A n h j (.wound i P x l) = F.family A n h j (Circle.exp s) by
      rcases key with hs | ⟨i, P, x, l, hc, e⟩
      · obtain ⟨m, hm⟩ := exists_add_mem_Ico s
        refine ⟨.straight (s + m * (2 * π)),
          ⟨hm, (F.add_mem_straightLevel_iff A j a s m).2 hs⟩, ?_⟩
        rw [crossingPoint, F.family_exp A n (hh.periodic j), (hh.periodic j).int_mul m s,
          (F.isBand_windBand A n j).periodic_int]
      · exact ⟨_, hc, e⟩
    by_cases hj : ∀ i ∈ A, F.idx i ≠ j
    · rw [F.family_exp A n (hh.periodic j)] at hlow
      exact Or.inl
        (((F.isRadialFamily_windBand n hj).mem_iff a (s, h j s) (hh.abs_lt j s)).1 hlow)
    push Not at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rcases hh.eq_straight_or_wound hi hlow with
      ⟨hs, -⟩ | ⟨P, x, t, l, hx, hxP, hl, ht, hw, e⟩
    · exact Or.inl (by rwa [F.straightLevel_idx_of_mem hi])
    · refine Or.inr ⟨i, P, x, l, ⟨hi, rfl, hx, hxP, hl⟩, ?_⟩
      obtain ⟨hct, hcw⟩ := hh.crossingHeight_spec hx hxP hl
      rw [crossingPoint, e, (hh.existsUnique_height i P
        (F.mem_Ioo_of_gap hx (F.gap_lt_of_mem_pieceLevel hxP)) hl).unique ⟨hct, hcw⟩ ⟨ht, hw⟩]

/-- A velocity of a wound circle at a crossing on a piece is not vertical. -/
theorem fst_velocity_ne_zero [RiemannSurface X] {i : Fin k} (hi : i ∈ A) {e : ℝ}
    (he : |e| + 1 / 4 ≤ 1) {P : Piece} {s t : ℝ} {p : ℝ × ℝ} (hp : |p.2| < 1)
    (hpt : 1 / 4 * p.2 + e = t) (ht : t ∈ P.heights)
    (hgap : ∀ l : ℤ, F.gap ≤ |F.windAngle n h i t - l * (2 * π)|)
    (hs : F.family A n h (F.idx i) (Circle.exp s) = subBand (F.dual i) e (1 / 4) p) :
    ∃ v : ℝ × ℝ, v.1 ≠ 0 ∧ velocity (F.family A n h (F.idx i)) (Circle.exp s) =
      bandDeriv (subBand (F.dual i) e (1 / 4)) p v := by
  have hB : IsBand (subBand (F.dual i) e (1 / 4)) :=
    isBand_subBand (F.isBand_dual i) (by norm_num) he
  have hloc := hB.isLocalDiffeomorphAt p hp
  set r : ℝ → ℝ × ℝ :=
    fun φ => hloc.localInverse (F.family A n h (F.idx i) (Circle.exp φ)) with hr
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      fun φ : ℝ => F.family A n h (F.idx i) (Circle.exp φ) :=
    (F.isSmoothEmbedding_family A n (hh.contDiff _) (hh.periodic _) (hh.abs_lt _)).contMDiff.comp
      contMDiff_circleExp
  have hsrc := hs ▸ hloc.localInverse_mem_source
  have hrd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ r s :=
    (hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp s (hsm s)
  have hrv : HasDerivAt r (deriv r s) s :=
    ((contMDiffAt_iff_contDiffAt.1 hrd).differentiableAt (by simp)).hasDerivAt
  have hr0 : r s = p := by
    simp only [hr, hs]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hnear : ∀ᶠ φ in 𝓝 s,
      F.family A n h (F.idx i) (Circle.exp φ) = subBand (F.dual i) e (1 / 4) (r φ) := by
    filter_upwards [hsm.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with φ hφ
    exact (hloc.localInverse_right_inv hφ).symm
  have hvel : velocity (F.family A n h (F.idx i)) (Circle.exp s) =
      bandDeriv (subBand (F.dual i) e (1 / 4)) p (deriv r s) := by
    rw [← hr0]
    exact hB.velocity_eq (hsm.of_le (by simp)) hrv hnear
  refine ⟨_, ?_, hvel⟩
  -- the first coordinate is the wound angle of the second up to constant periods
  set g : ℝ → ℝ := fun φ => (r φ).1 - F.windAngle n h i (1 / 4 * (r φ).2 + e) with hg
  have hw := hh.differentiableAt_windAngle (i := i) (t := t)
    (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht))
  have hh2 : HasDerivAt (fun φ => 1 / 4 * (r φ).2 + e) (1 / 4 * (deriv r s).2) s :=
    (((hasFDerivAt_snd (p := r s)).comp_hasDerivAt s hrv).const_mul _).add_const e
  have hts : 1 / 4 * (r s).2 + e = t := by rw [hr0, hpt]
  have hgd : HasDerivAt g ((deriv r s).1 -
      deriv (F.windAngle n h i) t * (1 / 4 * (deriv r s).2)) s :=
    ((hasFDerivAt_fst (p := r s)).comp_hasDerivAt s hrv).sub
      (hw.hasDerivAt.comp_of_eq s hh2 hts.symm)
  have hint : ∀ᶠ φ in 𝓝 s, ∃ m : ℤ, g φ = m * (2 * π) := by
    have hV : Ioo (-39 / 40 : ℝ) (39 / 40) ∈ 𝓝 (1 / 4 * (r s).2 + e) := by
      have hlt := _root_.abs_lt.1 (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht))
      rw [hts]
      exact isOpen_Ioo.mem_nhds ⟨by linarith [hlt.1], hlt.2⟩
    filter_upwards [hnear, hh2.continuousAt.preimage_mem_nhds hV] with φ hφ hφ''
    have hφ' : |1 / 4 * (r φ).2 + e| < 39 / 40 :=
      _root_.abs_lt.2 ⟨by linarith [hφ''.1], hφ''.2⟩
    obtain ⟨m, hm⟩ := (hh.dual_mem_family_iff hi (p := ((r φ).1, 1 / 4 * (r φ).2 + e)) hφ').1
      ⟨_, hφ⟩
    exact ⟨m, by simp only [hg]; linarith [show (r φ).1 =
      F.windAngle n h i (1 / 4 * (r φ).2 + e) + m * (2 * π) from hm]⟩
  have hconst : g =ᶠ[𝓝 s] fun _ => g s := by
    filter_upwards [hint, hgd.continuousAt.eventually
      (Metric.ball_mem_nhds (g s) Real.two_pi_pos)] with φ hφ hball
    obtain ⟨m, hm⟩ := hφ
    obtain ⟨m₀, hm₀⟩ := hint.self_of_nhds
    rw [Real.dist_eq, hm, hm₀, ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos,
      mul_lt_iff_lt_one_left Real.two_pi_pos, ← Int.cast_sub] at hball
    have : m - m₀ = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hball)
    rw [hm, hm₀, sub_eq_zero.1 this]
  have h0 := hgd.unique ((hasDerivAt_const s (g s)).congr_of_eventuallyEq hconst)
  have hd0 : deriv (F.windAngle n h i) t ≠ 0 := fun hd0 => by
    have := hh.deriv_pos i P t ht hgap
    rw [hd0, mul_zero] at this
    exact lt_irrefl _ this
  intro h1
  rw [h1, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_right hd0, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 4 : ℝ) ≠ 0)] at h0
  exact (hh.isCurveFamily A).velocity_ne_zero (F.idx i) (Circle.exp s)
    (by rw [hvel, show deriv r s = 0 from Prod.ext h1 h0, map_zero])

/-- **The circles of a winding are transverse to the lower circles.** -/
theorem crosses_lower_family [RiemannSurface X] (A : Finset (Fin k)) :
    CurveFamily.Crosses F.lower (F.family A n h) := by
  intro a j u v he
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  have hv := (F.isCurveFamily_lower).velocity_ne_zero
  have hgraph : ∀ {G : ℝ × ℝ → X}, IsBand G → IsRadialFamily G F.lower
        (fun b => {r | G (r, 0) ∈ range (F.lower b)}) →
      (∀ᶠ r in 𝓝 s, F.family A n h j (Circle.exp r) = G (r, h j r)) →
      ((starRingEnd ℂ) (velocity (F.lower a) u) *
        velocity (F.family A n h j) (Circle.exp s)).im ≠ 0 := by
    intro G hG hrad hev
    obtain ⟨c, hc0, hc⟩ := hrad.exists_velocity_eq hG hv (p := (s, h j s)) (hh.abs_lt j s)
      (he.trans hev.self_of_nhds)
    rw [hc, hG.velocity_eq (((F.isSmoothEmbedding_family A n (hh.contDiff j) (hh.periodic j)
      (hh.abs_lt j)).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      ((hasDerivAt_id s).prodMk ((hh.contDiff j).differentiable (by simp) s).hasDerivAt) hev]
    exact hG.im_conj_mul_ne_zero (hh.abs_lt j s) (by simpa using hc0)
  have hset : ∀ {G : ℝ × ℝ → X} {L : Fin d → Set ℝ}, IsRadialFamily G F.lower L →
      (fun b => {r | G (r, 0) ∈ range (F.lower b)}) = L := fun hrad =>
    funext fun b => ext fun r => hrad.mem_iff b (r, 0) (by simp)
  by_cases hj : ∀ i ∈ A, F.idx i ≠ j
  · have hrad := F.isRadialFamily_windBand n hj
    exact hgraph (F.isBand_windBand A n j) ((hset hrad).symm ▸ hrad)
      (Eventually.of_forall fun r => F.family_exp A n (hh.periodic j) r)
  push Not at hj
  obtain ⟨i, hi, rfl⟩ := hj
  rcases hh.eq_straight_or_wound (a := a) hi ⟨u, he⟩ with
    ⟨-, hev⟩ | ⟨P, x, t, l, hx, hxP, -, ht, hw, e⟩
  · exact hgraph (F.isBand_band _) ((hset (F.isRadial_band _)).symm ▸ F.isRadial_band _) hev
  obtain ⟨e₀, he₀, hu, hrad⟩ := F.exists_pieceBand P i
  have hp := hu t (Ioo_subset_Icc_self ht)
  have hB : IsBand (subBand (F.dual i) e₀ (1 / 4)) :=
    isBand_subBand (F.isBand_dual i) (by norm_num) he₀
  have hpt : (1 / 4 : ℝ) * (4 * (t - e₀)) + e₀ = t := by ring
  have e' : F.family A n h (F.idx i) (Circle.exp s) =
      subBand (F.dual i) e₀ (1 / 4) (x, 4 * (t - e₀)) := by rw [subBand, hpt, e]
  obtain ⟨c, hc0, hc⟩ := hrad.exists_velocity_eq hB hv (p := (x, 4 * (t - e₀))) hp (he.trans e')
  obtain ⟨w, hw0, hwv⟩ := hh.fst_velocity_ne_zero hi he₀ (p := (x, 4 * (t - e₀))) hp hpt ht
    (fun m => hw ▸ F.gap_le_abs_sub (F.mem_Ioo_of_gap hx (F.gap_lt_of_mem_pieceLevel hxP)) l m) e'
  rw [hc, hwv]
  exact hB.im_conj_mul_ne_zero hp (by simpa using mul_ne_zero hc0 hw0)

end IsSmallTranslate

end WindFrame

end FloerTheory.TorsionNonvanishing
