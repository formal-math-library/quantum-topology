/-
Coned surfaces of two points parted by the plane `x₀ = 0`.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Surface
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Agree

/-!
# Coned surfaces parted by a plane

A coned surface of two points that misses the plane `x₀ = 0`, the points on its two sides, is made
of two coned surfaces of one point, one on each side; its families are unions of theirs.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.IsParted X`: the hypothesis;
* `FurtherProofs.LasagnaAlgebra.IsParted.side`: the parts;
* `IsParted.isUnion_family`, `IsParted.agreeOn_sect`: their families.
-/

open Set Filter Metric
open scoped ContDiff
open Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The coordinate across the plane `x₀ = 0`, positive on the side `b`: left is `false`. -/
def sideCoord (b : Bool) (x : R3) : ℝ := if b then x 0 else -x 0

theorem sideCoord_not (b : Bool) (x : R3) : sideCoord (!b) x = -sideCoord b x := by
  cases b <;> simp [sideCoord]

theorem continuous_sideCoord (b : Bool) : Continuous (sideCoord b) := by
  unfold sideCoord
  split_ifs
  all_goals fun_prop

theorem sideCoord_add_smul_sub (b : Bool) (c z : R3) (s : ℝ) :
    sideCoord b (c + s • (z - c)) = sideCoord b c + s * (sideCoord b z - sideCoord b c) := by
  cases b <;> simp [sideCoord]
  ring

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The surface misses the plane `x₀ = 0` and its points are on the two sides. -/
structure IsParted (X : ConedSurface P Bool) : Prop where
  /-- The point `b` is on the side `b`. -/
  centre : ∀ p b, 0 < sideCoord b (X.centre b p).1
  /-- The surface misses the plane. -/
  ne_zero : ∀ q ∈ X.carrier, q.2 0 ≠ 0

variable {X : ConedSurface P Bool} (hX : IsParted X)

/-- The part of the side `b` has one point. -/
def sideSet (J : Finset Bool) (b : Bool) : Finset Unit := if b ∈ J then Finset.univ else ∅

theorem mem_sideSet {J : Finset Bool} {b : Bool} {u : Unit} : u ∈ sideSet J b ↔ b ∈ J := by
  by_cases h : b ∈ J <;> simp [sideSet, h]

include hX

/-- A point of the surface off the side `b` is on the other. -/
theorem IsParted.side_or {q : (P × ℝ) × R3} (hq : q ∈ X.carrier) (b : Bool) :
    0 < sideCoord b q.2 ∨ 0 < sideCoord (!b) q.2 := by
  have h : sideCoord b q.2 ≠ 0 := by
    cases b <;> simpa [sideCoord] using hX.ne_zero q hq
  rw [sideCoord_not, neg_pos]
  exact h.lt_or_gt.symm

/-- In the ball of a point the surface is on the side of the point. -/
theorem IsParted.side_of_away_lt {q : (P × ℝ) × R3} (hq : q ∈ X.carrier) {b : Bool}
    (h : X.away b q < X.eta q.1.1) : 0 < sideCoord b q.2 := by
  refine (hX.side_or hq b).resolve_right fun hneg => ?_
  rw [sideCoord_not, neg_pos] at hneg
  set c := X.centre b q.1.1
  have hc : 0 < sideCoord b c.1 := hX.centre q.1.1 b
  set u := sideCoord b c.1 - sideCoord b q.2
  have hu : 0 < u := by simp only [u]; linarith
  set s := sideCoord b c.1 / u
  have hs : 0 < s := div_pos hc hu
  have hs1 : s ≤ 1 := (div_le_one hu).2 (by simp only [u]; linarith)
  have hw := X.scale' q.1.1 b (q.2, q.1.2) hq h s hs
    (lt_of_le_of_lt (mul_le_of_le_one_left dist_nonneg hs1) h)
  refine (show sideCoord b (timePoint q.1.1 (c + s • (((q.2, q.1.2) : R3 × ℝ) - c))).2 ≠ 0 by
    have h0 := hX.ne_zero _ hw
    revert h0
    cases b <;> simp [sideCoord, c]) ?_
  show sideCoord b (c.1 + s • (q.2 - c.1)) = 0
  have hsu : s * u = sideCoord b c.1 := div_mul_cancel₀ _ hu.ne'
  rw [sideCoord_add_smul_sub]
  simp only [u] at hsu
  linarith

/-- The part on the side `b`. -/
def IsParted.side (b : Bool) : ConedSurface P Unit where
  centre _ := X.centre b
  centre_contDiff' _ := X.centre_contDiff' b
  eta := X.eta
  eta_continuous' := X.eta_continuous'
  eta_pos' := X.eta_pos'
  separated' _ i j h := absurd (Subsingleton.elim i j) h
  tilt := X.tilt
  tilt_contDiff' := X.tilt_contDiff'
  tilt_pos' := X.tilt_pos'
  carrier := {q ∈ X.carrier | 0 < sideCoord b q.2}
  ne_centre' q hq _ := X.ne_centre' q hq.1 b
  isClosed' := by
    have hcl := X.isClosed'.inter (isClosed_le continuous_const
      ((continuous_sideCoord b).comp continuous_snd) :
        IsClosed {q : (P × ℝ) × R3 | 0 ≤ sideCoord b q.2})
    convert hcl using 1
    ext q
    constructor
    · rintro (⟨hq, hb⟩ | ⟨-, hq⟩)
      · exact ⟨Or.inl hq, hb.le⟩
      · exact ⟨Or.inr ⟨b, hq⟩, show 0 ≤ sideCoord b q.2 by
          rw [show q.2 = (X.centre b q.1.1).1 from congrArg Prod.fst hq]
          exact (hX.centre q.1.1 b).le⟩
    · rintro ⟨hq | ⟨c, hq⟩, hb⟩
      · exact Or.inl ⟨hq, lt_of_le_of_ne hb fun e => hX.ne_zero q hq (by
          have e' := e.symm
          revert e'
          cases b <;> simp [sideCoord])⟩
      · refine Or.inr ⟨(), ?_⟩
        rcases eq_or_ne c b with rfl | hne
        · exact hq
        · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
          have h1 := hX.centre q.1.1 (!b)
          rw [← congrArg Prod.fst hq, sideCoord_not] at h1
          exact absurd hb (not_le.2 (neg_pos.1 h1))
  IsEquation U g := ∃ U', X.IsEquation U' g ∧ U = U' ∩ {q | 0 < sideCoord b q.2}
  isEquation' := by
    rintro _ g ⟨U, hg, rfl⟩
    obtain ⟨hU, hgs, hz, hsur⟩ := X.isEquation' U g hg
    exact ⟨hU.inter (isOpen_lt continuous_const ((continuous_sideCoord b).comp continuous_snd)),
      hgs.mono inter_subset_left, fun q hq => ⟨fun h => (hz q hq.1).1 h.1,
        fun h => ⟨(hz q hq.1).2 h, hq.2⟩⟩, fun q hq => hsur q ⟨hq.1.1, hq.2.1⟩⟩
  exists_equation' q hq := by
    obtain ⟨U, g, hg, hU⟩ := X.exists_equation' q hq.1
    exact ⟨_, g, ⟨U, hg, rfl⟩, hU, hq.2⟩
  compatible' := by
    rintro _ g _ g' ⟨U, hg, rfl⟩ ⟨U', hg', rfl⟩ q hq hU hU'
    exact X.compatible' U g U' g' hg hg' q hq.1 hU.1 hU'.1
  bounded' p₀ := by
    obtain ⟨U, hU, ⟨t₀, ht₀⟩, hR⟩ := X.bounded' p₀
    exact ⟨U, hU, ⟨t₀, fun p hp t ht x hx => ht₀ p hp t ht x hx.1⟩,
      fun T => (hR T).imp fun R h p hp t ht x hx => h p hp t ht x hx.1⟩
  scale' p _ z hz hd s hs hsd := by
    have hw := X.scale' p b z hz.1 hd s hs hsd
    refine ⟨hw, hX.side_of_away_lt hw ?_⟩
    show dist (X.centre b p + s • (z - X.centre b p)) (X.centre b p) < X.eta p
    rwa [dist_self_add_left, norm_smul, Real.norm_of_nonneg hs.le, ← dist_eq_norm]
  above' p _ z hz hd := X.above' p b z hz.1 hd

theorem IsParted.mem_family_side (J : Finset Bool) (b : Bool) (q : (P × ℝ) × R3) :
    q ∈ ((hX.side b).familyOf (sideSet J b)).carrier ↔
      q ∈ (X.familyOf J).carrier ∧ 0 < sideCoord b q.2 := by
  constructor
  · rintro ⟨⟨hq, hb⟩, h⟩
    refine ⟨⟨hq, fun i hi => ?_⟩, hb⟩
    rcases eq_or_ne i b with rfl | hne
    · exact h () (mem_sideSet.2 hi)
    · obtain rfl : i = !b := by cases b <;> cases i <;> simp_all
      refine not_lt.1 fun hlt => ?_
      have h1 := hX.side_of_away_lt hq hlt
      rw [sideCoord_not] at h1
      linarith
  · rintro ⟨⟨hq, h⟩, hb⟩
    exact ⟨⟨hq, hb⟩, fun _ hu => h b (mem_sideSet.1 hu)⟩

theorem IsParted.subset_familyDom_side (J : Finset Bool) (b : Bool) :
    X.familyDom J ⊆ (hX.side b).familyDom (sideSet J b) :=
  fun _ hq => ⟨fun _ hu => hq.1 b (mem_sideSet.1 hu), fun _ hu => hq.2 b fun h => hu (mem_sideSet.2 h)⟩

/-- **The family of `J` is the union of the families of the two sides.** -/
theorem IsParted.isUnion_family [FiniteDimensional ℝ P] (J : Finset Bool) :
    (X.familyOf J).IsUnion ((hX.side false).familyOf (sideSet J false))
      ((hX.side true).familyOf (sideSet J true)) (X.familyDom J) := by
  refine ⟨X.isOpen_familyDom J,
    ⟨subset_rfl, hX.subset_familyDom_side J false, hX.subset_familyDom_side J true⟩,
    fun q _ x => ?_, fun q _ x h h' => ?_, ?_, ?_⟩
  · rw [hX.mem_family_side, hX.mem_family_side, ← and_or_left]
    exact (and_iff_left_of_imp fun h => hX.side_or h.1 false).symm
  · have h1 := ((hX.mem_family_side J false _).1 h).2
    have h2 := ((hX.mem_family_side J true _).1 h').2
    simp [sideCoord] at h1 h2
    linarith
  · rintro _ g _ g' ⟨_, ⟨U, hg, rfl⟩, rfl⟩ ⟨U', hg', rfl⟩ q hq _ hU hU'
    exact X.compatible' U g U' g' hg hg' q hq.1.1 hU.1.1.1 hU'.1.1
  · rintro _ g _ g' ⟨_, ⟨U, hg, rfl⟩, rfl⟩ ⟨U', hg', rfl⟩ q hq _ hU hU'
    exact X.compatible' U g U' g' hg hg' q hq.1.1 hU.1.1.1 hU'.1.1

/-- **A section is that of its side.** -/
theorem IsParted.agreeOn_sect (b : Bool) :
    (X.sectOf b).AgreeOn ((hX.side b).sectOf ()) (X.sectDom b) := by
  refine ⟨X.isOpen_sectDom b, ⟨subset_rfl, subset_rfl⟩,
    fun q _ x => ⟨fun h => ⟨⟨h.1, hX.side_of_away_lt h.1 h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩, ?_⟩
  rintro _ g _ g' ⟨_, ⟨U, hg, rfl⟩, rfl⟩ ⟨U', hg', rfl⟩ q hq _ hU hU'
  exact X.compatible' U g U' g' hg hg' q hq.1.1 hU.1.1.1 hU'.1.1

end FurtherProofs.LasagnaAlgebra

end
