/-
Diagrams with bands about circles dual to a basis of the periodic domains, and their windings.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Profile

/-!
# Frames for winding all periodic domains

A pointed diagram of a closed 3-manifold with first Betti number `k` has, after slides, periodic
domains one for each of `k` upper circles, with boundary coefficient one there and none on the
other `k - 1`.  A frame holds bands about all upper circles in which the lower circles are radii,
and for each of the `k` a band about a dual circle which that circle alone crosses, in one radius:
all its crossings with the lower circles are in the middle of the band, and in the two outer parts
the lower circles are radii.

For a set `A` of the `k` indices the family `windBand` has the circles of `A` wound in their dual
bands and the cores of the near parts in place of the others.  The circles of a diagram are small
graphs in these bands.  For no index these present a manifold with no periodic domain, for all of
them the manifold itself (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Section 10).

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame`: the frame.
* `FloerTheory.TorsionNonvanishing.WindFrame.windBand`, `family`: the bands and circles of a set.
* `FloerTheory.TorsionNonvanishing.WindFrame.turnLeft`, `turnRight`: the two points whose difference
  of multiplicities is the exponent of a class in one direction.
* `FloerTheory.TorsionNonvanishing.WindFrame.tipPoint`: the points on the rising piece at a level.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.isBand_windBand`: these are bands.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

/-- A *frame for winding all periodic domains* on the surface `X` with `d` circles in each family
and `k` dual bands. -/
structure WindFrame (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] (d k : ℕ) where
  /-- The lower circles. -/
  lower : Fin d → Circle → X
  /-- The bands about the upper circles. -/
  band : Fin d → ℝ × ℝ → X
  /-- The bands about the dual circles. -/
  dual : Fin k → ℝ × ℝ → X
  /-- The upper circles to be wound. -/
  idx : Fin k ↪ Fin d
  /-- The angles of the lower circles in the bands of the upper circles. -/
  level : Fin d → Fin d → Set ℝ
  /-- Their angles in the near parts of the dual bands. -/
  nearLevel : Fin k → Fin d → Set ℝ
  /-- Their angles in the far parts of the dual bands. -/
  farLevel : Fin k → Fin d → Set ℝ
  /-- The basepoint. -/
  z : X
  /-- The angle of a radius of the near part which starts in the region of the basepoint. -/
  tip : Fin k → ℝ
  /-- An angle about the wound radius free of the lower circles in the outer parts. -/
  gap : ℝ
  /-- The periodic domains. -/
  periodic : Fin k → X → ℤ
  /-- The surface is closed of genus `d`. -/
  isOfType : _root_.Surface.IsOfType X d 0 0
  /-- The lower circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ a, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lower a)
  /-- The lower circles are disjoint. -/
  lower_disjoint : Pairwise (Disjoint on (range ∘ lower))
  /-- The lower circles do not disconnect the surface. -/
  lower_isPreconnected : IsPreconnected (circleSet lower)ᶜ
  /-- The upper circles do not disconnect the surface. -/
  core_isPreconnected : IsPreconnected (circleSet fun j => graphCircle (band j) 0)ᶜ
  /-- The bands are bands. -/
  isBand_band : ∀ j, IsBand (band j)
  /-- The bands are positive. -/
  band_pos : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (bandDeriv (band j) p ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (band j) p ((0 : ℝ), (1 : ℝ)))
  /-- The bands about the upper circles are disjoint. -/
  band_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → band i p = band j q → i = j
  /-- In them the lower circles are radii. -/
  isRadial_band : ∀ j, IsRadialFamily (band j) lower (level j)
  /-- The dual bands are bands. -/
  isBand_dual : ∀ i, IsBand (dual i)
  /-- The dual bands are positive. -/
  dual_pos : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (bandDeriv (dual i) p ((1 : ℝ), (0 : ℝ)))
      (bandDeriv (dual i) p ((0 : ℝ), (1 : ℝ)))
  /-- The dual bands are disjoint. -/
  dual_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → dual i p = dual j q → i = j
  /-- In their near parts the lower circles are radii. -/
  isRadial_near : ∀ i, IsRadialFamily (subBand (dual i) (-3 / 4) (1 / 4)) lower (nearLevel i)
  /-- So they are in their far parts. -/
  isRadial_far : ∀ i, IsRadialFamily (subBand (dual i) (3 / 4) (1 / 4)) lower (farLevel i)
  /-- The wound circle crosses its dual band in the radius at the angle zero. -/
  isRadius : ∀ i, IsBandRadius (dual i) (graphCircle (band (idx i)) 0) 0
  /-- Of the bands about upper circles, that of the wound one alone meets a dual band, near this
  radius. -/
  band_dual : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → band j p = dual i q →
    j = idx i ∧ ∃ l : ℤ, |q.1 - l * (2 * π)| < gap
  /-- All crossings of the wound circle with lower circles are in the middle of its dual band. -/
  level_middle : ∀ i a, ∀ x ∈ level (idx i) a, ∀ y : ℝ, |y| < 1 →
    ∃ p : ℝ × ℝ, |p.2| < 1 / 2 ∧ band (idx i) (x, y) = dual i p
  /-- The free angle is positive. -/
  gap_pos : 0 < gap
  /-- The free angles about the radius are less than half a turn. -/
  gap_lt : gap < π
  /-- About the radius no lower circle meets the near part. -/
  near_gap : ∀ i a, ∀ x ∈ nearLevel i a, ∀ l : ℤ, gap < |x - l * (2 * π)|
  /-- About the radius no lower circle meets the far part. -/
  far_gap : ∀ i a, ∀ x ∈ farLevel i a, ∀ l : ℤ, gap < |x - l * (2 * π)|
  /-- The tip lies off the free angles. -/
  tip_gap : ∀ i (l : ℤ), gap < |tip i - l * (2 * π)|
  /-- No lower circle meets the tip. -/
  tip_notMem : ∀ i a, tip i ∉ nearLevel i a
  /-- The basepoint is off the lower circles. -/
  z_notMem_lower : z ∉ circleSet lower
  /-- The basepoint is off the bands of the upper circles. -/
  z_notMem_band : ∀ j (p : ℝ × ℝ), |p.2| < 1 → band j p ≠ z
  /-- The basepoint is off the dual bands. -/
  z_notMem_dual : ∀ i (p : ℝ × ℝ), |p.2| < 1 → dual i p ≠ z
  /-- Each tip radius starts in the region of the basepoint, outside all bands and windings. -/
  tip_joined : ∀ i, ∃ C : Set X, IsPreconnected C ∧ z ∈ C ∧ dual i (tip i, -39 / 40) ∈ C ∧
    Disjoint C (circleSet lower) ∧ (∀ j (p : ℝ × ℝ), |p.2| < 1 → band j p ∉ C) ∧
    ∀ j (p : ℝ × ℝ), |p.2| < 39 / 40 → dual j p ∉ C
  /-- The periodic domains are periodic domains of the diagram at the basepoint. -/
  isPeriodicDomain : ∀ b, IsPeriodicDomain univ (circleSet lower)
    (circleSet fun j => graphCircle (band j) 0) {z} (periodic b)
  /-- Along the wound circles each jumps on its own alone, and by one. -/
  periodic_jump : ∀ a b, periodic b (dual a (gap, -17 / 20)) -
    periodic b (dual a (-gap, -17 / 20)) = if a = b then 1 else 0
  /-- They span the periodic domains. -/
  periodic_span : ∀ f : X → ℤ, IsPeriodicDomain univ (circleSet lower)
    (circleSet fun j => graphCircle (band j) 0) {z} f →
    ∃ c : Fin k → ℤ, ∀ x ∉ circleSet lower ∪ circleSet (fun j => graphCircle (band j) 0),
      f x = ∑ b, c b * periodic b x

namespace WindFrame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The upper circles. -/
def core (j : Fin d) : Circle → X :=
  graphCircle (F.band j) 0

/-- The near part of a dual band, about the dual circle that stands in for a wound circle. -/
def nearBand (i : Fin k) : ℝ × ℝ → X :=
  subBand (F.dual i) (-3 / 4) (1 / 4)

/-- The twist of a dual band by `n` turns there and back. -/
def twist (n : ℤ) (i : Fin k) : X → X :=
  bandShift (F.dual i) (turnShift n)

open scoped Classical in
/-- The bands of the diagram with the circles of `A` wound `n` turns, and the dual circles in
place of the others. -/
def windBand (A : Finset (Fin k)) (n : ℤ) : Fin d → ℝ × ℝ → X :=
  extend F.idx (fun i => if i ∈ A then F.twist n i ∘ F.band (F.idx i) else F.nearBand i) F.band

/-- The upper circles of the diagram of `A`: the graphs of `h` in its bands. -/
def family (A : Finset (Fin k)) (n : ℤ) (h : Fin d → ℝ → ℝ) (j : Fin d) : Circle → X :=
  graphCircle (F.windBand A n j) (h j)

/-- The point of the turning height on one side of the wound circle. -/
def turnLeft (i : Fin k) : X :=
  F.dual i (F.gap, -17 / 20)

/-- The point of the turning height on the other side of the wound circle. -/
def turnRight (i : Fin k) : X :=
  F.dual i (-F.gap, -17 / 20)

/-- The height on the rising piece at which there are `l` turns. -/
def riseHeight (n l : ℤ) : ℝ :=
  invFunOn (turns n) (Icc (-17 / 20) (-13 / 20)) l

/-- The point of the tip radius on the rising piece at `l` turns. -/
def tipPoint (n l : ℤ) (i : Fin k) : X :=
  F.dual i (F.tip i, riseHeight n l)

open scoped Classical in
/-- The band of a circle to be wound. -/
theorem windBand_idx (A : Finset (Fin k)) (n : ℤ) (i : Fin k) :
    F.windBand A n (F.idx i) =
      if i ∈ A then F.twist n i ∘ F.band (F.idx i) else F.nearBand i :=
  F.idx.injective.extend_apply _ _ i

/-- The band of a wound circle. -/
theorem windBand_of_mem {A : Finset (Fin k)} (n : ℤ) {i : Fin k} (hi : i ∈ A) :
    F.windBand A n (F.idx i) = F.twist n i ∘ F.band (F.idx i) := by
  rw [windBand_idx, if_pos hi]

/-- The band of a circle replaced by its dual. -/
theorem windBand_of_notMem {A : Finset (Fin k)} (n : ℤ) {i : Fin k} (hi : i ∉ A) :
    F.windBand A n (F.idx i) = F.nearBand i := by
  rw [windBand_idx, if_neg hi]

/-- The bands of the other circles stay. -/
theorem windBand_of_notMem_range (A : Finset (Fin k)) (n : ℤ) {j : Fin d}
    (hj : j ∉ range F.idx) : F.windBand A n j = F.band j :=
  extend_apply' _ _ _ hj

/-- The near parts are bands. -/
theorem isBand_nearBand (i : Fin k) : IsBand (F.nearBand i) :=
  isBand_subBand (F.isBand_dual i) (by norm_num) (by norm_num)

/-- **The bands of a winding are bands.** -/
theorem isBand_windBand [RiemannSurface X] (A : Finset (Fin k)) (n : ℤ) (j : Fin d) :
    IsBand (F.windBand A n j) := by
  by_cases hj : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hj
    by_cases hi : i ∈ A
    · rw [F.windBand_of_mem n hi]
      have hb := F.isBand_band (F.idx i)
      let φ := (F.isBand_dual i).shiftDiffeomorph (isShift_turnShift n)
      exact ⟨φ.contMDiff.comp hb.contMDiff, fun s t => congrArg φ (hb.periodic s t),
        fun p hp => (hb.isLocalDiffeomorphAt p hp).comp _ _ (φ.isLocalDiffeomorph _),
        fun p q hp hq h => hb.injective p q hp hq (φ.injective h)⟩
    · rw [F.windBand_of_notMem n hi]
      exact F.isBand_nearBand i
  · rw [F.windBand_of_notMem_range A n hj]
    exact F.isBand_band j

/-- On the rising piece the turns take each level up to `|n|`. -/
theorem turns_riseHeight {n l : ℤ} (hl : |l| ≤ |n|) :
    riseHeight n l ∈ Icc (-17 / 20 : ℝ) (-13 / 20) ∧ turns n (riseHeight n l) = l := by
  have h : (l : ℝ) ∈ uIcc (turns n (-17 / 20)) (turns n (-13 / 20)) := by
    rw [turns_turn, turns_middle le_rfl (by norm_num)]
    rcases le_total 0 n with hn | hn
    · rw [abs_of_nonneg hn, abs_le] at hl
      exact mem_uIcc.2 (Or.inl ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩)
    · rw [abs_of_nonpos hn, abs_le, neg_neg] at hl
      exact mem_uIcc.2 (Or.inr ⟨by exact_mod_cast (by omega : n ≤ l),
        by exact_mod_cast (by omega : l ≤ -n)⟩)
  obtain ⟨t, ht, htl⟩ := intermediate_value_uIcc (contDiff_turns n).continuous.continuousOn h
  rw [uIcc_of_le (by norm_num)] at ht
  exact ⟨invFunOn_mem ⟨t, ht, htl⟩, invFunOn_eq ⟨t, ht, htl⟩⟩

end WindFrame

end FloerTheory.TorsionNonvanishing
