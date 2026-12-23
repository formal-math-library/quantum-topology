import Canon.Lemmas.Links3.Proofs.Braid.GeometricBraid
import Canon.Lemmas.Links3.Proofs.Braid.StrandSystem
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words

/-!
# Tracks and geometric braids

A track is a smooth motion of `n` points of a plane which starts and ends at the standard positions
`1, …, n` of a line and is at rest before and after.  Moved by one along the line, it is an official
geometric braid, its repetition is the official closure of this braid, and the track of a word is a
braid of the class of the word.

## Main results

* `Published3.Links.Tracks.trackEquiv`: the tracks that take one unit of time are the geometric
  braids that are smooth, the strands being at rest beyond their ends.
* `Published3.Links.Tracks.isClosureOf_iff`: the repetition of a track is the closure of its braid.
* `Published3.Links.Tracks.exists_isotopy_track`, `isGeometricBraidOf_track`: the track of a word is
  isotopic to the official geometric braid of the word, and represents its class.
-/

noncomputable section

open Canon.StrandSystem Set Real unitInterval
open scoped ContDiff

namespace Published3.Links.Tracks

variable {n : ℕ}

/-- The geometric braid of a track that has come to rest at the time `L`: the standard positions
are moved from `1, …, n` to `0, …, n - 1`, and the time from `0` to `L` is run through in the unit
interval. -/
def braid (T : Track n) (L : ℝ) (h : T.len ≤ L) : GeometricBraid n where
  perm := T.perm
  strand k :=
    { toFun := fun t => T.point k (t * L) - (1, 0)
      continuous_toFun := ((T.contDiff k).continuous.comp (by fun_prop)).sub continuous_const
      source' := by
        rw [Icc.coe_zero, zero_mul, T.before k 0 le_rfl]
        simp [base, GeometricBraid.basePoint]
      target' := by
        rw [Icc.coe_one, one_mul, T.after k L h]
        simp [base, GeometricBraid.basePoint] }
  injective t p q h := T.injective _ (sub_left_injective h)

/-- The strands of the braid of a track, continued at rest beyond their ends, are those of the
track. -/
theorem extend_braid (T : Track n) (h : T.len ≤ 1) (k : Fin n) (t : ℝ) :
    ((braid T 1 h).strand k).extend t = T.point k t - (1, 0) := by
  rcases le_or_gt t 0 with h0 | h0
  · rw [Path.extend_of_le_zero _ h0, T.before k t h0]
    simp [base, GeometricBraid.basePoint]
  rcases le_or_gt 1 t with h1 | h1
  · rw [Path.extend_of_one_le _ h1, T.after k t (h.trans h1)]
    simp [base, GeometricBraid.basePoint, braid]
  · rw [Path.extend_apply _ ⟨h0.le, h1.le⟩]
    show T.point k (t * 1) - (1, 0) = _
    rw [mul_one]

/-- **Tracks are geometric braids.**  The tracks that take one unit of time are the geometric braids
whose strands are smooth when they are continued, at rest, beyond their ends. -/
def trackEquiv : {T : Track n // T.len = 1} ≃
    {β : GeometricBraid n // ∀ k, ContDiff ℝ ∞ (β.strand k).extend} where
  toFun T := ⟨braid T.1 1 T.2.le, fun k => by
    rw [funext (extend_braid T.1 T.2.le k)]
    exact (T.1.contDiff k).sub contDiff_const⟩
  invFun β :=
    ⟨{ perm := β.1.perm
       len := 1
       point := fun k t => (β.1.strand k).extend t + (1, 0)
       len_nonneg := zero_le_one
       contDiff := fun k => (β.2 k).add contDiff_const
       injective := fun t p q h => β.1.injective _ (add_left_injective _ h)
       before := fun k t ht => by
        rw [Path.extend_of_le_zero _ ht]
        simp [base, GeometricBraid.basePoint]
       after := fun k t ht => by
        rw [Path.extend_of_one_le _ ht]
        simp [base, GeometricBraid.basePoint] }, rfl⟩
  left_inv T := by
    obtain ⟨T, hT⟩ := T
    have : ∀ k t, ((braid T 1 hT.le).strand k).extend t + (1, 0) = T.point k t := fun k t => by
      rw [extend_braid, sub_add_cancel]
    obtain ⟨τ, len, f, h₁, h₂, h₃, h₄, h₅⟩ := T
    obtain rfl : len = 1 := hT
    simp only [this]
    rfl
  right_inv β := by
    obtain ⟨⟨τ, f, h₁⟩, h₂⟩ := β
    refine Subtype.ext ?_
    simp only [braid]
    congr 1
    funext k
    ext t <;> simp

variable (T : Track n) {L : ℝ} (h : T.len ≤ L) (hL : 0 < L)

/-- The closed braid that repeats a track, its points moved by one as for `braid`. -/
def closeUp : ClosedBraid n :=
  let B := StrandSystems.systemEquiv (T.close L h hL)
  { perm := B.perm
    strand := fun k s => B.strand k s - 1
    contDiff_strand := fun k => (B.contDiff_strand k).sub contDiff_const
    injective_strand := fun s => (sub_left_injective (b := (1 : ℂ))).comp (B.injective_strand s)
    strand_add_two_pi := fun k s => by rw [B.strand_add_two_pi] }

/-- During the first turn the repeated track runs through the strands of its braid. -/
theorem strand_closeUp (k : Fin n) (t : I) : (closeUp T h hL).strand k (2 * π * t) =
    Complex.equivRealProd.symm ((braid T L h).strand k t) := by
  have e : (T.close L h hL).point k t = T.point k (t * L) := by
    rcases t.2.2.lt_or_eq with ht | ht
    · simp [Track.close, repeatPoint, Int.floor_eq_zero_iff.2 ⟨t.2.1, ht⟩, Int.fract]
    · simp only [Track.close, repeatPoint, ht, Int.floor_one, zpow_one, Int.fract_one, zero_mul,
        one_mul]
      rw [T.before _ 0 le_rfl, T.after k L h]
  have ht : 2 * π * (t : ℝ) / (2 * π) = t := by field_simp
  have hb : (braid T L h).strand k t = T.point k (t * L) - (1, 0) := rfl
  rw [hb]
  apply Complex.ext <;> simp [closeUp, StrandSystems.systemEquiv, ht, e]

/-- **The closures agree.**  The closures of the braid of a track are the closed braid that repeats
the track, run through at any speed. -/
theorem isClosureOf_iff (B : ClosedBraid n) : B.IsClosureOf (braid T L h) ↔
    ∃ φ : C(I, I), Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ (k : Fin n) (t : I), B.strand k (2 * π * t) = (closeUp T h hL).strand k (2 * π * φ t) := by
  simp only [strand_closeUp]
  rfl

/-- The closed braid that repeats a track is a closure of the braid of the track. -/
theorem isClosureOf_closeUp : (closeUp T h hL).IsClosureOf (braid T L h) :=
  (isClosureOf_iff T h hL _).2 ⟨ContinuousMap.id _, monotone_id, rfl, rfl, fun _ _ => rfl⟩

/-- The closures of the braid of a track run at any speed, during the first turn, through the points
of the repeated track, moved by one. -/
theorem isClosureOf_iff_close (B : ClosedBraid n) : B.IsClosureOf (braid T L h) ↔
    ∃ φ : C(I, I), Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧ ∀ (k : Fin n) (t : I),
      B.strand k (2 * π * t) =
        Complex.equivRealProd.symm ((T.close L h hL).point k (φ t) - (1, 0)) := by
  refine (isClosureOf_iff T h hL B).trans (exists_congr fun φ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun k t => ?_)
  have ht : 2 * π * (φ t : ℝ) / (2 * π) = φ t := by field_simp
  have e : (closeUp T h hL).strand k (2 * π * φ t) =
      Complex.equivRealProd.symm ((T.close L h hL).point k (φ t) - (1, 0)) := by
    apply Complex.ext <;> simp [closeUp, StrandSystems.systemEquiv, ht]
  rw [e]

/-- The points of the track of a word, moved by one and drawn from the top to the bottom of the
standard box of braids, form the braid that the proofs draw for the word. -/
theorem track_eq_image (w : Canon.BraidWord n) :
    {p : EuclideanSpace ℝ (Fin 3) | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(w.track.point k (w.length * s)).1 - 1, -(w.track.point k (w.length * s)).2,
          1 - s]} =
      (fun x => x - !₂[1, 0, 0]) '' Canon.BraidWord.geometricBraid w := by
  have key : ∀ (k : Fin n) (s : ℝ), (!₂[(w.track.point k (w.length * s)).1 - 1,
      -(w.track.point k (w.length * s)).2, 1 - s] : EuclideanSpace ℝ (Fin 3)) =
        Canon.BraidWord.strand w k (1 - s) - !₂[1, 0, 0] := fun k s => by
    ext j
    fin_cases j <;> simp [Canon.BraidWord.track, Canon.BraidWord.strand]
  simp only [key, Canon.BraidWord.geometricBraid]
  ext p
  simp only [mem_ofPred_eq, mem_image, mem_iUnion]
  constructor
  · rintro ⟨k, s, h0, h1, rfl⟩
    exact ⟨_, ⟨k, 1 - s, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, z, hz, rfl⟩, rfl⟩
    exact ⟨k, 1 - z, by linarith [hz.2], by linarith [hz.1], by rw [sub_sub_cancel]⟩

/-- **The track of a word.**  The official geometric braid of a word `w` is isotopic, through braids
with fixed end points, to the points of the track of `w`, moved by one and drawn from the top to the
bottom of the standard box.  At the time `v` the strand from the slot `k` is over the point
`Γ v k s` of the plane at the height `1 - s`. -/
theorem exists_isotopy_track (w : Canon.BraidWord n) :
    ∃ Γ : ℝ → Fin n → ℝ → ℂ,
      (∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 k p.2) ∧
      (∀ v k, Γ v k 0 = (k.val : ℂ) ∧ Γ v k 1 = Γ 0 k 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s, Function.Injective fun k => Γ v k s) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s k,
        -1 / 2 < (Γ v k s).re ∧ (Γ v k s).re < n - 1 / 2 ∧ |(Γ v k s).im| < 1) ∧
      Braid.geometricBraid w = {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(Γ 0 k s).re, (Γ 0 k s).im, 1 - s]} ∧
      {p : EuclideanSpace ℝ (Fin 3) | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(w.track.point k (w.length * s)).1 - 1, -(w.track.point k (w.length * s)).2,
            1 - s]} =
        {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
          p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} := by
  rw [track_eq_image]
  exact exists_isotopy_geometricBraid w

/-- The points of the track of a word `w`, moved by one and drawn from the top to the bottom of the
standard box of braids, form a geometric braid whose class is the braid that `w` represents. -/
theorem isGeometricBraidOf_track (w : Canon.BraidWord n) :
    Braid.IsGeometricBraidOf (Braid.BraidGroup.mk n (FreeGroup.mk w))
      {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        p = !₂[(w.track.point k (w.length * s)).1 - 1, -(w.track.point k (w.length * s)).2,
          1 - s]} :=
  (track_eq_image w).symm ▸ isGeometricBraidOf_image_geometricBraid w

end Published3.Links.Tracks
