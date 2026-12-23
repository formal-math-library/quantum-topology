/-
The strands of the standard crossing and of its smoothing, and skein triples.
-/
import Canon.Lemmas.Homfly.Writhe.CrossingPictures
import Canon.Published2.SkeinPicture

/-!
# The strands of the pictures of a skein triple

The proofs name the two strands of the standard positive crossing and the two strands of its
oriented smoothing, as curves in three-space.  These are the strings of the official pictures of a
crossing and of its smoothing, and the strands of the pictures in the official notion of a skein
triple.

## Main results

* `Published2.Links.SkeinTriple.crossing_string`: the strings of the picture of a crossing.
* `Published2.Links.SkeinTriple.smoothing_string`: the strings of the picture of a smoothing.
* `Published2.Links.SkeinTriple.iUnion_range_crossArcs`: the standard crossing.
* `Published2.Links.SkeinTriple.iUnion_range_smoothArcs`: the standard smoothing.
* `Published2.Links.SkeinTriple.isSkeinTriple_iff`: skein triples in terms of the strands.
-/

open Homfly.Writhe Set
open scoped Manifold ContDiff

namespace Published2.Links.SkeinTriple

/-- **The two strings of the official picture of a positive crossing** are the two strands of the
standard crossing in the proofs, in the same order and direction; the time from `-3` to `3`, in
which they run through the cube, is rescaled to the unit interval. -/
theorem crossing_string (i : Fin 2) (t : ℝ) :
    (SkeinPicture.crossing 1).string i t = crossArcs i (6 * t - 3) := by
  fin_cases i
  · change !₂[6 * t - 3, 0, (((1 : ℤˣ) : ℤ) : ℝ) * Skein.hill (6 * t - 3)] = _
    rw [Units.val_one, Int.cast_one, one_mul]
    rfl
  · change !₂[0, 6 * t - 3, -(((1 : ℤˣ) : ℤ) : ℝ) * Skein.hill (6 * t - 3)] = _
    rw [Units.val_one, Int.cast_one, neg_one_mul]
    rfl

/-- **The two strings of the official picture of a smoothing** are the two strands of the oriented
smoothing in the proofs, in the same order and direction, with the same rescaled time. -/
theorem smoothing_string (i : Fin 2) (t : ℝ) :
    SkeinPicture.smoothing.string i t = smoothArcs i (6 * t - 3) := by
  fin_cases i <;> rfl

/-- **The two strands of the standard crossing** make up the official standard crossing. -/
theorem iUnion_range_crossArcs : ⋃ r, range (crossArcs r) = Knot.crossingArcs := by
  have h : ∀ p : EuclideanSpace ℝ (Fin 3), !₂[p 0, p 1, p 2] = p := fun p => by
    ext i
    fin_cases i <;> rfl
  ext p
  simp only [mem_iUnion, Fin.exists_fin_two, mem_range]
  refine or_congr ⟨?_, fun hp => ⟨p 0, ?_⟩⟩ ⟨?_, fun hp => ⟨p 1, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · exact (congrArg₂ (fun y z => !₂[p 0, y, z]) hp.1.symm hp.2.symm).trans (h p)
  · rintro ⟨t, rfl⟩
    exact ⟨rfl, rfl⟩
  · exact (congrArg₂ (fun x z => !₂[x, p 1, z]) hp.1.symm hp.2.symm).trans (h p)

/-- **The two strands of the oriented smoothing** make up the official standard smoothing. -/
theorem iUnion_range_smoothArcs : ⋃ r, range (smoothArcs r) = Knot.smoothingArcs := by
  ext p
  simp only [mem_iUnion, Fin.exists_fin_two, mem_range]
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · rw [(smoothArcs_apply t).1]
      refine ⟨by simp, ?_⟩
      simp only [Knot.BallCurve.vec_apply_zero, Knot.BallCurve.vec_apply_one]
      ring_nf
      exact abs_of_pos (Skein.smoothAbs_pos t)
    · rw [(smoothArcs_apply t).2]
      refine ⟨by simp, ?_⟩
      simp only [Knot.BallCurve.vec_apply_zero, Knot.BallCurve.vec_apply_one]
      ring_nf
      rw [abs_neg, abs_of_pos (Skein.smoothAbs_pos t)]
  · rintro ⟨h2, h⟩
    rcases abs_eq (Skein.smoothAbs_pos _).le |>.1 h with h | h
    · refine Or.inl ⟨p 0 + p 1, ?_⟩
      rw [(smoothArcs_apply _).1, ← h]
      ext i
      fin_cases i <;> simp [h2] <;> ring
    · refine Or.inr ⟨p 0 + p 1, ?_⟩
      rw [(smoothArcs_apply _).2, ← neg_eq_iff_eq_neg.2 h]
      ext i
      fin_cases i <;> simp [h2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Skein triples in terms of the strands.** Three oriented links form a skein triple exactly when
there is an oriented coordinate ball in which the first one runs through the two strands of the
standard crossing, each in its own direction, the second one in the same way through their mirror
images, and the third one consists of the two strands of the smoothing, while outside the ball the
links are the same, with the same directions. -/
theorem isSkeinTriple_iff (o : Manifold.Orientation I M) {n m : ℕ} (Lp Lm : Knot.Link I M n)
    (L0 : Knot.Link I M m) :
    Knot.IsSkeinTriple o Lp Lm L0 ↔
      ∃ φ : EuclideanSpace ℝ (Fin 3) → M, Skein.IsOrientedBall o φ ∧
        (∃ (i : Fin 2 → Fin n) (a c : Fin 2 → ℝ), ∀ r, 0 < c r ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
          Lp (i r) (a r + c r * t) = φ (crossArcs r t) ∧
            Lm (i r) (a r + c r * t) = φ (Knot.mirrorMap (crossArcs r t))) ∧
        Lp.carrier ∩ φ '' Skein.standardBall =
          φ '' ((⋃ r, range (crossArcs r)) ∩ Skein.standardBall) ∧
        (∀ k s, Lp k s ∉ φ '' Skein.standardBall → Lm k s = Lp k s) ∧
        L0.carrier ∩ φ '' Skein.standardBall =
          φ '' ((⋃ r, range (smoothArcs r)) ∩ Skein.standardBall) ∧
        L0.carrier \ φ '' Skein.standardBall = Lp.carrier \ φ '' Skein.standardBall ∧
        ∀ k u i s, L0 k u = Lp i s → Lp i s ∉ φ '' Skein.standardBall →
          ∃ r : ℝ, 0 < r ∧
            mfderiv 𝓘(ℝ, ℝ) I (L0 k) u (1 : ℝ) = r • mfderiv 𝓘(ℝ, ℝ) I (Lp i) s (1 : ℝ) := by
  rw [iUnion_range_crossArcs, iUnion_range_smoothArcs, Knot.IsSkeinTriple]
  refine exists_congr fun φ => and_congr_right fun _ => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨i, j, a, b, c, d, hc, hd, h, h'⟩
    refine ⟨![i, j], ![a, b], ![c, d], fun r => ?_⟩
    fin_cases r
    exacts [⟨hc, h⟩, ⟨hd, h'⟩]
  · rintro ⟨i, a, c, h⟩
    exact ⟨i 0, i 1, a 0, a 1, c 0, c 1, (h 0).1, (h 1).1, (h 0).2, (h 1).2⟩

end Published2.Links.SkeinTriple
