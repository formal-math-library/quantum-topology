/-
Names for the chords of a thin knot, when the strands are numbered at its slices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Names

/-!
# Names for the chords of a thin knot

The strands of a thin knot are numbered at each narrow slice and at the wide one after it.  A chord
has the name of its slice and the numbers of its ends.

## Main definitions

* `KnotContact.Thin.SlicedChord.startAt`, `KnotContact.Thin.SlicedChord.finishAt`: the strands and
  the angles of the ends of a chord.
* `KnotContact.Thin.IsNaming`: the chords of a thin knot have these ends.

## Main result

* `KnotContact.Thin.IsSteep.eventually_exists_isNaming`: the chords of thin knots have names.
-/

open Filter Topology

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ}

/-- The angle of a narrow slice. -/
def narrowAngle (s : ZMod (2 * m)) : ℝ :=
  (2 * s.val + 1) * (Real.pi / (2 * m))

/-- The angle of the wide slice after it. -/
def wideAngle (s : ZMod (2 * m)) : ℝ :=
  (2 * s.val + 2) * (Real.pi / (2 * m))

namespace SlicedChord

variable (σ : ZMod (2 * m) → Equiv.Perm (Fin n))

/-- The strand and the angle where the chord begins, if `σ s i` is the strand with the number `i` at
the slices `s`. -/
def startAt : SlicedChord n m → Fin n × ℝ
  | a s p => (σ s p.1.2, narrowAngle s)
  | b s p => (σ s p.1.2, wideAngle s)
  | c s _ j => (σ s j, narrowAngle s)
  | e s _ j => (σ s j, wideAngle s)

/-- The strand and the angle where the chord ends. -/
def finishAt : SlicedChord n m → Fin n × ℝ
  | a s p => (σ s p.1.1, narrowAngle s)
  | b s p => (σ s p.1.1, wideAngle s)
  | c s i _ => (σ (opposite s) i, narrowAngle (opposite s))
  | e s i _ => (σ (opposite s) i, wideAngle (opposite s))

/-- The chord goes across the axis. -/
def IsLong : SlicedChord n m → Prop
  | a _ _ | b _ _ => False
  | c _ _ _ | e _ _ _ => True

end SlicedChord

/-- The chords of the thin knot `K` have the names `N`. -/
structure IsNaming (r z : Fin n → ℝ → ℝ) (ε : ℝ) (σ : ZMod (2 * m) → Equiv.Perm (Fin n))
    {K : SpaceKnot} (N : SlicedChord n m → ReebChord K) : Prop where
  bijective : Function.Bijective N
  degree : ∀ x, (N x).degree = x.degree
  start : ∀ x, (N x).start.1 = point r z ε (x.startAt σ).1 (x.startAt σ).2
  finish : ∀ x, (N x).finish.1 = point r z ε (x.finishAt σ).1 (x.finishAt σ).2

/-- The chords of thin knots have names, for all wavy strands with one bound. -/
theorem IsSteep.eventually_exists_isNaming (hm : 0 < m) (C : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i j, ρ.SameCycle i j) → ∀ (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) (K : SpaceKnot),
        IsKnot r z ε K → ∃ N : SlicedChord n m → ReebChord K, IsNaming r z ε σ N := by
  filter_upwards [IsSteep.eventually_exists_slicedChord hm C] with ε hε ρ r z h hρ σ K hK
  obtain ⟨e, h0, h1, h2, h3, h4⟩ := hε h hρ σ σ K hK
  refine ⟨e, e.bijective, h0, ?_, ?_⟩
  · rintro (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩)
    exacts [(h1 s p).1, (h2 s p).1, (h3 s i j).1, (h4 s i j).1]
  · rintro (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩)
    exacts [(h1 s p).2, (h2 s p).2, (h3 s i j).2, (h4 s i j).2]

/-- The chords of thin knots have names. -/
theorem IsSliced.exists_isNaming {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (hm : 0 < m)
    (h : IsSliced m ρ r z) (hρ : ∀ i j, ρ.SameCycle i j)
    (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∃ N : SlicedChord n m → ReebChord K, IsNaming r z ε σ N :=
  let ⟨C, _, hC⟩ := h.exists_isTame hm
  (IsSteep.eventually_exists_isNaming hm C).mono fun _ hε => hε hC.toIsSteep hρ σ

end KnotContact.Thin

end
