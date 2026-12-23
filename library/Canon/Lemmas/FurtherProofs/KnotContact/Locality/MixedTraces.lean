/-
Buildings over a knot and a point, and the chords from the centre to a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCopies
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.ThinTraces
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedBoundary
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedBuildings

/-!
# Mixed buildings over a thin knot

The ends of the chords of a disc lie over every closed set over which its boundary lies.  A building
over a chord of the knot, on the link with a point, is one on the knot alone if its discs have such
chords only.  The chords from the origin to a thin knot end at slices.

## Main results

* `KnotContact.LinkDisc.isOver_of_isClosed`: the ends of a disc lie with its boundary.
* `KnotContact.IsTrace.exists_of_isPure`: buildings on the knot.
* `KnotContact.Thin.sin_eq_zero_of_isToKnot`: the ends of the chords from the origin.
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {J : Phase → Phase →L[ℝ] Phase}

/-- If the boundary of a disc lies over a closed set, then so do the ends of its chords. -/
theorem LinkDisc.isOver_of_isClosed (S : LinkCoordinates K p) {U : Set Space} (hU : IsClosed U)
    {D : LinkDisc K p J} (h : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → (D.toFun s).1 ∈ U) :
    D.IsOver U := by
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates S.isSeifertNormal p
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have hfr := D.isFramedDisc hF
  have key {G : Filter ℝ} [G.NeBot] {q : Phase}
      (hq : Tendsto (fun s : ℝ => unitCovector (D.toFun s)) G (𝓝 q)) (hG : G ≤ cofinite) :
      q.1 ∈ U := by
    refine hU.mem_of_tendsto hq.fst_nhds ?_
    filter_upwards [hG (eventually_all.2 fun i => eventually_cofinite_ne (D.puncture i))]
      with s hs using h s hs
  refine ⟨?_, fun i => ?_, h⟩
  · obtain ⟨h1, h2⟩ := hfr.tendsto_atBot_atTop
    obtain ⟨h3, h4⟩ := (hF D.top).2.1.curve_ends
    rw [h3] at h1
    rw [h4] at h2
    exact ⟨key h2 atTop_le_cofinite, key h1 atBot_le_cofinite⟩
  · obtain ⟨h1, h2⟩ := hfr.tendsto_left_right i
    have h3 : (D.framedEnd F i).IsOver ((D.chord i).cylinder (D.isPositive i)) := by
      rw [framedEnd]
      cases D.isPositive i
      exacts [(hF _).2.1, (hF _).2.1.reverse]
    obtain ⟨h4, h5⟩ := h3.curve_ends
    rw [h4] at h1
    rw [h5] at h2
    replace h1 := key h1 ((nhdsWithin_mono _ fun _ h => ne_of_lt h).trans (nhdsNE_le_cofinite _))
    replace h2 := key h2 ((nhdsWithin_mono _ fun _ h => ne_of_gt h).trans (nhdsNE_le_cofinite _))
    cases hb : D.isPositive i <;> rw [hb] at h1 h2
    exacts [⟨h2, h1⟩, ⟨h1, h2⟩]

/-- A building over a chord of the knot, on the link, is one on the knot, if all discs with a chord
of this sort at infinity have chords of this sort at their ends. -/
theorem IsTrace.exists_of_isPure {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (c.cylinder false)) {P : LinkChord K p → Prop}
    (hP : ∀ c, P c → c.IsPure)
    (hP' : ∀ {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K p}
      {e : Fin k → LinkChord K p}, IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false)
        (fun i => (e i).cylinder false) → P c → ∀ i, P (e i))
    {c : Chord (conormalCone K ∪ fibreCone p)} {l : List (Chord (conormalCone K ∪ fibreCone p))}
    {B : Set Phase} (h : IsTrace J c l B) (hc : P (Chord.linkEquiv.symm c)) :
    ∃ l', IsTrace J (.ofReebChord ((Chord.linkEquiv.symm c).toReebChord (hP _ hc))) l' B := by
  induction h with
  | chord c => exact ⟨_, .chord _⟩
  | @disc c k x e u l B hu hpart ih =>
    have h1 := hP' (c := Chord.linkEquiv.symm c) (e := fun i => Chord.linkEquiv.symm (e i)) hu hc
    choose l' hl' using fun i => ih i (h1 i)
    exact ⟨_, .disc (Thin.isDisc_of_isPure hF hu (hP _ hc) fun i => hP _ (h1 i)) hl'⟩

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}

/-- Angles over one point belong to the same slices. -/
theorem slice_of_point_eq (h : IsConfLoop ρ r z) (hε : 0 < ε) {i j : Fin n} {a b : ℝ}
    (hab : point r z ε i a = point r z ε j b) : Real.sin (2 * m * a) = Real.sin (2 * m * b) ∧
      Real.cos (2 * m * a) = Real.cos (2 * m * b) := by
  obtain ⟨-, k, hk⟩ := eq_of_point_eq h hε hab
  rw [show a = b + (2 * k : ℤ) * Real.pi by push_cast; linear_combination hk]
  exact slice_add b (2 * k)

/-- The chords from the origin end at slices, if the distance is critical there only. -/
theorem sin_eq_zero_of_isToKnot (h : IsConfLoop ρ r z) (hε : 0 < ε) (hK : IsKnot r z ε K)
    (hcrit : ∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0)
    {c : LinkChord K 0} (hc : c.IsToKnot) {i : Fin n} {θ : ℝ}
    (hθ : point r z ε i θ = c.finish.1) : Real.sin (2 * m * θ) = 0 := by
  obtain ⟨s, hs, hs', -⟩ := hc.exists_parameter (hK.ne_zero h hε)
  obtain ⟨j, t, -, hj⟩ := hK.exists_isAt h s 0
  rw [sub_zero, hj.apply, hj.deriv, inner_smul_right, mul_eq_zero,
    or_iff_right (Nat.cast_ne_zero.2 i.pos.ne')] at hs'
  exact (slice_of_point_eq h hε (hθ.trans (hs.symm.trans hj.apply))).1.trans (hcrit j t hs')

end Thin

end KnotContact
