/-
The capping operators of the source at the chords of a link.
-/
import Canon.Lemmas.KnotContact.LinkPlanes
import Canon.Lemmas.KnotContact.SourceCapping.Angles
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingExists

/-!
# The capping operators of the source at the chords of a link

The chords of the link of a conormal torus and a fibre sphere have capping operators at negative and
at positive punctures.

## Main definition

* `KnotContact.LinkChord.cappingEnds J c b`: what the capping operators of the source at a chord
  depend on, at a positive puncture if `b` holds and at a negative one otherwise.

## Main results

* `KnotContact.LinkChord.exists_isStaticBeyond_iff`: the operators with these ends.
* `KnotContact.LinkChord.nonempty_closingPath`, `KnotContact.ReebChord.nonempty_closingPath`:
  closing paths exist.
-/

open Complex (I)
open FurtherNotions.ConormalCaps (isCompatible_chordForm)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace LinkChord

/-- A puncture at a chord of the link, positive if `b` holds.  At a negative puncture the first
angle is positive and less than `π` and the second one negative, above `-π` for even and between
`-2π` and `-π` for odd degree.  At a positive puncture the planes are exchanged.  Then both angles
are negative: the first one is above `-π`, and so is the second one for odd degree, while it is
between `-2π` and `-π` for even degree.  A full turn is added at negative punctures in positive
degree and at positive punctures in degree zero. -/
def cappingEnds (J : Phase → Phase →L[ℝ] Phase) (c : LinkChord K p) (b : Bool) : CappingEnds where
  left := linkCondition K p J (bif b then c.start else c.finish)
  right := linkCondition K p J (bif b then c.finish else c.start)
  radial := c.radial J
  halfTurns := bif b then ![-1, if Even c.degree then -2 else -1]
    else ![0, if Even c.degree then -1 else -2]
  hasFullTurn := bif b then c.degree == 0 else c.degree != 0

variable (c : LinkChord K p) (b : Bool)

/-- The index of the completed operators. -/
theorem index_cappingEnds (J : Phase → Phase →L[ℝ] Phase) :
    (c.cappingEnds J b).index = bif b then 2 - (c.degree : ℤ) else c.degree + 2 := by
  have h := c.degree_le_two
  unfold CappingEnds.index cappingEnds
  generalize c.degree = d at h
  interval_cases d <;> cases b <;> simp +decide

/-- For a lifted structure the ends of the operators at a chord are those of the source. -/
theorem exists_isStaticBeyond_iff (hJ : IsCylindrical J) (hl : IsLifted J) {C : EndOperator} :
    (∃ R, C.IsStaticBeyond J (c.cylinder b)
      (linkCondition K p J (bif b then c.finish else c.start))
      (linkCondition K p J (bif b then c.start else c.finish)) R) ↔
      (c.cappingEnds J b).AreEndsOf C.frame C.potential := by
  have h (z : ℂ) (hz : z ∈ upperHalf) : linearPotential J (c.cylinder b) endStrip (z.arg * I) = 0 :=
    c.linearPotential_cylinder hJ hl b
      (by simpa [endStrip] using ⟨hz, Complex.arg_le_pi z⟩)
  refine ⟨fun ⟨R, _, h1, h2, h3⟩ => ⟨R, h1, h2, fun z hz hR => ContinuousLinearMap.ext fun v => ?_⟩,
    fun ⟨R, h1, h2, h3⟩ => ⟨max R 1, by positivity, fun s hs => h1 s ?_, fun s hs => h2 s ?_,
      fun z hz hR v => ?_⟩⟩
  · rw [h3 z hz hR, h z hz]
    exact smul_zero _
  · exact (le_max_left R 1).trans hs
  · exact hs.trans (neg_le_neg (le_max_left R 1))
  · rw [h3 z hz ((le_max_left R 1).trans hR), h z hz]
    exact (smul_zero _).symm

/-- **The closing paths of the source exist** at every chord in general position. -/
theorem nonempty_closingPath (hJ : IsCylindrical J) (hl : IsLifted J) (h : HasMorseLinkChords K p) :
    Nonempty (ClosingPath (c.cappingEnds J b)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = bif b then 2 - (c.degree : ℤ) else c.degree + 2 := by
    cases b
    exacts [⟨c.degree + 2, rfl⟩, ⟨2 - c.degree, Nat.cast_sub c.degree_le_two⟩]
  obtain ⟨C, rfl, hR, hC, -⟩ := c.exists_endOperator hJ h b hn
  have hE := (c.exists_isStaticBeyond_iff b hJ hl).1 hR
  have hi := hn.trans (c.index_cappingEnds b J).symm
  have hΩ := isCompatible_chordForm (x := c.start) hJ (norm_ne_zero_iff.1 (by simp [c.norm_start]))
  have h0 := c.chordForm_linkCondition_start hJ
  have h1 := c.chordForm_linkCondition_finish hJ hl
  have hr := c.radial_ne_zero hJ
  have hr0 := c.radial_mem_range_start (J := J)
  have hr1 := c.radial_mem_range_finish hJ hl
  cases b
  · exact CappingEnds.nonempty_closingPath hΩ h1 h0 hr hr1 hr0
      (fun _ _ => c.exists_eq_smul_radial hJ hl h) hC hE hi
  · exact CappingEnds.nonempty_closingPath hΩ h0 h1 hr hr0 hr1
      (fun _ _ e => (c.exists_eq_smul_radial hJ hl h e.symm).imp fun _ => e.trans) hC hE hi

end LinkChord

/-- A negative puncture at a chord of the knot is one at a chord of the link. -/
theorem ReebChord.cappingEnds_toLinkChord (hp : ∀ s, K 0 s ≠ p) (J : Phase → Phase →L[ℝ] Phase)
    (c : ReebChord K) : (c.toLinkChord p).cappingEnds J false = c.cappingEnds J := by
  have h (x : Phase) (hx : x ∈ unitConormal K) : linkCondition K p J x = coneCondition K J x := by
    obtain ⟨s, hs, -⟩ := hx
    exact congrArg _ (if_neg fun h => hp s (hs.trans h))
  have h1 : (c.toLinkChord p).degree = c.degree := c.degree_toLinkChord
  unfold LinkChord.cappingEnds cappingEnds
  rw [h1]
  exact congrArg₂ (fun L L' => CappingEnds.mk L L' _ _ _) (h _ c.finish_mem) (h _ c.start_mem)

/-- **The closing paths of the source exist** at every nondegenerate chord of the knot. -/
theorem ReebChord.nonempty_closingPath (hJ : IsCylindrical J) (hl : IsLifted J)
    (h : HasMorseChords K) (c : ReebChord K) : Nonempty (ClosingPath (c.cappingEnds J)) := by
  obtain ⟨p, hp⟩ := h.exists_hasMorseLinkChords
  exact c.cappingEnds_toLinkChord hp.notMem J ▸
    (c.toLinkChord p).nonempty_closingPath false hJ hl hp

end KnotContact

end
