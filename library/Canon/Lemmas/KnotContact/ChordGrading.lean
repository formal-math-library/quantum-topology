/-
The grading of a Reeb chord of a conormal torus is the Morse index.
-/
import Canon.KnotContact.ChordGrading
import Canon.Lemmas.KnotContact.ChordGrading.ChordPlanes

/-!
# The grading of a Reeb chord is the Morse index

The degree of a Reeb chord of a conormal torus in the Legendrian algebra, by the Maslov index of the
tangent planes along the lift, is the Morse index of the squared distance at the chord.

## Main results

* `KnotContact.ReebChord.hasGrading_iff`: a nondegenerate chord has this degree and no other one,
  and a degenerate chord has no degree.
-/

noncomputable section

namespace KnotContact

variable {K : SpaceKnot}

/-- **The tangent plane of the projected lift.** -/
theorem projectedPlane_eq {x : Phase} (hx : x ∈ unitConormal K) :
    projectedPlane K x = liftPlane K x :=
  span_projection hx rfl

/-- **The degree of a Reeb chord is the Morse index.** -/
theorem ReebChord.hasGrading_iff {c : ReebChord K} {k : ℤ} :
    c.HasGrading k ↔ c.hessian.det ≠ 0 ∧ k = c.degree := by
  have hf := projectedPlane_eq (show c.finish ∈ unitConormal K from c.finish_mem)
  have hs := projectedPlane_eq c.start_mem
  constructor
  · rintro ⟨γ, θ, hθ, h, hk⟩
    have h' := ChordGrading.eq_of_path c hθ
      (fun t => ⟨(h t).1, projectedPlane_eq (h t).1 ▸ (h t).2⟩) (hf ▸ hs ▸ hk)
    exact ⟨h'.1, add_right_cancel h'.2⟩
  · rintro ⟨hc, rfl⟩
    obtain ⟨γ, θ, hθ, h, hk⟩ := ChordGrading.exists_path c hc
    exact ⟨γ, θ, hθ, fun t => ⟨(h t).1, (projectedPlane_eq (h t).1).symm ▸ (h t).2⟩,
      hf.symm ▸ hs.symm ▸ hk⟩

end KnotContact

end
