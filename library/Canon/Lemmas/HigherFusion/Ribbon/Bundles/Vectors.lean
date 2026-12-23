import Canon.Lemmas.Analysis.SmoothExtensions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Basic

/-!
# Points with parameters and their vectors

The points of `ℝ^N` with a parameter are a retract of a normed space.  Sets of points and functions
of points are described there.

## Main results

* `HigherFusion.ParameterSpace.mem_image_toVec`: the vectors of a set of points.
* `HigherFusion.ParameterSpace.isSmoothOn_iff`: smooth functions in terms of vectors.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.ParameterSpace

variable {Q : ParameterSpace} {N : ℕ}

/-- The point under the vector of a point is this point. -/
theorem ofVec_toVec (Q : ParameterSpace) {N : ℕ} (x : Q.Points N) : Q.ofVec (Q.toVec x) = x :=
  Prod.ext rfl (Q.retract_vec x.2)

/-- The vector of a point depends continuously on it. -/
theorem continuous_toVec : Continuous (Q.toVec : Q.Points N → (Fin N → ℝ) × Q.Vec) :=
  continuous_fst.prodMk (Q.continuous_vec.comp continuous_snd)

/-- The point under a vector depends continuously on it. -/
theorem continuous_ofVec : Continuous (Q.ofVec : (Fin N → ℝ) × Q.Vec → Q.Points N) :=
  continuous_fst.prodMk (Q.continuous_retract.comp continuous_snd)

/-- The vector of a point depends smoothly on the vectors over this point. -/
theorem contDiff_toVec_ofVec (Q : ParameterSpace) (N : ℕ) :
    ContDiff ℝ ∞ fun v : (Fin N → ℝ) × Q.Vec => Q.toVec (Q.ofVec v) :=
  contDiff_fst.prodMk (Q.contDiff_vec_retract.comp contDiff_snd)

/-- A vector over a parameter is the vector of the point under it. -/
theorem toVec_ofVec {v : (Fin N → ℝ) × Q.Vec} (h : v.2 ∈ range Q.vec) :
    Q.toVec (Q.ofVec v) = v := by
  obtain ⟨s, hs⟩ := h
  refine Prod.ext rfl ?_
  change Q.vec (Q.retract v.2) = v.2
  rw [← hs, Q.retract_vec]

/-- The vectors of the points of a set. -/
theorem mem_image_toVec {S : Set (Q.Points N)} {v : (Fin N → ℝ) × Q.Vec} :
    v ∈ Q.toVec '' S ↔ v.2 ∈ range Q.vec ∧ Q.ofVec v ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨_, rfl⟩, by rwa [ofVec_toVec]⟩
  · exact fun h => ⟨_, h.2, toVec_ofVec h.1⟩

/-- Points under vectors near the vector of a point are near this point. -/
theorem eventually_nhds_toVec {x : Q.Points N} {p : Q.Points N → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ v in 𝓝 (Q.toVec x), p (Q.ofVec v) := by
  have h1 := (continuous_ofVec (Q := Q) (N := N)).tendsto (Q.toVec x)
  rw [ofVec_toVec] at h1
  exact h1.eventually h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Q.Points N → F}
  {S : Set (Q.Points N)}

/-- Smooth functions on a set of points with parameters, in terms of vectors. -/
theorem isSmoothOn_iff :
    Q.IsSmoothOn f S ↔ ExtendsSmoothlyOn (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' S) := by
  constructor
  · intro h v hv
    obtain ⟨g, hg, hfg⟩ := h _ hv
    have hs := Q.contDiff_toVec_ofVec N
    refine ⟨fun v => g (Q.toVec (Q.ofVec v)), ?_, ?_⟩
    · filter_upwards [hs.continuous.continuousAt.eventually hg] with v hv
      exact ContDiffAt.comp v hv hs.contDiffAt
    exact (tendsto_nhdsWithin_iff.2 ⟨continuous_ofVec.continuousWithinAt,
      self_mem_nhdsWithin⟩).eventually hfg
  · intro h x hx
    obtain ⟨g, hg, hfg⟩ := h (Q.toVec x) (by rwa [mem_preimage, Q.ofVec_toVec])
    refine ⟨g, hg, ?_⟩
    have := (tendsto_nhdsWithin_iff.2 ⟨continuous_toVec.continuousWithinAt (s := S) (x := x),
      eventually_mem_nhdsWithin.mono fun y hy => by
        rwa [mem_preimage, Q.ofVec_toVec]⟩).eventually hfg
    simpa only [Q.ofVec_toVec] using this

/-- Smooth functions are continuous. -/
theorem IsSmoothOn.continuousOn (hf : Q.IsSmoothOn f S) : ContinuousOn f S := fun x hx => by
  obtain ⟨g, hg, h⟩ := hf x hx
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h (h.self_of_nhdsWithin hx)
  exact (hg.self_of_nhds.continuousAt.comp continuous_toVec.continuousAt).continuousWithinAt

/-- Smooth functions are continuously differentiable functions of the vectors. -/
theorem IsSmoothOn.contDiffOn (hf : Q.IsSmoothOn f S) :
    ContDiffOn ℝ ∞ (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' S) := fun v hv =>
  have ⟨_, hg, h⟩ := isSmoothOn_iff.1 hf v hv
  hg.self_of_nhds.contDiffWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin hv)

end HigherFusion.ParameterSpace

end
