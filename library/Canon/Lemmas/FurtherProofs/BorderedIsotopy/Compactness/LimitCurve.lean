/-
A simple twisted curve without defect is an embedded curve of its chords, sorted at given heights.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Immersion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.ChordsAtHeight

/-!
# From a limit to a curve

The list of chords of a simple twisted curve may be replaced by any list that gives the chords at
given increasing heights covering those of its punctures.  A simple twisted curve that is injective,
whose moving map is immersed with the projection to the strip, and which has no empty set of chords
is an embedded curve.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.withChords`.
* `BorderedFloer.Isotopy.IsSimpleCurve.isCurve`.
-/

open scoped Manifold
open Set HeegaardFloer DiscBranchedCover

noncomputable section

namespace BorderedFloer.Isotopy.IsSimpleCurve

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The chords at given heights.** -/
theorem withChords (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {t : Fin ρs'.length → ℝ} (ht : StrictMono t)
    (hcover : ∀ q ∈ E, ∃ l, v q = 1 + t l * Complex.I)
    (hiff : ∀ (l : Fin ρs'.length) c, c ∈ ρs'[(l : ℕ)] ↔
      ∃ q ∈ E, v q = 1 + t l * Complex.I ∧ H.HasChord u q c) :
    IsSimpleCurve H J x y ρs' Pm Pp E u v := by
  obtain ⟨t₀, -, -, -, huniq⟩ := h.exists_chords_iff
  obtain ⟨t₁, lab, -, -, hlab⟩ := h.chords
  choose l hl using fun q : E => hcover q q.2
  refine { h with chords := ⟨t, fun q => (l q, (lab q).2), ht, ⟨fun q _ => ?_,
    fun q _ q' _ e => ?_, fun p hp => ?_⟩, fun q => ⟨hl q, (hlab q).2⟩⟩ }
  · exact (hiff _ _).2 ⟨q, q.2, hl q, (hlab q).2⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    refine Subtype.ext (huniq q q.2 q' q'.2 ((hl q).trans ?_) _ (hlab q).2
      (show H.HasChord u q' (lab q).2 by
        rw [show (lab q).2 = (lab q').2 from e2]; exact (hlab q').2))
    rw [show l q = l q' from e1, hl q']
  · obtain ⟨q, hq, hv, hc⟩ := (hiff p.1 p.2).1 hp
    refine ⟨⟨q, hq⟩, mem_univ _, Prod.ext (ht.injective ?_) (h.eq_of_hasChord (hlab ⟨q, hq⟩).2 hc)⟩
    simpa using congrArg Complex.im ((hl ⟨q, hq⟩).symm.trans hv)

/-- **An embedded curve.** -/
theorem isCurve (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hinj : InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ)
    (himm : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 →
      Adjunction.IsImmersedOver (fun q => H.twist (v q) (u q)) v c)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) : H.IsCurve J x y ρs Pm Pp E u v where
  source := h.source
  punctures := h.punctures
  continuous := h.continuous
  holomorphic e he := by
    have := h.source.1
    have := h.source.2
    refine ⟨(h.holomorphic e he).1, (h.holomorphic e he).2.1, fun z hz =>
      ⟨(h.holomorphic e he).2.2 z hz, ?_⟩⟩
    have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
    have hb : param e z ∉ (𝓡∂ 2).boundary X := fun hb => hz.1.ne' (by
      rw [← coord_param e hzh]
      exact (coord_im_eq_zero_iff he (param_mem_source e hzh)).2 hb)
    exact himm _ (h.isStripMap.re_mem_Ioo hb) e he z hz.1 hz.2 rfl
  strip := h.strip
  boundary := h.boundary
  eq_puncture_iff := h.eq_puncture_iff
  tendsto := h.tendsto
  asymptotic := h.asymptotic
  fixed := h.fixed
  branchedCover := h.branchedCover
  monotone := h.monotone
  avoids := h.avoids
  embedded := hinj
  nonempty_chords := hne
  chords := h.chords

end BorderedFloer.Isotopy.IsSimpleCurve
