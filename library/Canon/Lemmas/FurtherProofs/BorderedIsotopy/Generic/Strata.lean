/-
Strata of twisted simple curves by the positions of their branch values.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.Strata
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Translate

/-!
# Strata of twisted simple curves

Twisted simple curves fall into the countably many strata of the diagram, by their generators,
their chords and the positions of the critical values of the projection to the strip.

## Main definitions

* `BorderedFloer.Isotopy.stratumMaps`: the tautological maps of the twisted curves of a stratum.

## Main results

* `BorderedFloer.Isotopy.exists_stratumType`: every non-trivial simple curve lies in a stratum.
* `BorderedFloer.Isotopy.eventually_translate_mem_stratumMaps`: for a twist that does not depend on
  the height small translates stay in it.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

variable (H) in
/-- The tautological maps of the twisted curves of a stratum. -/
def stratumMaps (t : StratumType (H : AnalyticBorderedDiagram Z)) (J : H.StructureFamily) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) :=
  {w | ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ),
      IsSimpleCurve H J t.bottom t.top t.chords Pm Pp E u v ∧
        IsTautological (H : AnalyticBorderedDiagram Z) Pm Pp u v w ∧
          IsInStratum (H : AnalyticBorderedDiagram Z) t u v}

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- There are finitely many critical values. -/
theorem IsSimpleCurve.finite_criticalValues (h : IsSimpleCurve H J x y ρs Pm Pp E u v) :
    (criticalValues v).Finite := by
  have := h.source.1
  have := h.source.2
  exact h.isStripMap.finite_not_injOn.image v

/-- **Every non-trivial simple curve lies in a stratum.** -/
theorem exists_stratumType (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological (H : AnalyticBorderedDiagram Z) Pm Pp u v w) (hne : ∃ q, u q ∉ x.1) :
    ∃ t : StratumType (H : AnalyticBorderedDiagram Z), t.bottom = x ∧ t.top = y ∧ t.chords = ρs ∧
      IsInStratum (H : AnalyticBorderedDiagram Z) t u v ∧ w ∈ stratumMaps H t J := by
  set S := criticalValues v
  obtain ⟨U, hU, hUd⟩ := h.finite_criticalValues.t2_separation
  choose b hbc hbU using fun c : S => exists_ratBox ((hU c.1).2.mem_nhds (hU c.1).1)
  have := h.finite_criticalValues.fintype
  let e := Fintype.equivFin S
  have key : IsInStratum (H : AnalyticBorderedDiagram Z)
      ⟨x, y, ρs, Fintype.card S, fun i => b (e.symm i)⟩ u v := by
    refine ⟨hne, fun i j hij => ?_, fun c hc => ⟨e ⟨c, hc⟩, ?_⟩, fun i => ?_⟩
    · exact (hUd (e.symm i).2 (e.symm j).2 fun he =>
        hij (e.symm.injective (Subtype.ext he))).mono (hbU _) (hbU _)
    · show c ∈ ratBox (b (e.symm (e ⟨c, hc⟩)))
      rw [e.symm_apply_apply]
      exact hbc _
    · refine ⟨(e.symm i).1, ⟨(e.symm i).2, hbc _⟩, fun c hc => ?_⟩
      by_contra hne'
      exact disjoint_left.1 (hUd hc.1 (e.symm i).2 hne') (hU c).1 (hbU _ hc.2)
  exact ⟨_, rfl, rfl, rfl, key, X, inferInstance, inferInstance, Pm, Pp, E, u, v, h, hw, key⟩

/-- **Small translates stay in the stratum**, if the twist does not depend on the height. -/
theorem eventually_translate_mem_stratumMaps
    (hH : ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a)
    {t : StratumType (H : AnalyticBorderedDiagram Z)} (hw : w ∈ stratumMaps H t J) :
    ∀ᶠ τ : ℝ in 𝓝 0, FloerAnalysis.translate τ w ∈ stratumMaps H t J := by
  obtain ⟨X', _, _, Pm', Pp', E', u', v', h, hT, hne, hdisj, hcov, huni⟩ := hw
  choose c hc huniq using huni
  have hev : ∀ᶠ τ : ℝ in 𝓝 0, ∀ i, c i + (-τ : ℝ) * Complex.I ∈ ratBox (t.box i) := by
    refine eventually_all.2 fun i => ?_
    have hcont : Continuous fun τ : ℝ => c i + (-τ : ℝ) * Complex.I := by fun_prop
    exact hcont.continuousAt.eventually_mem ((isOpen_ratBox _).mem_nhds (by simpa using (hc i).2))
  filter_upwards [hev] with τ hτ
  refine ⟨X', inferInstance, inferInstance, Pm', Pp', E', u', _,
    h.translate_of_eq (r := -τ) fun z => funext fun a => hH z a _, hT.translate τ, hne, hdisj, ?_,
    fun i => ?_⟩
  · rw [criticalValues_translate]
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨i, hi⟩ := hcov d hd
    exact ⟨i, huniq i d ⟨hd, hi⟩ ▸ hτ i⟩
  · rw [criticalValues_translate]
    refine ⟨c i + (-τ : ℝ) * Complex.I, ⟨⟨_, (hc i).1, rfl⟩, hτ i⟩, ?_⟩
    rintro _ ⟨⟨d, hd, rfl⟩, hdi⟩
    obtain ⟨j, hj⟩ := hcov d hd
    have hij : i = j := by_contra fun hij =>
      disjoint_left.1 (hdisj hij) hdi (huniq j d ⟨hd, hj⟩ ▸ hτ j)
    rw [hij, huniq j d ⟨hd, hj⟩]

end BorderedFloer.Isotopy
