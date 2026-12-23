/-
The generators of the instanton homology of the flat three-torus.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusPair
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusFrame

/-!
# Generators on the flat three-torus

On the flat three-torus with a coordinate circle there are two classes of flat connections.  Both
are non-degenerate, and all instantons are regular.  So no perturbation is needed.

## Main results

* `FurtherProofs.InstantonKnot.TorusClasses.isIso_circleConnection_or`: the classes.
* `FurtherProofs.InstantonKnot.TorusClasses.isGoodUpTo_nil`: the empty perturbation is good.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedTorus GaugeAnalysis.BifoldConnection
open InstantonFloer.Admissible.TorusModel (atlas metric)

noncomputable section

namespace FurtherProofs.InstantonKnot.TorusClasses

open Official

private theorem convex_domain (i : atlas.Index) : Convex ℝ (atlas.domain i) := convex_ball _ _

/-- **Three flat connections** with a given marked circle are not pairwise different. -/
private theorem exists_isIso_or {c c' : MarkedConnection atlas univ dualCircle}
    (h : c.form ∈
      criticalForms metric ([] : InstantonWeb.Perturbation atlas univ dualCircle) c.spin)
    (h' : c'.form ∈
      criticalForms metric ([] : InstantonWeb.Perturbation atlas univ dualCircle) c'.spin) :
    (∃ τ, c.IsIso circleConnection τ) ∨ (∃ τ, c'.IsIso circleConnection τ) ∨ ∃ τ, c.IsIso c' τ := by
  have hw := isTransverseCurve_dualCircle
  have h0 := circleConnection.isConnection
  have hS := isTermOf_nil metric isOriented_atlas convex_domain circleConnection.spin h0
  obtain ⟨σ, hσ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw c.isMarking
    circleConnection.isMarking
  obtain ⟨σ', hσ', hL'⟩ := exists_isBundleIso_of_isTransverseCurve hw c'.isMarking
    circleConnection.isMarking
  have hB := Marking.isConnection_carriedForm hσ c.isConnection
  have hB' := Marking.isConnection_carriedForm hσ' c'.isConnection
  let b : MarkedConnection atlas univ dualCircle :=
    { circleConnection with form := _, isConnection := hB }
  let b' : MarkedConnection atlas univ dualCircle :=
    { circleConnection with form := _, isConnection := hB' }
  have hb : c.IsIso b σ := ⟨hσ, Marking.carries_carriedForm hσ, hL⟩
  have hb' : c'.IsIso b' σ' := ⟨hσ', Marking.carries_carriedForm hσ', hL'⟩
  have h1 {B₁ B₂ : FrameOneForm atlas} (hB₁ : bundle.IsConnection B₁) (hB₂ : bundle.IsConnection B₂)
      (h : (quaternions convex_domain).IsGaugeEquivalent
        (Official.toForm (I := 𝓡 3) metric isOriented_atlas convex_domain (B₂ - 0))
        (Official.toForm (I := 𝓡 3) metric isOriented_atlas convex_domain (B₁ - 0))) :
      ∃ τ, MarkedConnection.IsIso
        { circleConnection with form := B₂, isConnection := hB₂ }
        { circleConnection with form := B₁, isConnection := hB₁ } τ :=
    let ⟨_, h2⟩ := (isGaugeEquivalent_iff (J := 𝓡 3) metric isOriented_atlas convex_domain hw
      circleConnection hB₁ hB₂).1 h
    ⟨_, isIso_symm h2⟩
  have h2 : Official.toForm (I := 𝓡 3) metric isOriented_atlas convex_domain (0 - 0) = 0 := by
    simpa using toForm_add (I := 𝓡 3) metric isOriented_atlas convex_domain 0 0
  rcases isGaugeEquivalent_or (hA := convex_domain)
    ((isCritical_toForm_iff (I := 𝓡 3) metric isOriented_atlas convex_domain h0 hS hB).2
      (mem_criticalSet_of_isIso metric [] hb h))
    ((isCritical_toForm_iff (I := 𝓡 3) metric isOriented_atlas convex_domain h0 hS hB').2
      (mem_criticalSet_of_isIso metric [] hb' h')) with h3 | h3 | h3
  · obtain ⟨τ, hτ⟩ := h1 isConnection_zero hB (h2 ▸ h3)
    exact .inl ⟨_, isIso_trans hb hτ⟩
  · obtain ⟨τ, hτ⟩ := h1 isConnection_zero hB' (h2 ▸ h3)
    exact .inr (.inl ⟨_, isIso_trans hb' hτ⟩)
  · obtain ⟨τ, hτ⟩ := h1 hB' hB h3
    exact .inr (.inr ⟨_, isIso_trans (isIso_trans hb hτ) (isIso_symm hb')⟩)

/-- **The classes of flat connections**: there are two. -/
theorem isIso_circleConnection_or {c : MarkedConnection atlas univ dualCircle}
    (h : c.form ∈
      criticalForms metric ([] : InstantonWeb.Perturbation atlas univ dualCircle) c.spin) :
    (∃ τ, c.IsIso circleConnection τ) ∨ ∃ τ, c.IsIso flippedConnection τ :=
  (exists_isIso_or (c' := flippedConnection) h (zero_mem_criticalSet _)).imp_right fun h1 =>
    h1.resolve_left fun ⟨_, hτ⟩ => flippedConnection_not_isIso _ (isIso_symm hτ)

/-- **The empty perturbation is good** on the flat three-torus. -/
theorem isGoodUpTo_nil (k : ℤ) :
    IsGoodUpTo metric ([] : InstantonWeb.Perturbation atlas univ dualCircle) k := by
  have := InstantonFloer.TorusAxis.connectedSpace
  refine isGoodUpTo_of_isParallel isTransverseCurve_dualCircle (isParallel_frameCover convex_domain)
    circleConnection (fun α hα => ?_) k
  let c : MarkedConnection atlas univ dualCircle :=
    { circleConnection with form := α, isConnection := hα.1 }
  rcases isIso_circleConnection_or (c := c) hα with ⟨τ, hτ⟩ | ⟨τ, hτ⟩
  · exact (isNondegenerate_iff_of_isIso metric [] hτ).1 circleConnection_nondegenerate.2
  · exact (isNondegenerate_iff_of_isIso metric [] hτ).1 (isNondegenerate_zero _)

end FurtherProofs.InstantonKnot.TorusClasses
