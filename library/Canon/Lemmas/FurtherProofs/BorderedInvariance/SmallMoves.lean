/-
The type A module for generic structures under small translates of the β-circles.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.BandTranslate
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FurtherProofs.BorderedGlue.Steps
import Canon.Lemmas.FurtherProofs.BorderedInvariance.RightDiffeo

/-!
# Small translates

Whether the type A module of a bordered diagram is equivalent to a given module for generic
structures does not change under an identification of diagrams.  So it depends on the right
β-circles of a glued diagram only as point sets, and small translates of these do not change it.

## Main definitions

* `FurtherProofs.BorderedGlue.HasGenericModule`: the property.

## Main results

* `FurtherProofs.BorderedGlue.isRangeInvariant_hasGenericModule`: the circles as point sets.
* `FurtherProofs.BorderedGlue.isTranslateInvariant_hasGenericModule`: small translates.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily IsCircleSystem IsTransverse bandCurve
  isCircleSystem_comp_exp isTransverse_comp_exp)

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}

/-- For generic structures the type A module of the diagram is homotopy equivalent to `M₀`. -/
def HasGenericModule (M₀ : AInfinityModule (borderedDGA W)) (H : AnalyticBorderedDiagram W) :
    Prop :=
  H.HoldsForGenericStructure fun J => ∀ M, H.IsTypeAModule J M → M.IsHomotopyEquivalent M₀

variable {M₀ : AInfinityModule (borderedDGA W)} {H H' : AnalyticBorderedDiagram W}

/-- Identified diagrams have the same generic modules. -/
theorem HasGenericModule.of_diagramEquiv (h : HasGenericModule M₀ H') (e : DiagramEquiv H H') :
    HasGenericModule M₀ H := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := e.holdsForGenericStructure h V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ M hM => hP J hJ M (e.isTypeAModule_pushStructure hM)⟩

/-- Identified diagrams have the same generic modules. -/
theorem hasGenericModule_iff_of_diagramEquiv (e : DiagramEquiv H H') :
    HasGenericModule M₀ H ↔ HasGenericModule M₀ H' :=
  ⟨fun h => h.of_diagramEquiv e.symm, fun h => h.of_diagramEquiv e⟩

section Translate

variable {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus] {K : Set (GluedSurface L H)}
  {G : Fin H.genus → ℝ × ℝ → GluedSurface L H} {c : Fin H.genus → Circle → GluedSurface L H}

/-- The lower circles of a glued diagram as periodic curves. -/
def lowerCurve (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W)
    (i : Fin (L.genus + H.genus)) (u : ℝ) : GluedSurface L H :=
  lowerCircle L H (lowerIndex L H i) (Circle.exp u)

omit [NeZero L.genus] in
/-- They form a system of circles. -/
theorem isCircleSystem_lowerCurve : IsCircleSystem ∅ (lowerCurve L H) :=
  isCircleSystem_comp_exp (c := lowerCircle L H ∘ lowerIndex L H)
    (fun _ => (lowerCircle_spec L H).1 _)
    (fun _ _ hij => (lowerCircle_spec L H).2 ((lowerIndex L H).injective.ne hij))
    fun _ => disjoint_empty _

/-- A system of the right piece crosses the lower circles exactly if curves with the same points
do. -/
theorem IsRightSystem.isTransverse (h : IsRightSystem L H c) (hx : CrossesLower L H c)
    {γ : Fin H.genus → ℝ → GluedSurface L H} (hγ : IsCircleSystem K γ)
    (hr : ∀ i, range (γ i) = range (c i)) : IsTransverse (lowerCurve L H) γ := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  refine (isTransverse_comp_exp (a := lowerCircle L H ∘ lowerIndex L H) (b := c)
    (fun _ => (lowerCircle_spec L H).1 _) h.isSmoothEmbedding fun q j s t hst =>
      hx _ j s t hst).of_range_eq (isCircleSystem_comp_exp (K := ∅) h.isSmoothEmbedding h.disjoint
        fun i => disjoint_empty _) hγ fun i => ⟨i, (hr i).trans ?_⟩
  exact (Circle.exp_surjective.range_comp (c i)).symm

/-- **Small translates** of a system, by any waves, give identified diagrams. -/
theorem IsRightSystem.eventually_nonempty_diagramEquiv (h : IsRightSystem L H c)
    (hx : CrossesLower L H c) (hG : IsBandFamily K G) (hK : fixedSide L H ⊆ K)
    (hc : ∀ i, range (c i) = range fun u => G i (u, 0)) {w : Fin H.genus → ℝ → ℝ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hp : ∀ i, Periodic (w i) (2 * π)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (c' : Fin H.genus → Circle → GluedSurface L H)
      (h' : IsRightSystem L H c') (hx' : CrossesLower L H c'),
      (∀ i, range (c' i) = range fun u => G i (u, t * w i u)) →
        Nonempty (DiagramEquiv (rightDiagram h hx) (rightDiagram h' hx')) := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  filter_upwards [SmallTranslate.eventually_exists_translateIsotopy hG isCircleSystem_lowerCurve
    (h.isTransverse hx (FarFloer.Signs.isCircleSystem_core hG) fun i => (hc i).symm) hw hp]
    with t ht c' h' hx' hc'
  obtain ⟨F, -, -, -, hdet, -, hfix, hlow, himg⟩ := ht
  refine h.nonempty_diagramEquiv (F 1) hx h' hx' (fun x hx => hfix 1 (hK hx)) (hdet 1)
    (fun q => ?_) (congrArg range (funext fun i => ?_))
  · have h1 := hlow 1 ((lowerIndex L H).symm q)
    have h2 : range (lowerCurve L H ((lowerIndex L H).symm q)) = range (lowerCircle L H q) := by
      refine (Circle.exp_surjective.range_comp (lowerCircle L H _)).trans ?_
      rw [Equiv.apply_symm_apply]
    rwa [h2] at h1
  · rw [range_comp, hc i, himg i]
    exact (hc' i).symm

end Translate

variable {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]

omit [NeZero L.genus] in
/-- The circles as point sets determine the generic modules of a system. -/
theorem IsRightSystem.hasGenericModule_iff_of_range {c c' : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightSystem L H c) (hx : CrossesLower L H c) (h' : IsRightSystem L H c')
    (hx' : CrossesLower L H c') (hr : range (range ∘ c) = range (range ∘ c')) :
    HasGenericModule M₀ (rightDiagram h hx) ↔ HasGenericModule M₀ (rightDiagram h' hx') := by
  have hdet : ∀ x : GluedSurface L H, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) (GluedSurface L H) ∞) x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [show ⇑(Diffeomorph.refl 𝓘(ℝ, ℂ) (GluedSurface L H) ∞) = id from rfl, mfderiv_id]
    show 0 < (ContinuousLinearMap.id ℝ ℂ).det
    simp [ContinuousLinearMap.det]
  obtain ⟨e⟩ := h.nonempty_diagramEquiv (Diffeomorph.refl _ _ _) hx h' hx' (fun _ _ => rfl) hdet
    (fun q => image_id _) hr
  exact hasGenericModule_iff_of_diagramEquiv e

/-- **The circles as point sets** determine the generic modules. -/
theorem isRangeInvariant_hasGenericModule : IsRangeInvariant L (HasGenericModule M₀) :=
  fun _ _ _ _ h h' hr => h.system.hasGenericModule_iff_of_range h.crosses h'.system h'.crosses hr

/-- **Small translates** do not change the generic modules. -/
theorem isTranslateInvariant_hasGenericModule : IsTranslateInvariant L (HasGenericModule M₀) := by
  intro H Q G hQ hG h₀ _
  filter_upwards [nhdsWithin_le_nhds (h₀.system.eventually_nonempty_diagramEquiv h₀.crosses hG
    subset_union_left hG.range_bandCurve_zero (w := fun _ => Real.sin) (fun _ => Real.contDiff_sin)
    fun _ => Real.sin_periodic)] with t ht h
  obtain ⟨e⟩ := ht _ h.system h.crosses fun i => by
    rw [hG.range_bandCurve]
    simp [FloerAnalysis.Isotopy.wave]
  exact hasGenericModule_iff_of_diagramEquiv e

end FurtherProofs.BorderedGlue

end
