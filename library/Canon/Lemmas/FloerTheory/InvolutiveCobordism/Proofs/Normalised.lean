/-
An absolute grading with degree zero in genus zero, and the minus gradings it gives.
-/
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.HeegaardFloer.TorsionChernClass
import Canon.Lemmas.Supplements.HeegaardFloer.ManifoldDegrees

/-!
# Degrees in genus zero

The conditions on an absolute grading leave the degrees of the diagrams of genus zero free.
Setting them to zero gives an absolute grading that grades the minus complex at every vertex of a
`Spin^c` structure with torsion first Chern class.

## Main results

* `FloerTheory.InvolutiveCobordism.isAbsoluteGrading_normalised`: it is an absolute grading.
* `FloerTheory.InvolutiveCobordism.exists_isMinusGrading_normalised`: it grades `CF⁻`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InvolutiveCobordism

/-- The degrees `deg`, put to zero in genus zero. -/
def normalised (deg : DegreeFamily) : DegreeFamily :=
  fun _ _ _ _ _ _ _ D x => if D.genus = 0 then 0 else deg D x

/-- Degrees put to zero in genus zero still form an absolute grading. -/
theorem isAbsoluteGrading_normalised {deg : DegreeFamily} (h : IsAbsoluteGrading deg) :
    IsAbsoluteGrading (normalised deg) := by
  have hpos : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o), 0 < D.genus →
      ∀ x, normalised deg D x = deg D x := fun D hD x => if_neg hD.ne'
  have hlift : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
      (s : Manifold.VectorFieldClass (𝓡 3) Y) (M : D.Generator → ℤ) (a : ℚ), 0 < D.genus →
      (IsLiftedGrading (normalised deg) D s M a ↔ IsLiftedGrading deg D s M a) :=
    fun D s M a hD => ⟨fun h => ⟨h.1, fun x hx => (hpos D hD x).symm.trans (h.2 x hx), h.3⟩,
      fun h => ⟨h.1, fun x hx => (hpos D hD x).trans (h.2 x hx), h.3⟩⟩
  have hplus : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
      {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
      (s : Manifold.VectorFieldClass (𝓡 3) Y) (J : D.StructurePath) (q : ℚ) v, 0 < D.genus →
      (HasPlusDegree (normalised deg) D s J q v ↔ HasPlusDegree deg D s J q v) :=
    fun D s J q v hD => exists_congr fun M => exists_congr fun a => exists_congr fun k =>
      ⟨fun ⟨hM, hk⟩ => ⟨(hlift D s M a hD).1 hM, hk⟩, fun ⟨hM, hk⟩ => ⟨(hlift D s M a hD).2 hM, hk⟩⟩
  refine Supplements.isAbsoluteGrading_of_hasInvariantDegrees ?_ ?_ ?_ ⟨?_, ?_⟩
  · intro Y _ _ _ _ _ o D s hD ht
    obtain ⟨M, a, hM⟩ := h.lifts D s hD ht
    exact ⟨M, a, (hlift D s M a hD).2 hM⟩
  · intro Y _ _ _ _ _ _ Y' _ _ _ _ _ _ o o' Φ s s' D D' hΦ hs ht hD hD' ha ha'
    exact AnalyticDiagram.holdsForGenericPath_mono (h.invariant Φ s s' D D' hΦ hs ht hD hD' ha ha')
      fun J hJ => AnalyticDiagram.holdsForGenericPath_mono hJ fun J' ⟨e, he⟩ =>
        ⟨e, fun q v => ((hplus D s J q v hD).trans (he q v)).trans (hplus D' s' J' q _ hD').symm⟩
  · intro o D s hD ha
    refine AnalyticDiagram.holdsForGenericPath_mono (h.sphere D s hD ha) fun J hJ => ?_
    unfold HasPlusBottomZero at hJ ⊢
    convert hJ using 1
    ext q
    exact exists_congr fun v => and_congr_right fun _ => hplus D s J q v hD
  · intro Y _ _ _ _ _ Y' _ _ _ _ _ o o' D D' s s' e hg c n x y θ p ψ r F ht ht' hx hy hD hh hc hp
      htr hθ hF hr
    rw [hpos D hD, hpos D' (by omega)]
    exact h.cobordisms.1 D D' s s' e hg c n x y θ p ψ r F ht ht' hx hy hD hh hc hp htr hθ hF hr
  · intro Y _ _ _ _ _ Y' _ _ _ _ _ o o' D D' s s' f a b x x₁ x₂ θ₁ θ₂ ht ht' hD hsum hx hx₁ hx₂
      hne hθ h₁ h₂
    have hD' : 0 < D'.genus := by rw [hsum.1]; omega
    rw [hpos D' hD', hpos D' hD', hpos D hD]
    exact h.cobordisms.2 D D' s s' f a b x x₁ x₂ θ₁ θ₂ ht ht' hD hsum hx hx₁ hx₂ hne hθ h₁ h₂

/-- **The normalised family grades the minus complexes** at all vertices of torsion structures. -/
theorem exists_isMinusGrading_normalised {deg : DegreeFamily} (h : IsAbsoluteGrading deg)
    {X : BasedThreeManifold} {s : X.SpinClass} (ht : HasTorsionChernClass X.orientation s)
    (n : FloerVertex X Flavour.minus s) : ∃ gr c, n.IsMinusGrading (normalised deg) gr c := by
  have hdeg := isAbsoluteGrading_normalised h
  rcases Nat.eq_zero_or_pos n.diagram.genus with hg | hg
  · have hM : IsLiftedGrading (normalised deg) n.diagram s (fun _ => 0) 0 :=
      ⟨isRelativeGrading_of_genus_eq_zero hg _ _, fun x _ => by simp [normalised, hg], ht⟩
    exact ⟨_, _, hM.isMinusGrading rfl ht hdeg fun _ x _ => if_pos hg⟩
  · obtain ⟨M, a, hM⟩ := hdeg.lifts n.diagram s hg ht
    exact ⟨_, _, hM.isMinusGrading rfl ht hdeg fun h0 => absurd h0 hg.ne'⟩

end FloerTheory.InvolutiveCobordism
