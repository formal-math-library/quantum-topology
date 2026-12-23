/-
Stages at the sides of a knot are joined through stages with a given property.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Assembly
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotJoined
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StagesAtKnot

/-!
# Stages of a manifold are connected

Any two sides of a knot are joined by moves keeping it and bends off it, and a property of
stages which has partners and follows carrying and bends spreads along them: two stages with the
property placed for the knot are joined through stages with it.  With the knot a small unknot
this is Proposition 7.2 of Ozsváth and Szabó with the places of the diagrams remembered.

## Main results

* `FloerAnalysis.MOV.Stage.IsInvariant.areJoined`: stages at two sides of a knot are joined.
* `FloerAnalysis.MOV.Stage.isInvariant_isAdmissible`: admissibility is such a property.
-/

noncomputable section

open Set Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {K : Circle → M.carrier} {U U' : Set M.carrier}
  {P : Stage M → Prop} {A B : Stage M}

/-- **Stages with the property at two sides of a knot are joined through stages with it**, by
moves which keep the knot. -/
theorem IsInvariant.areJoined [ConnectedSpace M.carrier] (hP : IsInvariant P)
    (hK : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ K) (hU : IsKnotSide K U)
    (hU' : IsKnotSide K U') (hA : A.IsAtKnot K U) (hB : B.IsAtKnot K U') (hPA : P A)
    (hPB : P B) : AreJoinedBy (IsStepKeeping (range K)) P A B := by
  let Placed : {U : Set M.carrier // IsKnotSide K U} → {X : Stage M // P X} → Prop :=
    fun a x => ∃ Y, P Y ∧ Y.IsAtKnot K a.1 ∧ AreJoinedBy (IsStepKeeping (range K)) P x.1 Y
  refine rel_of_eqvGen (P := Placed)
    (J := fun x y : {X : Stage M // P X} => AreJoinedBy (IsStepKeeping (range K)) P x.1 y.1)
    ⟨fun x => .refl x.2, fun h => h.symm fun _ _ => IsStepKeeping.symm, fun h h' => h.trans h'⟩ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
    (eqvGen_isSideStep hK ⟨U, hU⟩ ⟨U', hU'⟩) ⟨A, hPA⟩ ⟨B, hPB⟩ ⟨A, hPA, hA, .refl hPA⟩
    ⟨B, hPB, hB, .refl hPB⟩
  · rintro a x y ⟨X, hX, hXa, hx⟩ ⟨Y, hY, hYa, hy⟩
    exact hx.trans ((hP.areJoined_of_isKnotSide_same hasJoinedSystems hK.isEmbedding a.2 hXa hYa
      hX hY).trans (hy.symm fun _ _ => IsStepKeeping.symm))
  · rintro a b x hm ⟨X, hX, hXa, hx⟩
    obtain ⟨Y, hY, hYb, hj⟩ := hP.exists_moved hK.isEmbedding hXa hX hm
    exact ⟨Y, hY, hYb, hx.trans hj⟩
  · rintro a b hb ⟨x, X, hX, hXa, -⟩
    obtain ⟨Y, hY, hYb, hj⟩ := hP.exists_bent hK a.2 hb hXa hX
    exact ⟨⟨X, hX⟩, ⟨Y, hY⟩, ⟨X, hX, hXa, .refl hX⟩, ⟨Y, hY, hYb, .refl hY⟩, hj⟩
  · intro a
    obtain ⟨V, hV⟩ := a.2.exists_bendOff hK.isEmbedding.continuous
    exact ⟨⟨V, a.2.of_isBendOff hK hV⟩, hV⟩
  · intro a b hb
    obtain ⟨Y, hY, hYb⟩ := hP.exists_atKnot_of_isBendOff hK a.2 hb
    exact ⟨⟨Y, hY⟩, Y, hY, hYb, .refl hY⟩
  · intro a b a' hb hm
    obtain ⟨V, hV, hV'⟩ := hb.follow hm
    exact ⟨⟨V, a'.2.of_isBendOff hK hV⟩, hV, hV'⟩
  · intro a b₁ b₂ hb₁ hb₂
    obtain ⟨V, W, hV, hW₁, hW⟩ := a.2.exists_common hK.isEmbedding.continuous hb₁ hb₂
    exact ⟨⟨V, b₂.2.of_isFlowMovableKeeping hV⟩, ⟨W, b₁.2.of_isBendOff hK hW₁⟩, hV, hW₁, hW⟩

/-- Carrying keeps admissibility. -/
theorem IsCarried.isAdmissible (h : IsCarried A B) (hA : A.diagram.IsAdmissible) :
    B.diagram.IsAdmissible := by
  obtain ⟨-, φ, -, ⟨-, hl, hu, hw⟩, -⟩ := h
  have h' := Manifold3.IsAdmissibleDiagram.image φ.toHomeomorph.isEmbedding hA
  have hc : ∀ {n : ℕ} (γ : Fin n → Circle → B.diagram.Surface),
      Manifold3.circleSet γ = ⋃₀ range (range ∘ γ) :=
    fun γ => (sUnion_range _).symm
  rw [image_univ, Diffeomorph.coe_toHomeomorph, show range φ = univ from φ.surjective.range_eq,
    hw] at h'
  have el : Manifold3.circleSet (fun i => φ ∘ A.diagram.lower i) =
      Manifold3.circleSet B.diagram.lower := by
    rw [hc, hc, ← hl]
    rfl
  have eu : Manifold3.circleSet (fun i => φ ∘ A.diagram.upper i) =
      Manifold3.circleSet B.diagram.upper := by
    rw [hc, hc, ← hu]
    rfl
  simpa only [PointedDiagram.IsAdmissible, Manifold3.IsAdmissibleDiagram, el, eu] using h'

/-- **Admissibility has partners and follows carrying and bends.** -/
theorem isInvariant_isAdmissible :
    IsInvariant fun X : Stage M => X.diagram.IsAdmissible where
  partners := hasPartners_isAdmissible
  carried := fun h hA => h.isAdmissible hA
  bend := fun ⟨_, q, _, _, _, _, _, _, _, hs, _⟩ hA =>
    ((PointedDiagram.isStabilisation_iff _ _ _ _).2 ⟨q, hs⟩).isAdmissible hA

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

end
