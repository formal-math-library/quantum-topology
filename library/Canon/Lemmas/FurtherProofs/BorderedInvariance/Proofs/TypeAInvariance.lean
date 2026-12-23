/-
Invariance of the type A module of a bordered manifold.
-/
import Canon.Lemmas.FurtherProofs.BorderedGlue.Exit
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.FingerInvariance
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.MiddleAngles
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NearModules
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Proofs.NiceIsotopy
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Stabilised
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.Moves

/-!
# Invariance of the type A module

The type A modules of a provincially admissible diagram with small charts at the puncture are
equivalent to one module: this holds for nice diagrams, where the curves are counted by domains, and
an isotopy of the β-circles leads to such a diagram.  The module does not change under isotopies,
stabilisations and slides, and these join the diagrams of one bordered manifold.

## Main results

* `FurtherProofs.BorderedInvariance.typeAInvariant`: invariance of the type A module.
-/

open scoped Manifold ContDiff Topology
open Set BorderedFloer BorderedFloer.AnalyticBorderedDiagram BorderedFloer.PointedMatchedCircle
  FloerTheory.BorderedMoves FloerTheory.BorderedSides FurtherProofs.BorderedGlue

noncomputable section

namespace FurtherProofs.BorderedInvariance

universe u

variable {k : ℕ} {Z : PointedMatchedCircle k} {S T : AnalyticBorderedDiagram Z}
  {L : AnalyticBorderedDiagram Z.reverse} [NeZero L.genus]

/-- **Isotopies of the β-circles** keep the module near the puncture. -/
theorem HaveNearModule.of_isBetaIsotopy (h : HaveNearModule S S) (hL : L.IsAdmissible)
    (hS : S.IsProvinciallyAdmissible) (hT : T.IsProvinciallyAdmissible) (hst : IsBetaIsotopy S T) :
    HaveNearModule S T := by
  obtain ⟨M, hM, -⟩ := h
  exact ⟨M, hM, hM.of_isBetaIsotopy hL isRangeInvariant_hasGenericModule
    isTranslateInvariant_hasGenericModule (isFingerInvariant L) hS hT hst⟩

section Moves

variable (hself : ∀ S : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible → HaveNearModule S S)
include hself

omit [NeZero L.genus] in
/-- **Stabilisations** keep the module near the puncture. -/
theorem haveNearModule_of_baseStabilisation (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (e : BaseStabilisation (shrunk S) T) :
    HaveNearModule S T := by
  obtain ⟨M, hM, -⟩ := hself S hS
  obtain ⟨M', hM', -⟩ := hself T hT
  have h := hM.of_match (surfaceMatchOfSelf half_mem_Ioc (crosses_shrink S))
    ⟨Equiv.refl _, fun _ => image_id _⟩ ⟨Equiv.refl _, fun _ => image_id _⟩ fun _ => image_id _
  refine ⟨M', hM.mono fun _ h' => h'.congr ?_, hM'⟩
  exact HasGenericModule.isHomotopyEquivalent_of_baseStabilisation h.hasGenericModule
    hM'.hasGenericModule (FloerTheory.Bordered.holdsForGenericStructure_typeA _
      (isProvinciallyAdmissible_shrunk S hS)) e

/-- **Chains of stabilisations** keep the module near the puncture. -/
theorem haveNearModule_of_baseStabilisations (hS : S.IsProvinciallyAdmissible)
    (h : Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) S T) :
    HaveNearModule S T := by
  suffices T.IsProvinciallyAdmissible ∧ HaveNearModule S T from this.2
  induction h with
  | refl => exact ⟨hS, hself S hS⟩
  | @tail A B _ hAB ih =>
    obtain ⟨e⟩ := hAB
    have hB := isProvinciallyAdmissible_of_baseStabilisation e
      (isProvinciallyAdmissible_shrunk A ih.1)
    exact ⟨hB, ih.2.trans ih.1 (haveNearModule_of_baseStabilisation hself ih.1 hB e)⟩

variable (hslides : ∀ S T : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible →
  T.IsProvinciallyAdmissible → IsBetaSlide S T ∨ IsAlphaSlide S T ∨ IsArcSlide S T →
    HaveNearModule S T)
include hslides

/-- **Moves that keep the surface** keep the module near the puncture. -/
theorem haveNearModule_of_isSurfaceStep (hL : L.IsAdmissible) (hS : S.IsProvinciallyAdmissible)
    (hT : T.IsProvinciallyAdmissible) (h : IsSurfaceStep S T) : HaveNearModule S T := by
  rcases h with h | h | h
  · exact (hself S hS).of_isBetaIsotopy hL hS hT h
  · exact (hself S hS).of_isBetaIsotopy hL hS hT (isBetaIsotopy_of_isAlphaIsotopy h)
  · exact hslides S T hS hT h

/-- **Chains of moves that keep the surface** keep the module near the puncture. -/
theorem haveNearModule_of_isJoinedOnSurface (hL : L.IsAdmissible) (hS : S.IsProvinciallyAdmissible)
    (h : IsJoinedOnSurface S T) : HaveNearModule S T := by
  suffices T.IsProvinciallyAdmissible ∧ HaveNearModule S T from this.2
  induction h with
  | refl => exact ⟨hS, hself S hS⟩
  | tail _ hst ih =>
    refine ⟨hst.1, ih.2.trans ih.1 ?_⟩
    rcases hst.2 with h | h
    · exact haveNearModule_of_isSurfaceStep hself hslides hL ih.1 hst.1 h
    · exact (haveNearModule_of_isSurfaceStep hself hslides hL hst.1 ih.1 h).symm

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- **Invariance of the type A module** from modules near the punctures, slides and diagrams with
the middle angles. -/
theorem typeAInvariant_of_haveNearModule (hL : L.IsAdmissible)
    (hmiddle : ∀ S : AnalyticBorderedDiagram Z, S.Represents o φ → S.IsProvinciallyAdmissible →
      ∃ N : AnalyticBorderedDiagram Z, N.Represents o φ ∧ N.IsProvinciallyAdmissible ∧
        (∀ q, N.angle q = -midAngle q) ∧ HaveNearModule S N) : TypeAInvariant o φ := by
  intro S T hS hpS hT hpT
  obtain ⟨A, hA, hpA, haA, hSA⟩ := hmiddle S hS hpS
  obtain ⟨B, hB, hpB, haB, hTB⟩ := hmiddle T hT hpT
  obtain ⟨K, K', hK, hK', hpK, hpK', hj⟩ := exists_moves hA hB haA haB hpA hpB
  refine HaveNearModule.holdsForGenericStructure (hSA.trans hpA ?_)
  exact ((haveNearModule_of_baseStabilisations hself hpA hK).trans hpK
    ((haveNearModule_of_isJoinedOnSurface hself hslides hL hpK hj).trans hpK'
      (haveNearModule_of_baseStabilisations hself hpB hK').symm)).trans hpB hTB.symm

end Moves

variable [NeZero k]

/-- **A provincially admissible diagram has a module near the puncture.** -/
theorem haveNearModule_self (hL : L.IsAdmissible) (hS : S.IsProvinciallyAdmissible) :
    HaveNearModule S S := by
  obtain ⟨N, hNS, hN, hn⟩ :=
    BorderedNice.exists_isBetaIsotopy_isNiceBordered (Nat.pos_of_neZero k) L S
  obtain ⟨M, -, hM⟩ :=
    (HaveNearModule.of_isNiceBordered L hn hN (.refl N)).of_isBetaIsotopy hL hN hS hNS
  exact ⟨M, hM, hM⟩

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- **Invariance of the type A module** of a manifold whose boundary is not a sphere. -/
theorem typeAInvariant (hslides : ∀ S T : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible →
    T.IsProvinciallyAdmissible → IsBetaSlide S T ∨ IsAlphaSlide S T ∨ IsArcSlide S T →
      HaveNearModule S T) (h : IsBorderedManifold Z o φ) : TypeAInvariant o φ := by
  obtain ⟨c, hc⟩ := Gluing.conj_homeomorph Z
  obtain ⟨L, -, hL⟩ := (BorderedNice.isBorderedManifold_neg h hc).exists_isAdmissible_represents
  have : NeZero L.genus := ⟨(Nat.add_pos_left (Nat.pos_of_neZero k) _).ne'⟩
  have hself : ∀ S : AnalyticBorderedDiagram Z, S.IsProvinciallyAdmissible → HaveNearModule S S :=
    fun S hS => haveNearModule_self hL hS
  refine typeAInvariant_of_haveNearModule hself hslides hL fun S hS hpS => ?_
  -- a nice diagram with the middle angles
  obtain ⟨γ, b, hb, ha, hn⟩ := BorderedNice.exists_isFreeSystem L S (Nat.pos_of_neZero k)
  have hp : hb.bordered.IsProvinciallyAdmissible := fun n hn' _ => ha n hn'
  obtain ⟨N, haN, ⟨e⟩, hpN, hN⟩ := exists_middleAngles hb.bordered
  exact ⟨N, hN _ _ _ (BorderedNice.represents_bordered hb hS), hpN hp, haN,
    ((hself S hpS).of_isBetaIsotopy hL hpS hp (BorderedNice.isBetaIsotopy_bordered hb)).trans hp
      (.of_isNiceBordered L hn hp e)⟩

end FurtherProofs.BorderedInvariance

end
