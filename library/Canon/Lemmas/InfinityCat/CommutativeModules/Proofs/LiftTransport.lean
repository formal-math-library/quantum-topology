import Canon.Bridge.Proofs.InfinityCat.NerveCone.CofinalChange
import Canon.Lemmas.InfinityCat.CommutativeModules.AdmissibleExistence
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftCones
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.KanExtension.RightUnique

/-!
# Transports of modules exist

Let `q` be a symmetric monoidal infinity-category compatible with colimits of simplicial
objects.  Two admissible maps with the same semi-inert part are right Kan extensions of it, so
they are joined by a homotopy with invertible components.  A family on the initial part that
carries inert arrows at one position to coCartesian edges extends to an admissible one on the
labelled maps there, and the stars over an outside object are cofinal among those over it.  So
every such family extends to a transport (Lurie, *Higher algebra*, proof of Theorem 3.4.4.3).

## Main results

* `InfinityCat.LabelledSemiInert.exists_homotopy_of_isAdmissible`
* `InfinityCat.LabelledSemiInert.exists_isTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.LabelledSemiInert

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- Admissible maps with the same semi-inert part are joined by coCartesian edges. -/
theorem exists_homotopy_of_isAdmissible [IsSymmetricMonoidal q] {n : ℕ}
    {σ : ComposableArrows FinPtd.{u} n}
    {F F' : nerve (LabelledSemiInert σ) ⟶ C} (hF : IsAdmissible q F) (hF' : IsAdmissible q F')
    (h : nerveMap (ofSemiInert σ) ≫ F = nerveMap (ofSemiInert σ) ≫ F') :
    ∃ H : Δ[1] ⊗ nerve (LabelledSemiInert σ) ⟶ C, atEnd 0 H = F ∧ atEnd 1 H = F' ∧
      ∀ a, IsCoCartesianEdge q (component H a) := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨H, h₀, h₁, -, hH⟩ := KanExtension.exists_invertible_homotopy (P := IsPure) hF.1 hF'.1
    (isRightKanExtension_isPure hF) (isRightKanExtension_isPure hF') fun d x hx ↦ by
      rw [← comp_forget_ofSemiInert (x : ComposableArrows (LabelledSemiInert σ) d.unop.len) hx]
      exact congrArg (fun φ ↦ φ.app d
        ((x : ComposableArrows (LabelledSemiInert σ) d.unop.len) ⋙ forget σ)) h
  exact ⟨H, h₀, h₁, fun a ↦
    have : InnerFibration (show C ⟶ nerve FinPtd.{u} from q) :=
      (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
    isCoCartesianEdge_of_invStruct (show C ⟶ nerve FinPtd.{u} from q) (hH a)⟩

variable [hsm : IsSymmetricMonoidal q]

/-- **Transports exist.** -/
theorem exists_isTransport
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    {σ : ComposableArrows FinPtd.{u} 1}
    (H : nerve (SemiInertOver.InitialPart σ) ⟶ C)
    (hHq : H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ)
    (hH : ∀ (a b : SemiInertOver.InitialPart σ) (g : a ⟶ b),
      SemiInertOver.lev a.obj = SemiInertOver.lev b.obj → FinPtd.IsInert g.hom.hom.right →
        IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) :
    ∃ G : nerve (SemiInertOver σ) ⟶ C, SemiInertOver.IsInertPreserving σ q G ∧
      IsTransport q G ∧ nerveMap (ObjectProperty.ι _) ≫ G = H := by
  have := hsm.isCoCartesianFibration.1
  obtain ⟨F₀, hF₀q, hF₀, rfl⟩ := exists_initialExtension H hHq hH
  exact exists_isTransport_of_cones hsm.isCoCartesianFibration F₀ hF₀q hF₀
    (fun b hb ↦ exists_isColimitOver_below hq hb F₀ hF₀q)
    (fun F b hb _ h ↦ (NerveCone.isColimitOver_restrictIndex_iff
      (isCofinal_nerveMap_starBar (lev_eq_one hb) fun hn ↦ hb (Or.inr hn))
      hsm.isCoCartesianFibration (nerveMap (KanExtension.cone IsInitialPart
        (ComposableArrows.mk₀ b)) ≫ F)).2 h)
    (NerveCone.isColimitOver_const_of_isCompatible hq)
    (fun F F' hF hF' h ↦ exists_homotopy_of_isAdmissible hF hF' h)

end InfinityCat.LabelledSemiInert
