import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Cylinder
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Extension
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.OperadicMap
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredObject

/-!
# Left-tensored infinity-categories over `N(Δᵒᵖ)` come from the operad of left modules

An infinity-category left tensored over a monoidal one is given by a map `r : M ⟶ A` over `N(Δᵒᵖ)`,
or by a coCartesian fibration over the operad `LM^⊗` of left modules.  The second form gives the
first by restriction, and up to equivalence every left-tensored infinity-category over `N(Δᵒᵖ)`
arises in this way (compare Lurie, *Higher algebra*, Proposition 4.2.2.9).

## Main results

* `InfinityCat.LeftModuleApproximation.exists_isLeftTensored_of_hasSegalFibres`
* `InfinityCat.isLeftTensored_iff_exists_operadicTensored`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.DetectedFunctors (isFibered_comma_fst)
open Supplements.LeftActions (isLeftTensored_of_isEquivalenceOver)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat

/-- An isomorphism of the base reflects equivalences over it. -/
theorem isEquivalenceOver_of_comp_iso {X Y S S' : SSet.{u}} {p : X ⟶ S} {r : Y ⟶ S} (b : S ≅ S')
    [InnerFibration p] [InnerFibration r] {F : X ⟶ Y}
    (h : IsEquivalenceOver (p ≫ b.hom) (r ≫ b.hom) F) : IsEquivalenceOver p r F := by
  obtain ⟨hF, G, hG, h₁, h₂⟩ := h
  obtain ⟨H, hH₀, hH₁, hH, hHi⟩ := h₁.exists_invertibleTransformation
  obtain ⟨H', hH₀', hH₁', hH', hHi'⟩ := h₂.exists_invertibleTransformation
  exact ⟨(cancel_mono b.hom).1 (by simpa using hF), G, (cancel_mono b.hom).1 (by simpa using hG),
    areNaturallyEquivalentOver_of_transformation H hH₀ hH₁
      ((cancel_mono b.hom).1 (by simpa using hH)) hHi,
    areNaturallyEquivalentOver_of_transformation H' hH₀' hH₁'
      ((cancel_mono b.hom).1 (by simpa using hH')) hHi'⟩

namespace LeftModuleApproximation

/-- A coCartesian fibration over the cylinder with the Segal condition is the restriction of an
infinity-category left tensored over `LM^⊗`. -/
theorem exists_isLeftTensored_of_hasSegalFibres {E : SSet.{u}} {P : E ⟶ NDelta.{u} 1 ⊗ Δ[1]}
    (hP : IsCoCartesianFibration P) (hS : HasSegalFibres (P ≫ cylinderIso.hom)) :
    ∃ (N : SSet.{u}) (q : N ⟶ lmNerve.{u}), SSet.IsLeftTensored q ∧
      ∃ e, IsEquivalenceOver
        (pullback.snd (q ≫ lmNerveIso.hom) (cylinderIso.{u}.hom ≫ nerveMap lmGamma)) P e := by
  have hP' := BaseIso.isCoCartesianFibration P cylinderIso hP
  refine ⟨_, _, isLeftTensored_fibredSections hP' hS, ?_⟩
  let W := fibredSectionsProj (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma)
    (valuesOver lmGamma (P ≫ cylinderIso.hom))
  have sq := IsPullback.of_hasPullback ((W ≫ lmNerveIso.inv) ≫ lmNerveIso.hom)
    (cylinderIso.{u}.hom ≫ nerveMap lmGamma)
  have sq' := sq.of_iso (Iso.refl _) (Iso.refl _) cylinderIso (Iso.refl _)
    (snd' := pullback.snd _ _ ≫ cylinderIso.hom) (f' := W) (g' := nerveMap lmGamma)
    (Category.comp_id _) (by simp) (by simp) (by simp)
  obtain ⟨F, hF⟩ := exists_isEquivalenceOver_of_isPullback hP' hS sq'
  have : (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma).IsFibered := isFibered_comma_fst lmGamma
  have hW : IsCoCartesianFibration W := isCoCartesianFibration_fibredSections (hP'.of_isPullback
    (IsPullback.of_hasPullback _ _))
  have := hP.1
  have := ((BaseIso.isCoCartesianFibration _ lmNerveIso
    (BaseIso.isCoCartesianFibration _ lmNerveIso.symm hW)).of_isPullback sq).1
  exact ⟨F, isEquivalenceOver_of_comp_iso cylinderIso hF⟩

end LeftModuleApproximation

open LeftModuleApproximation

/-- **Left-tensored infinity-categories over `N(Δᵒᵖ)` and over the operad `LM^⊗`.**  An isofibration
`r : M ⟶ A` over `N(Δᵒᵖ)` is an infinity-category left tensored over a monoidal one exactly if, up
to equivalence over `N(Δᵒᵖ)`, it is the map `N^⊛ ⟶ C^⊛` of an infinity-category `N` left tensored
over `LM^⊗`. -/
theorem isLeftTensored_iff_exists_operadicTensored {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} : IsLeftTensored p r ↔ IsIsofibration r ∧
      ∃ (N : SSet.{u}) (q : N ⟶ lmNerve.{u}), SSet.IsLeftTensored q ∧
        ∃ a b, IsEquivalenceOver (operadicTensored q ≫ operadicMonoidal q) (r ≫ p) a ∧
          IsEquivalenceOver (operadicMonoidal q) p b ∧
            AreNaturallyEquivalentOver p (a ≫ r) (operadicTensored q ≫ b) := by
  refine ⟨fun h => ⟨h.isIsofibration, ?_⟩, fun ⟨hr, N, q, hq, a, b, ha, hb, hab⟩ =>
    isLeftTensored_of_isEquivalenceOver (isLeftTensored_operadicTensored hq) hb ha hab hr⟩
  obtain ⟨-, E, P, hP, hPr, hT, hs⟩ := isLeftTensored_iff_exists_coCartesianFibration.1 h
  obtain ⟨N, q, hq, e, he⟩ :=
    exists_isLeftTensored_of_hasSegalFibres hP (hasSegalFibres_cylinder hP hT hs)
  have hq' : IsCoCartesianFibration q := (ComplementaryLemmas.isCocartesianFibration_iff _).1 hq.1
  have hPq := (BaseIso.isCoCartesianFibration q lmNerveIso hq').of_isPullback
    (IsPullback.of_hasPullback (q ≫ lmNerveIso.hom) (cylinderIso.{u}.hom ≫ nerveMap lmGamma))
  have := quasicategory_nDelta_one.{u}
  exact ⟨N, q, hq, ((isAssociatedMap_operadicTensored hq').iff_exists_isEquivalenceOver hPq).1
    (hPr.of_isEquivalenceOver he hPq)⟩

end InfinityCat
