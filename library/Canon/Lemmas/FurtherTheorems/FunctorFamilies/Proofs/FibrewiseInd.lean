import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.IndExtension.Extension
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.CoCartesian

/-!
# Functors on a fibrewise Ind-completion

Let `i` exhibit a family `q` over `S` as the fibrewise Ind-completion of a family `p` of essentially
small infinity-categories.  Restriction along `i` is an equivalence from the functors on `q` that
invert coCartesian edges and preserve filtered colimits on the fibres to the functors on `p` that
invert coCartesian edges.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.10.

## Main results

* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_pre_of_isIndCompletion`: over a point.
* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_pre_of_isFibrewiseIndCompletion`
-/

universe w u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

/-- A map out of a full part that is an equivalence restricts to one with all objects. -/
theorem isEquivalenceBetween_univ {A B : SSet.{u}} [Quasicategory B] {F : A ⟶ B}
    {P : Set (A _⦋0⦌)} (h : IsEquivalence ((InfinityCat.fullSubcomplex A P).ι ≫ F)) :
    IsEquivalenceBetween F P Set.univ := by
  let G : (InfinityCat.fullSubcomplex A P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex B Set.univ : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex A P).ι ≫ F)
      (range_le_fullSubcomplex _ fun _ => trivial)
  have hG : G ≫ (InfinityCat.fullSubcomplex B Set.univ).ι =
      (InfinityCat.fullSubcomplex A P).ι ≫ F := Subcomplex.lift_ι _ _
  have : IsIso (InfinityCat.fullSubcomplex B Set.univ).ι :=
    ⟨Subcomplex.lift (𝟙 B) (range_le_fullSubcomplex _ fun _ => trivial),
      (cancel_mono (InfinityCat.fullSubcomplex B Set.univ).ι).1 (by
        rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]),
      Subcomplex.lift_ι _ _⟩
  exact ⟨G, hG, (isEquivalence_of_isIso (InfinityCat.fullSubcomplex B Set.univ).ι).of_comp_right
    (hG ▸ h)⟩

section IndCompletion

variable {C D E : SSet.{w + 1}} {j : C ⟶ D} [Quasicategory E]

/-- **The universal property of an Ind-completion**, for an essentially small source. -/
theorem isEquivalenceBetween_pre_of_isIndCompletion (hj : IsIndCompletion.{w} j)
    {C₀ : SSet.{w + 1}} (hC₀ : ∀ n, Small.{w} (C₀.obj n)) {e : C₀ ⟶ C} (he : IsEquivalence e)
    (hE : HasFilteredColimits.{w} E) :
    IsEquivalenceBetween ((pre j).app E)
      {G | InfinityCat.PreservesFilteredColimits.{w} (homOfVertex G)} Set.univ := by
  have := hj.choose
  have := hj.choose_spec.choose
  have := he.1
  refine isEquivalenceBetween_univ ?_
  have h := (hj.equivalence_comp he).isEquivalence_restriction hE
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc] at h
  exact (CatTransfer.isEquivalence_pre he E).of_comp_right h

variable {S X Y : SSet.{w + 1}} {p : X ⟶ S} {q : Y ⟶ S} {i : X ⟶ Y}

/-- **Functors on a fibrewise Ind-completion.**  Restriction is an equivalence from the functors
that invert coCartesian edges and preserve filtered colimits on the fibres. -/
theorem isEquivalenceBetween_pre_of_isFibrewiseIndCompletion [Quasicategory S]
    (hi : IsFibrewiseIndCompletion.{w} p q i)
    (hs : ∀ s, ∃ (C₀ : SSet.{w + 1}) (e : C₀ ⟶ (fibre p s : SSet.{w + 1})),
      (∀ n, Small.{w} (C₀.obj n)) ∧ IsEquivalence e) (hE : HasFilteredColimits.{w} E) :
    IsEquivalenceBetween ((pre i).app E) (functorsWithin q {x | IsCoCartesianEdge q x} fun _ =>
        {G | InfinityCat.PreservesFilteredColimits.{w} (homOfVertex G)})
      (invertingFunctors {x | IsCoCartesianEdge p x} E) := by
  obtain ⟨hp, hq, hc, ⟨h, hind⟩, hpres⟩ := hi
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  have key := isEquivalenceBetween_pre_of_coCartesian (E := E)
    (P := fun _ => {G | InfinityCat.PreservesFilteredColimits.{w} (homOfVertex G)})
    (Q := fun _ => Set.univ) h hq hp hc (fun a b f F hF G hG G' e => ?_)
    (fun _ _ _ _ _ _ _ _ _ => trivial) fun s => ?_
  · convert key using 1
    exact Set.ext fun G => (and_iff_left fun _ => trivial).symm
  · have : Quasicategory (fibre q a : SSet.{w + 1}) := quasicategory_fibre q a
    have : Quasicategory (fibre q b : SSet.{w + 1}) := quasicategory_fibre q b
    exact ((hpres a b f F hF).comp_preserves hG).of_areNaturallyEquivalent e.symm
  · obtain ⟨C₀, e, hC₀, he⟩ := hs s
    exact isEquivalenceBetween_pre_of_isIndCompletion (hind s) hC₀ he hE

end IndCompletion

end FurtherTheorems.FunctorFamilies
