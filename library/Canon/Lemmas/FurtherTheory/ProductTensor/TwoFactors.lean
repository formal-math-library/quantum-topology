import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.PairedColimits
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Small colimits and products of two infinity-categories

Colimits in a product of two infinity-categories are taken in each factor.  So a functor to the
product preserves colimits if its components do, and the projections preserve them.

## Main results

* `FurtherTheory.preservesSmallColimits_lift`, `FurtherTheory.preservesSmallColimits_of_lift`
* `FurtherTheory.preservesSmallColimits_fst_snd`: the projections.
* `FurtherTheory.isBalancedCocontinuous_lift`: pairs of balanced functors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {X Y Z : SSet.{u}} [Quasicategory Y] [Quasicategory Z]

/-- A functor to a product preserves small colimits if its components do. -/
theorem preservesSmallColimits_lift [Quasicategory X] {f : X ⟶ Y} {g : X ⟶ Z}
    (hf : SSet.PreservesSmallColimits.{w} f) (hg : SSet.PreservesSmallColimits.{w} g) :
    SSet.PreservesSmallColimits.{w} (lift f g) := by
  have := quasicategory_tensorObj Y Z
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh => ?_
  rw [comp_lift]
  exact FoundationalLemmas.isColimitCocone_lift ((preservesSmallColimits_iff f).1 hf K hK h x hh)
    ((preservesSmallColimits_iff g).1 hg K hK h x hh)

/-- A functor preserves small colimits if its composites with two functors do that are jointly an
equivalence onto a product. -/
theorem preservesSmallColimits_of_lift {W : SSet.{u}} [Quasicategory W] {G : W ⟶ X} {F : X ⟶ Y}
    {F' : X ⟶ Z} (h : InfinityCat.IsEquivalence (lift F F'))
    (hF : SSet.PreservesSmallColimits.{w} (G ≫ F))
    (hF' : SSet.PreservesSmallColimits.{w} (G ≫ F')) : SSet.PreservesSmallColimits.{w} G := by
  have := h.1
  have := h.2.1
  have hG := preservesSmallColimits_lift hF hF'
  refine (preservesSmallColimits_iff _).2 fun K hK a x ha =>
    (h.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const G ha.1)).1 ?_
  have := (preservesSmallColimits_iff _).1 hG K hK a x ha
  rwa [← comp_lift, ← Category.assoc] at this

variable (hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Y)
  (hZ : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z)

include hY hZ

/-- The projections of a product of two infinity-categories with small colimits preserve them. -/
theorem preservesSmallColimits_fst_snd :
    SSet.PreservesSmallColimits.{w} (fst Y Z) ∧ SSet.PreservesSmallColimits.{w} (snd Y Z) := by
  have := quasicategory_tensorObj Y Z
  constructor <;> refine (preservesSmallColimits_iff _).2 fun K hK =>
    preservesColimitsOfShape_of_exists _ fun d => ?_
  all_goals
    obtain ⟨a, x, a₀, ha⟩ := hY K hK (d ≫ fst _ _)
    obtain ⟨b, y, b₀, hb⟩ := hZ K hK (d ≫ snd _ _)
    refine ⟨lift a b, (x, y), by rw [comp_lift, a₀, b₀, lift_comp_fst_snd],
      FoundationalLemmas.isColimitCocone_lift ha hb, ?_⟩
  · rwa [lift_fst]
  · rwa [lift_snd]

omit hY hZ

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Pairs of balanced functors are balanced.** -/
theorem isBalancedCocontinuous_lift (hr : InnerFibration (r ≫ p)) (hl : InnerFibration (l ≫ p))
    {P : pullback r l ⟶ Y} {Q : pullback r l ⟶ Z} (hP : IsBalancedCocontinuous.{w} p r l P)
    (hQ : IsBalancedCocontinuous.{w} p r l Q) :
    IsBalancedCocontinuous.{w} p r l (lift P Q) := by
  obtain ⟨hPi, G, hG, hPG⟩ := hP
  obtain ⟨hQi, H, hH, hQH⟩ := hQ
  have := InfinityCat.quasicategory_fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have := InfinityCat.quasicategory_fibre (l ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  refine ⟨fun e he => Operators.isInvertibleEdge_of_fst_snd _ (hPi e he) (hQi e he), lift G H,
    ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
  · rw [comp_lift]
    exact preservesSmallColimits_lift (hG.1 y) (hH.1 y)
  · rw [comp_lift]
    exact preservesSmallColimits_lift (hG.2 x) (hH.2 x)
  · rw [comp_lift, comp_lift]
    exact Operators.areNaturallyEquivalent_lift hPG hQH

end FurtherTheory
