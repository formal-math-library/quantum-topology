import Canon.Lemmas.InfinityCat.ContractibleFibres
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# CoCartesian fibrations with contractible fibres

A coCartesian fibration over a quasicategory all of whose fibres are contractible is a trivial
fibration.  Contractible are the fibres of trivial fibrations, products of contractible simplicial
sets and quasicategories equivalent to them.

## Main results

* `InfinityCat.trivialFibrations_toUnit_fibre`, `InfinityCat.trivialFibrations_toUnit_tensorObj`
* `InfinityCat.IsEquivalence.trivialFibrations_toUnit`
* `InfinityCat.IsCoCartesianFibration.trivialFibrations_of_contractible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MorphismProperty

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- The fibres of a trivial fibration are contractible. -/
theorem trivialFibrations_toUnit_fibre {p : X ⟶ Y} (hp : trivialFibrations p) (y : Y _⦋0⦌) :
    trivialFibrations (toUnit (fibre p y : SSet.{u})) := fun A B i hi => ⟨fun {f _} _ => by
  have := hp i hi
  have sq : CommSq (f ≫ (fibre p y).ι) i p (SSet.const y) :=
    ⟨by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]⟩
  exact ⟨⟨⟨Subcomplex.lift sq.lift (range_le_fibre _ _ _ sq.fac_right),
    (cancel_mono (fibre p y).ι).1 (by rw [Category.assoc, Subcomplex.lift_ι, sq.fac_left]),
    toUnit_unique _ _⟩⟩⟩⟩

/-- A product of contractible simplicial sets is contractible. -/
theorem trivialFibrations_toUnit_tensorObj (hX : trivialFibrations (toUnit X))
    (hY : trivialFibrations (toUnit Y)) : trivialFibrations (toUnit (X ⊗ Y)) :=
  fun A B i hi => ⟨fun {f _} _ => by
    have := hX i hi
    have := hY i hi
    have s₁ : CommSq (f ≫ fst _ _) i (toUnit X) (toUnit B) := ⟨toUnit_unique _ _⟩
    have s₂ : CommSq (f ≫ snd _ _) i (toUnit Y) (toUnit B) := ⟨toUnit_unique _ _⟩
    exact ⟨⟨⟨lift s₁.lift s₂.lift, CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
      toUnit_unique _ _⟩⟩⟩⟩

/-- A quasicategory equivalent to a contractible one is contractible. -/
theorem IsEquivalence.trivialFibrations_toUnit {f : X ⟶ Y} (hf : IsEquivalence f)
    (hY : trivialFibrations (toUnit Y)) : trivialFibrations (toUnit X) := by
  have h (y : Y _⦋0⦌) : IsStronglyInitial y :=
    .of_trivialFibrations hY fun n b _ => ⟨toUnit _, toUnit_unique _ _⟩
  obtain ⟨s, -⟩ := exists_section_of_trivialFibrations hY
  obtain ⟨hX, -, G, -, -⟩ := id hf
  exact trivialFibrations_toUnit_of_forall_isStronglyInitial ((s ≫ G).app _ PUnit.unit)
    fun x => hf.isStronglyInitial_of_app (h _)

/-- **A coCartesian fibration with contractible fibres is a trivial fibration.** -/
theorem IsCoCartesianFibration.trivialFibrations_of_contractible [Quasicategory Y] {q : X ⟶ Y}
    (hq : IsCoCartesianFibration q)
    (h : ∀ y, trivialFibrations (toUnit (fibre q y : SSet.{u}))) : trivialFibrations q :=
  fun _ _ i (_ : Mono i) => ⟨fun sq =>
    have ⟨l, h₁, h₂⟩ := hq.exists_lift_of_contractible i _ (fun _ => h _) _ sq.w
    ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩

end InfinityCat
