import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal
import Canon.Lemmas.InfinityCat.Multilinear.FewVariables
import Canon.Lemmas.InfinityCat.Multilinear.Substitution
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion

/-!
# Free multilinear maps

A map `r` from a simplicial set to the product of a family is free when the multilinear maps out of
the family to every quasicategory with small colimits are, by restriction along `r`, all maps. If
the members of the family are freely generated under colimits by quasicategories, the product of
the generating maps is free.

See more: Lurie, *Higher algebra*, Remark 4.8.1.8.

## Main definitions and results

* `InfinityCat.IsFreeMultilinear r`
* `InfinityCat.IsFreeMultilinear.tensor`: products of two free maps.
* `InfinityCat.isFreeMultilinear_pi`: finite products of free cocompletions.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open Supplements (IsFreeCocompletion)

noncomputable section

namespace InfinityCat

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {A B : SSet.{u}} {X : ι → SSet.{u}}
  {Y : κ → SSet.{u}}

/-- Restriction along `r` is an equivalence from the multilinear maps to every quasicategory with
small colimits to all maps. -/
def IsFreeMultilinear (r : A ⟶ piSSet X) : Prop :=
  ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      IsEquivalence (restrictionOn r (multilinearMaps.{w} X E))

/-- A restriction that is an equivalence, followed by one to all maps. -/
theorem RestrictsToEquivalence.isEquivalence_restrictionOn_iff {B B' E : SSet.{u}} {φ : A ⟶ B}
    {ψ : B ⟶ B'} {P : Set (((ihom B').obj E) _⦋0⦌)} {Q : Set (((ihom B).obj E) _⦋0⦌)}
    (h : RestrictsToEquivalence ψ P Q) :
    IsEquivalence (restrictionOn (φ ≫ ψ) P) ↔ IsEquivalence (restrictionOn φ Q) := by
  obtain ⟨R, hR, hR'⟩ := h
  have e : restrictionOn (φ ≫ ψ) P = R ≫ restrictionOn φ Q := by
    rw [restrictionOn, restrictionOn, reassoc_of% hR, MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [e]
  exact ⟨fun h' => hR'.of_comp_left h', fun h' => hR'.comp h'⟩

/-- Universal maps can be composed with free ones. -/
theorem IsUniversalMultilinear.isFreeMultilinear_comp_iff {r : A ⟶ piSSet X}
    {s : piSSet X ⟶ piSSet Y} (hs : IsUniversalMultilinear.{w} s) :
    IsFreeMultilinear.{w} (r ≫ s) ↔ IsFreeMultilinear.{w} r :=
  forall₃_congr fun E _ hE => (hs E hE).isEquivalence_restrictionOn_iff

/-- Restriction along an isomorphism changes no equivalence. -/
theorem isEquivalence_restrictionOn_comp {C E : SSet.{u}} [Quasicategory E] {r : A ⟶ C}
    {P : Set (((ihom C).obj E) _⦋0⦌)} (hr : IsEquivalence (restrictionOn r P)) (φ : B ⟶ A)
    [IsIso φ] : IsEquivalence (restrictionOn (φ ≫ r) P) := by
  have : IsIso ((pre φ).app E) := ⟨(pre (inv φ)).app E, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id, MonoidalClosed.pre_id]
    rfl, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id, MonoidalClosed.pre_id]
    rfl⟩
  rw [restrictionOn, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc]
  exact hr.comp (isEquivalence_of_isIso _)

/-- **Products of two free maps.** -/
theorem IsFreeMultilinear.tensor [∀ i, Quasicategory (X i)] [∀ i, Quasicategory (Y i)]
    {r : A ⟶ piSSet X} {s : B ⟶ piSSet Y} (hr : IsFreeMultilinear.{w} r)
    (hs : IsFreeMultilinear.{w} s) {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsEquivalence (restrictionOn (r ⊗ₘ s) (biMultilinearMaps.{w} X Y E)) := by
  obtain ⟨⟨e, he⟩⟩ := nonempty_biMultilinearIso X Y E hE
  have h := ((isEquivalence_of_isIso e.hom).comp
    (hr (fullSubcomplex _ (multilinearMaps.{w} Y E) : SSet.{u})
      (hasColimitsOfShape_multilinearMaps hE))).comp ((hs E hE).ihom_map A)
  refine IsEquivalence.of_comp_right (F' := curryFunctors A B E)
    (isEquivalence_of_isIso (curryFunctorsIso A B E).hom) (cast (congrArg _ ?_) h)
  have h₁ := curryFunctors_pre_map_pre_uncurryFunctors (E := E) r s
  rw [restrictionOn, restrictionOn, restrictionOn, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc, reassoc_of% he, ← h₁]
  simp only [Category.assoc]
  exact congrArg (fun k => _ ≫ curryFunctors _ _ E ≫ (pre r).app _ ≫ (ihom A).map _ ≫ k)
    (curryFunctorsIso A B E).inv_hom_id.symm |>.trans (by rfl)

/-- **Finite products of free cocompletions are free.** -/
theorem isFreeMultilinear_pi [Fintype ι] {A : ι → SSet.{u}} [∀ i, Quasicategory (X i)]
    (j : ∀ i, A i ⟶ X i) (hj : ∀ i, IsFreeCocompletion.{w} (j i)) :
    IsFreeMultilinear.{w} (piSSetLift fun i => piSSetProj (X := A) i ≫ j i) := by
  suffices H : ∀ (ι : Type) [Fintype ι], ∀ [DecidableEq ι] {A X : ι → SSet.{u}}
      [∀ i, Quasicategory (X i)] (j : ∀ i, A i ⟶ X i), (∀ i, IsFreeCocompletion.{w} (j i)) →
      IsFreeMultilinear.{w} (piSSetLift fun i => piSSetProj (X := A) i ≫ j i) from H ι j hj
  intro ι hι
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ [DecidableEq ι] {A X : ι → SSet.{u}}
      [∀ i, Quasicategory (X i)] (j : ∀ i, A i ⟶ X i), (∀ i, IsFreeCocompletion.{w} (j i)) →
      IsFreeMultilinear.{w} (piSSetLift fun i => piSSetProj (X := A) i ≫ j i)) ?_ ?_ ?_ ι
  · intro α β _ e ih _ A X _ j hj
    classical
    have := Fintype.ofEquiv β e.symm
    have := isIso_piSSetLift_proj (X := A) e.bijective
    refine ((isUniversalMultilinear_reindex.{w} (X := X)
      e.bijective).isFreeMultilinear_comp_iff).1 fun E _ hE => ?_
    have h := isEquivalence_restrictionOn_comp (ih (fun a => j (e a)) (fun a => hj (e a)) E hE)
      (piSSetLift fun q => piSSetProj (X := A) (e q))
    exact h
  · intro _ A X _ j hj E _ hE
    have : IsIso (piSSetLift fun i => piSSetProj (X := A) i ≫ j i) :=
      ⟨piSSetLift isEmptyElim, piSSet_hom_ext isEmptyElim, piSSet_hom_ext isEmptyElim⟩
    have h : IsEquivalence (restrictionOn (𝟙 (piSSet X)) (multilinearMaps.{w} X E)) := by
      have e : fullSubcomplex ((ihom (piSSet X)).obj E) (multilinearMaps.{w} X E) = ⊤ :=
        top_le_iff.1 fun _ _ _ _ i => isEmptyElim i
      have : IsIso (fullSubcomplex ((ihom (piSSet X)).obj E) (multilinearMaps.{w} X E)).ι := by
        rw [e]
        infer_instance
      rw [restrictionOn, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id]
      exact isEquivalence_of_isIso _
    have h' := isEquivalence_restrictionOn_comp h (piSSetLift fun i => piSSetProj (X := A) i ≫ j i)
    rwa [Category.comp_id] at h'
  · intro α _ ih _ A X _ j hj E _ hE
    classical
    have hab : Function.Bijective (Sum.elim (fun _ : Unit => (none : Option α)) some) :=
      ⟨fun i j h => by cases i <;> cases j <;> simp_all,
        fun i => by
          cases i with
          | none => exact ⟨Sum.inl (), rfl⟩
          | some a => exact ⟨Sum.inr a, rfl⟩⟩
    have := isIso_piSSetSplit (X := A) hab
    have := isIso_piSSetSplit (X := X) hab
    -- one variable
    have h₀ : IsFreeMultilinear.{w} (X := fun _ : Unit => X none)
        (piSSetProj (X := fun _ : Unit => A none) () ≫ j none ≫ piSSetLift fun _ => 𝟙 _) := by
      intro E _ hE
      have : IsIso (piSSetProj (X := fun _ : Unit => A none) ()) :=
        ⟨piSSetLift fun _ => 𝟙 _, piSSet_hom_ext fun _ => rfl, piSSetLift_proj _ _⟩
      exact isEquivalence_restrictionOn_comp
        (restrictsToEquivalence_single.isEquivalence_restrictionOn_iff.2
          (hj none E (FurtherTheory.hasSmallColimits_of_hasColimitsOfShape hE))) _
    have h₁ := isEquivalence_restrictionOn_comp
      (h₀.tensor (ih (fun a => j (some a)) fun a => hj (some a)) hE)
      (piSSetSplit A (fun _ : Unit => none) some)
    refine (restrictsToEquivalence_of_isIso (piSSetSplit X (fun _ : Unit => none) some)
      (mem_biMultilinearMaps_split_iff hab)).isEquivalence_restrictionOn_iff.1 ?_
    exact h₁

end InfinityCat
