import Canon.InfinityCat.Adjunction
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows

/-!
# Products of adjunctions and terminal arrows

The product of a family of adjunctions of quasicategories is an adjunction.  So a functor that
corresponds under maps exhibiting products to a product of left adjoints has a right adjoint, and
so has terminal arrows to all objects.

## Main results

* `InfinityCat.Adjunction.nonempty_pi`: products of adjunctions.
* `InfinityCat.hasTerminalArrows_of_pi`: terminal arrows of a product of left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {I : Type} {Z Z' : I → SSet.QCat.{u}}

/-- A family of transformations gives one of the products. -/
noncomputable def piTransformation {S : SSet.{u}} (h : ∀ i, (Z i).obj ⊗ S ⟶ (Z' i).obj) :
    (∏ᶜ fun i => (Z i).obj) ⊗ S ⟶ ∏ᶜ fun i => (Z' i).obj :=
  Pi.lift fun i => (Pi.π (fun i => (Z i).obj) i ▷ S) ≫ h i

/-- The restriction of a transformation of products along a map of parameters. -/
theorem whiskerLeft_piTransformation {S T : SSet.{u}} (j : T ⟶ S)
    (h : ∀ i, (Z i).obj ⊗ S ⟶ (Z' i).obj) :
    (_ ◁ j) ≫ piTransformation h = piTransformation fun i => ((Z i).obj ◁ j) ≫ h i :=
  Pi.hom_ext _ _ fun i => by
    simp only [piTransformation, Category.assoc, Pi.lift_π, whisker_exchange_assoc]

/-- An end of a transformation of products. -/
theorem ι_piTransformation {S : SSet.{u}} (v : S _⦋0⦌) (h : ∀ i, (Z i).obj ⊗ S ⟶ (Z' i).obj) :
    lift (𝟙 _) (SSet.const v) ≫ piTransformation h =
      Pi.lift fun i => Pi.π (fun i => (Z i).obj) i ≫ lift (𝟙 _) (SSet.const v) ≫ h i :=
  Pi.hom_ext _ _ fun i => by
    simp only [piTransformation, Category.assoc, Pi.lift_π]
    rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, comp_lift, comp_const,
      Category.comp_id, Category.id_comp]

/-- The product of a family of quasicategories, as one. -/
noncomputable abbrev piQCat (Z : I → SSet.QCat.{u}) : SSet.QCat.{u} :=
  ⟨∏ᶜ fun i => (Z i).obj, @quasicategory_pi _ (fun i => (Z i).obj) _ fun i => (Z i).property⟩

/-- The product of a family of functors. -/
noncomputable abbrev piMap (F : ∀ i, Z i ⟶ Z' i) : piQCat Z ⟶ piQCat Z' :=
  ObjectProperty.homMk (Limits.Pi.map fun i => (F i).hom)

/-- **The product of a family of adjunctions is an adjunction.** -/
theorem Adjunction.nonempty_pi {F : ∀ i, Z i ⟶ Z' i} {G : ∀ i, Z' i ⟶ Z i}
    (adj : ∀ i, InfinityCat.Adjunction (F i) (G i)) :
    Nonempty (InfinityCat.Adjunction (piMap F) (piMap G)) := by
  choose σ hσ using fun i => (adj i).left_triangle
  choose τ hτ using fun i => (adj i).right_triangle
  refine ⟨{
    unit := piTransformation fun i => (adj i).unit
    counit := piTransformation fun i => (adj i).counit
    ι₀_unit := (ι_piTransformation _ _).trans (Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π, Category.id_comp]
      exact (congrArg (_ ≫ ·) (adj i).ι₀_unit).trans (Category.comp_id _))
    ι₁_unit := (ι_piTransformation _ _).trans (Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π]
      exact (congrArg (_ ≫ ·) (adj i).ι₁_unit).trans (by simp))
    ι₀_counit := (ι_piTransformation _ _).trans (Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π]
      exact (congrArg (_ ≫ ·) (adj i).ι₀_counit).trans (by simp))
    ι₁_counit := (ι_piTransformation _ _).trans (Pi.hom_ext _ _ fun i => by
      rw [Pi.lift_π, Category.id_comp]
      exact (congrArg (_ ≫ ·) (adj i).ι₁_counit).trans (Category.comp_id _))
    left_triangle := ⟨piTransformation σ, ?_, ?_, ?_⟩
    right_triangle := ⟨piTransformation τ, ?_, ?_, ?_⟩ }⟩
  all_goals rw [whiskerLeft_piTransformation]
  all_goals refine Pi.hom_ext _ _ fun i => ?_
  all_goals simp only [piTransformation, piMap, ObjectProperty.homMk_hom, Category.assoc, Pi.lift_π,
    Pi.lift_π_assoc, Limits.Pi.map_π, hσ, hτ, whiskerRight_fst_assoc, ← comp_whiskerRight_assoc]

/-- **A product of left adjoints has terminal arrows**, read through maps exhibiting products. -/
theorem hasTerminalArrows_of_pi {C D : SSet.{u}} (f : C ⟶ D) (p : ∀ i, C ⟶ (Z i).obj)
    (p' : ∀ i, D ⟶ (Z' i).obj) (F : ∀ i, Z i ⟶ Z' i)
    (w : ∀ i, f ≫ p' i = p i ≫ (F i).hom) (hp : IsEquivalence (Pi.lift p))
    (hp' : IsEquivalence (Pi.lift p')) (hF : ∀ i, ∃ G, Nonempty (Adjunction (F i) G)) :
    HasTerminalArrows f := by
  choose G hG using hF
  obtain ⟨adj⟩ := Adjunction.nonempty_pi fun i => (hG i).some
  let f' : (⟨C, hp.1⟩ : SSet.QCat.{u}) ⟶ ⟨D, hp'.1⟩ := ObjectProperty.homMk f
  have e : f ≫ Pi.lift p' = Pi.lift p ≫ Limits.Pi.map fun i => (F i).hom :=
    Pi.hom_ext _ _ fun i => by simp [w]
  have := hp'.2.1
  obtain ⟨G', ⟨adj'⟩⟩ := exists_rightAdjoint_of_equivalence f' adj
    (ΦC := ObjectProperty.homMk (Pi.lift p)) (ΦD := ObjectProperty.homMk (Pi.lift p')) hp hp'
    (e ▸ areNaturallyEquivalent_refl (f ≫ Pi.lift p'))
  exact hasTerminalArrows_of_isStronglyFinal adj'.exists_isStronglyFinal_overObjects

end InfinityCat
