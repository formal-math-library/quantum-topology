/-
The theorem of Reshetikhin and Turaev for coloured ribbon graphs up to isotopy, in which ribbons may
slide along the bases of coupons.
-/
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Category

/-!
# The theorem of Reshetikhin and Turaev for ribbon graphs up to isotopy

The evaluation functor takes one value on ribbon diagrams that can be deformed into each other, so
it descends to the category whose morphisms are the linear combinations of ribbon graphs up to
isotopy in the sense of Turaev and Cooke, and the theorem of Reshetikhin and Turaev holds for this
category.

## Main results

* `FurtherNotions.RibbonIsotopy.exists_full_ribbon_functor_eval_isotopy`: the theorem for the category
  of ribbon graphs up to isotopy.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB

universe w v u

noncomputable section

namespace FurtherNotions.RibbonIsotopy

section Classes

variable (k : Type w) [CommRing k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [BraidedCategory V] [RightRigidCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V]
  {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)

/-- **The evaluation functor depends only on isotopy classes.** -/
theorem evaluation_map_eq (A B : RibbonCat k V) (f g : A ⟶ B) (h : homRel k V f g) :
    (evaluation k hθ).map f = (evaluation k hθ).map g := by
  let F := evaluation k hθ
  let L : (IsotopyClass A B →₀ k) →ₗ[k] (F.obj A ⟶ F.obj B) :=
    Finsupp.linearCombination k (Quot.lift (fun D : Diagram A B => F.map (D.hom k))
      fun _ _ h => evaluation_map_eq_of_isDeformableTo k hθ A B h)
  have hL : ∀ f : RibbonCat.Hom k A B, F.map (X := A) (Y := B) f = L (classes k A B f) := by
    intro f
    induction f using RibbonCat.hom_induction with
    | zero => exact (F.map_zero A B).trans (by rw [map_zero, map_zero])
    | add f g hf hg => exact F.map_add.trans (by rw [hf, hg, map_add, map_add])
    | smul x D =>
      refine (F.map_smul (X := A) (Y := B) x (D.toHom k)).trans ?_
      rw [map_smul, map_smul]
      exact congrArg (x • ·) (((congrArg L (classes_toHom (k := k) D)).trans
        ((Finsupp.linearCombination_single k _ _).trans (one_smul k _))).symm)
  exact (hL f).trans ((congrArg L h).trans (hL g).symm)

end Classes

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory RibbonCat.centringFunctorBraided IsCentredEvaluation.functorBraided

attribute [local instance] Quotient.monoidalCategory Quotient.functorMonoidal
  Quotient.braidedCategory Quotient.functorBraided QuotientRibbon.rightRigid

/-- **The theorem of Reshetikhin and Turaev for ribbon graphs up to isotopy.** Let `V` be a linear
ribbon category. The coloured ribbon graphs over the square up to isotopy, in which ribbons may
slide along the bases of coupons, form a linear ribbon category
`FurtherNotions.RibbonIsotopy.IsotopyCat`, with stacks as composites, juxtapositions as tensor products,
crossings as braidings and full turns as twists. Some linear functor from this category to `V` is
braided monoidal and carries the twist to the twist, is full and surjective on objects, sends every
object with a single point of direction `+` to the colour of the point, and sends every elementary
ribbon graph whose coupon has exactly one ribbon on each base, both of direction `+`, to the colour
of the coupon. -/
theorem exists_full_ribbon_functor_eval_isotopy (k : Type w) [CommRing k] (V : Type u)
    [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [RightRigidCategory V]
    [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V] (θ : 𝟭 V ≅ 𝟭 V)
    (hθ : TensorCat.IsRibbon θ) :
    ∃ (F : IsotopyCat k V ⥤ V) (_ : F.Braided) (_ : F.Additive), F.Linear k ∧
      TensorCat.IsRibbonFunctor F (twist k V) θ ∧ F.Full ∧ Function.Surjective F.obj ∧
      (∀ (A : Boundary V) (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool),
        A.pts = {a} → a.2.2.2 = true → F.obj (isotopyObj k A) = a.2.2.1) ∧
      ∀ (A B : Boundary V) (D : Diagram A B) (c : Fin D.graph.coupons)
        (r r' : Fin D.graph.ribbons), D.IsElementaryGraph c →
        D.graph.dir r = true → D.graph.dir r' = true →
        D.graph.legs c false = [(r, true)] → D.graph.legs c true = [(r', false)] →
        Arrow.mk (F.map (isotopyHom k D)) = Arrow.mk (D.colouring.coupon c) := by
  have hadd : (evaluation k hθ).Additive := inferInstance
  have hlin : (evaluation k hθ).Linear k := inferInstance
  refine ⟨CategoryTheory.Quotient.lift (homRel k V) (evaluation k hθ) (evaluation_map_eq k hθ),
    QuotientRibbon.liftBraided _ _ _, ⟨?_⟩, ⟨?_⟩, ⟨(isRibbonFunctor_functor k V).2.1, hθ, fun A =>
      (isRibbonFunctor_evaluation k hθ).2.2 A.as⟩, ⟨?_⟩, fun X => ?_,
    fun A a hA ha => (evaluation_obj k hθ A).trans (Boundary.evalObj_of_pts_eq_singleton hA ha),
    fun A B D c r r' hD hr hr' hb ht => arrow_evaluation_map k hθ hD hr hr' hb ht⟩
  · rintro A B ⟨f⟩ ⟨g⟩
    exact hadd.map_add
  · rintro A B ⟨f⟩ a
    exact hlin.map_smul f a
  · intro A B g
    have := full_evaluation k hθ
    obtain ⟨f, hf⟩ := (evaluation k hθ).map_surjective g
    exact ⟨(Quotient.functor (homRel k V)).map f, hf⟩
  · obtain ⟨A, hA⟩ := surjective_evaluation_obj k hθ X
    exact ⟨isotopyObj k A, hA⟩

end FurtherNotions.RibbonIsotopy
