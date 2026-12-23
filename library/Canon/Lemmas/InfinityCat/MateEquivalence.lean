import Canon.Lemmas.IntegralTransform.MonadicComparison

/-!
# A left adjoint recognised by two families of right adjoints

Let `l : a ⟶ b` be a left adjoint and let `f i ⊣ p i` into `a` and `f' i ⊣ p' i` into `b` be two
families of adjunctions with `f' i ≅ f i ≫ l`.  If both families of right adjoints detect
invertibility and every mate `p i ⟶ l ≫ p' i` is invertible, then `l` is an equivalence: the
unit becomes the mate after applying `p i`, and the counit follows by a triangle identity.  No
colimit enters.  This is how the comparison of a tensor product with a category of functors is
recognised on evaluations.

See more: Lurie, *Higher algebra*, proof of Proposition 4.8.1.17.

## Main results

* `CategoryTheory.Bicategory.isIso_mateEquiv_iff`: the mate is invertible exactly when the unit is
  after whiskering with the right adjoint.
* `InfinityCat.TwoCells.isEquivalence_of_isIso_mates`: the recognition.
-/

universe w v u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)
  {f : c ⟶ a} {p : a ⟶ c} {f' : c ⟶ b} {p' : b ⟶ c} (adj₁ : f ⊣ p) (adj₂ : f' ⊣ p')

/-- The mate of `f' ≅ f ≫ l` is invertible exactly when the unit of `l` is, after whiskering with
the right adjoint of `f`. -/
theorem isIso_mateEquiv_iff (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α] :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso (adj.unit ▷ p) := by
  have e : mateEquiv adj₁ adj₂ α = mateEquiv adj₁ (adj₁.comp adj) (λ_ (f ≫ l)).hom ≫
      l ◁ conjugateEquiv (adj₁.comp adj) adj₂ ((λ_ f').inv ≫ α) := by
    conv_lhs => rw [← show leftAdjointSquareConjugate.vcomp (λ_ (f ≫ l)).hom ((λ_ f').inv ≫ α) = α
      by simp [leftAdjointSquareConjugate.vcomp]]
    rw [mateEquiv_conjugateEquiv_vcomp adj₁ (adj₁.comp adj) adj₂]
    rfl
  rw [e, mateEquiv_leftUnitor_comp adj adj₁]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff]

include adj adj₁ adj₂ in
/-- A 2-cell inverted by the right adjoint of `l` is inverted by that of `f' ≅ f ≫ l`. -/
theorem isIso_whiskerRight_of_square (α : 𝟙 c ≫ f' ⟶ f ≫ l) [IsIso α] {d : B} {x y : d ⟶ b}
    (γ : x ⟶ y) (h : IsIso (γ ▷ r)) : IsIso (γ ▷ p') := by
  refine (isIso_whiskerRight_iff_of_iso γ
    (asIso (conjugateEquiv (adj₁.comp adj) adj₂ ((λ_ f').inv ≫ α)))).1 ?_
  rw [whiskerRight_comp]
  infer_instance

end CategoryTheory.Bicategory

open SSet Simplicial

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatMates (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {D E : SSet.QCat.{u}} {l : D ⟶ E} {r : E ⟶ D}

/-- **A left adjoint is an equivalence if it is one on jointly conservative right adjoints.**
Here `f i ≫ l ≅ f' i`, the right adjoints `p i` and `p' i` detect invertible edges jointly and
their mates along `l` are invertible. -/
theorem isEquivalence_of_isIso_mates (adj : Bicategory.Adjunction l r) {ι : Type w}
    {C : ι → SSet.QCat.{u}} {f : ∀ i, C i ⟶ D} {p : ∀ i, D ⟶ C i} {f' : ∀ i, C i ⟶ E}
    {p' : ∀ i, E ⟶ C i} (adj₁ : ∀ i, Bicategory.Adjunction (f i) (p i))
    (adj₂ : ∀ i, Bicategory.Adjunction (f' i) (p' i))
    (α : ∀ i, 𝟙 (C i) ≫ f' i ⟶ f i ≫ l) [∀ i, IsIso (α i)]
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      (∀ i, IsInvertibleEdge (s.map (p i).hom)) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      (∀ i, IsInvertibleEdge (s.map (p' i).hom)) → IsInvertibleEdge s)
    [∀ i, IsIso (Bicategory.mateEquiv (adj₁ i) (adj₂ i) (α i))] :
    IsEquivalence l.hom := by
  have : IsIso adj.unit := isIso_of_forall_whiskerRight p hp _ fun i =>
    (Bicategory.isIso_mateEquiv_iff adj (adj₁ i) (adj₂ i) (α i)).1 inferInstance
  have : IsIso adj.counit := Bicategory.isIso_counit_of_isIso_unit adj fun _ _ γ hγ =>
    isIso_of_forall_whiskerRight p' hp' γ fun i =>
      Bicategory.isIso_whiskerRight_of_square adj (adj₁ i) (adj₂ i) (α i) γ hγ
  exact isEquivalence_of_adjunction adj

end InfinityCat.TwoCells
