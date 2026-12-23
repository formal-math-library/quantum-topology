/-
For a non-degenerate braided fusion category the pairing of the invertible objects with the
universal grading group by double braidings is perfect.
-/
import Canon.Lemmas.FurtherTheorems.InvertiblePairing.Monodromy
import Canon.Lemmas.TensorCat.UniversalGrading.IdentityAut
import Canon.Lemmas.TensorCat.UniversalGrading.InvertibleDual
import Canon.TensorCat.UniversalGrading

/-!
# The pairing of the invertible objects with the universal grading group

Let `C` be a braided fusion category over an algebraically closed field of characteristic zero.
The homomorphism `α` of `FurtherTheorems.exists_monoidHom_aut_identity` sends an invertible object to
the automorphism of the identity functor given by its double braidings.

* `FurtherTheorems.bijective_of_mulEquiv_monoidHom`: a perfect pairing of a group with a finite abelian
  group is perfect on the other side too;
* `FurtherTheorems.exists_pairing_of_isUniversal`: if `C` is non-degenerate, `α` is bijective and gives
  a perfect pairing of the invertible objects with the universal grading group.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w w' v u

namespace FurtherTheorems

/-- If the characters of a finite abelian group `A` are the elements of a group `U`, then the
characters of `U` are the elements of `A`. -/
theorem bijective_of_mulEquiv_monoidHom {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {U A : Type*} [Group U] [CommGroup A] [Finite A] (e : U ≃* (A →* kˣ)) :
    Function.Bijective (e : U →* A →* kˣ).flip := by
  have : NeZero (Monoid.exponent A : k) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have h : ((e : U →* A →* kˣ).flip : A → U →* kˣ) =
      e.symm.monoidHomCongrLeft ∘ (CommGroup.monoidHomMonoidHomEquiv A k).symm := by
    ext
    simp
  rw [h]
  exact (MulEquiv.bijective _).comp (MulEquiv.bijective _)

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [BraidedCategory C]

/-- **The pairing of a non-degenerate braided fusion category.** Let `α` be a homomorphism that
sends the class of an invertible object `X` to the automorphism `a` of the identity functor for
which `a_Y ⊗ X` is the double braiding of `Y` with `X`. Then `α` is bijective, and its values on the
objects of degree `u` in a universal grading form a perfect pairing of the group of isomorphism
classes of invertible objects with the universal grading group. -/
theorem exists_pairing_of_isUniversal (hC : HasTrivialMugerCenter C) {U : Type w'} [Group U]
    (γ : Grading U C) (hγ : γ.IsUniversal)
    (α : (Skeleton C)ˣ →* Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hα : ∀ (g : (Skeleton C)ˣ) (X : C), toSkeleton X = g.1 → ∀ Y : C,
      ((α g).hom.hom.app Y : Y ⟶ Y) ▷ X = (β_ Y X).hom ≫ (β_ X Y).hom) :
    Function.Bijective α ∧
    ∃ B : (Skeleton C)ˣ →* U →* kˣ, Function.Bijective B ∧ Function.Bijective B.flip ∧
      ∀ (g : (Skeleton C)ˣ) (u : U) (X : C), γ.component u X →
        (α g).hom.hom.app X = ((B g u : kˣ) : k) • 𝟙 X := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Finite (Skeleton C)ˣ := finite_units_skeleton k
  have hγ1 := component_one_le_adjointPart_of_factors k γ fun G _ δ hδ => (hγ.2 G δ hδ).exists
  obtain ⟨e₁, he₁⟩ := exists_mulEquiv_autIdentity_characters k γ hγ.1 hγ1
  obtain ⟨e₂, he₂⟩ := exists_mulEquiv_monoidHom_of_universalGrading k hC γ hγ.1
    (le_antisymm hγ1 (adjointPart_le_component_one k γ))
  let B : (Skeleton C)ˣ →* U →* kˣ := (e₂ : U →* (Skeleton C)ˣ →* kˣ).flip
  have hB : Function.Bijective B := bijective_of_mulEquiv_monoidHom e₂
  have hval : ∀ (g : (Skeleton C)ˣ) (u : U) (X : C), γ.component u X →
      (α g).hom.hom.app X = ((B g u : kˣ) : k) • 𝟙 X := fun g u X hX => by
    have hg := isInvertible_of_toSkeleton_eq (toSkeleton_fromSkeleton_obj g.1)
    have hsmul : ∀ c : k, c • 𝟙 (X ⊗ (fromSkeleton C).obj g.1) =
        (c • 𝟙 X) ▷ (fromSkeleton C).obj g.1 := fun c => by
      rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
    exact whiskerRight_injective hg ((hα g _ (toSkeleton_fromSkeleton_obj g.1) X).trans
      ((doubleBraiding_swap_of_smul (he₂ g u X hX)).trans (hsmul _)))
  have hαB : ∀ g, e₁ (α g) = B g := fun g => MonoidHom.ext fun u => by
    obtain ⟨X, hX, hX0⟩ := hγ.1 u
    exact Units.ext (smul_id_inj (fun h0 => hX0 ((IsZero.iff_id_eq_zero _).2 h0))
      ((he₁ (α g) u X hX).symm.trans (hval g u X hX)))
  refine ⟨(e₁.bijective.of_comp_iff' α).1 ?_, B, hB, e₂.bijective, hval⟩
  rwa [show e₁ ∘ α = B from funext hαB]

end FurtherTheorems
