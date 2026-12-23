import Canon.BraidedDualizability.Base.Proofs.Crossing
import Canon.PrTensor.CenteredStructure

/-!
# Centered structures by their acting objects

The proofs put conditions on the isomorphisms of a centered structure for one acting object at a
time.  A centered structure consists of families of isomorphisms with these conditions which are
natural in the acting object and multiplicative.
-/

open CategoryTheory MonoidalCategory TensorCat PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace Published2.Links.CenteredPair

open BraidedDualizability

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}
  {M : BimodCatB C.toTensCat D.toTensCat}

/-- **The conditions for one acting object.**  Isomorphisms `e p m : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`
form a centered structure if and only if they satisfy the conditions `Crossing.IsCentered` for every
acting object `p`, are natural in `p`, and are at `p ⊗ q` the composites of those at `p` and `q`. -/
theorem exists_centering_eq_iff
    {e : ∀ (p : A.carrier × B.bop.carrier) (m : M.carrier),
      (C.functor.obj p).1 ⊙ₗ m ≅ m ⊙ᵣ (D.functor.obj p).1} :
    (∃ η : CenteredStructure C D M, η.centering = e) ↔
      (∀ p, Crossing.IsCentered (C.functor.obj p) (D.functor.obj p) (e p)) ∧
        (∀ ⦃p q⦄ (f : p ⟶ q),
          Crossing.Intertwines (C.functor.map f).f (D.functor.map f).f (e p) (e q)) ∧
        ∀ p q, Crossing.Intertwines (δ C.functor p q).f (δ D.functor p q).f (e (p ⊗ q))
          (Crossing.tensor (e p) (e q)) := by
  have key {p q : A.carrier × B.bop.carrier} {m : M.carrier} : (e (p ⊗ q) m).hom =
      (δ C.functor p q).f ⊵ₗ m ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (C.functor.obj p).1 ⊴ₗ (e q m).hom ≫
          (BimoduleCategory.middleAssocIso (C.functor.obj p).1 m (D.functor.obj q).1).inv ≫
            (e p m).hom ⊵ᵣ (D.functor.obj q).1 ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫ m ⊴ᵣ (μ D.functor p q).f ↔
      (δ C.functor p q).f ⊵ₗ m ≫ (Crossing.tensor (e p) (e q) m).hom =
        (e (p ⊗ q) m).hom ≫ m ⊴ᵣ (δ D.functor p q).f := by
    let i : m ⊙ᵣ (D.functor.obj (p ⊗ q)).1 ≅ m ⊙ᵣ ((D.functor.obj p).1 ⊗ (D.functor.obj q).1) :=
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).mapIso
        ((Center.forget D.carrier).mapIso (Functor.Monoidal.μIso D.functor p q).symm)).app m
    refine Iff.trans ?_ ((Iso.eq_comp_inv i).trans eq_comm)
    rw [Crossing.tensor_hom]
    have assoc {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : M.carrier} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃)
        (d : X₃ ⟶ X₄) (f : X₄ ⟶ X₅) (g : X₅ ⟶ X₆) (h : X₆ ⟶ X₇) :
        a ≫ b ≫ c ≫ d ≫ f ≫ g ≫ h = (a ≫ b ≫ c ≫ d ≫ f ≫ g) ≫ h := by
      simp only [Category.assoc]
    exact iff_of_eq (congrArg (_ = ·) (assoc _ _ _ _ _ _ _))
  constructor
  · rintro ⟨η, rfl⟩
    refine ⟨fun p => ⟨fun f => ?_, η.centering_left p, η.centering_right p⟩, fun p q f m => ?_,
      fun p q m => key.1 (η.centering_tensor p q m)⟩
    · simpa using η.centering_naturality (𝟙 p) f
    · simpa using η.centering_naturality f (𝟙 m)
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ centering := e
             centering_naturality := fun {p q m m'} f g => by
               rw [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def,
                 Category.assoc, (h1 q).naturality g, reassoc_of% (h2 f m),
                 MonoidalRightAction.action_exchange]
             centering_left := fun p => (h1 p).left
             centering_right := fun p => (h1 p).right
             centering_tensor := fun p q m => key.2 (h3 p q m) }, rfl⟩

end Published2.Links.CenteredPair
