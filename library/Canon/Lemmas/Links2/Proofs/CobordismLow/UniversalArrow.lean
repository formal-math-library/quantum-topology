/-
Universal arrows out of tensor products in symmetric monoidal Segal spaces.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.Lemmas.Links2.UniversalPairing

/-!
# Arrows that are universal for the tensor product with an object

In a symmetric monoidal Segal space `A` a pair of objects `(x, y)` of `A⟨1⟩` is an object of `A⟨2⟩`
and its tensor product an image of this object.  The proofs call an arrow `f : x ⊗ y ⟶ u` universal
when every arrow `x' ⊗ z ⟶ u` factors through it, over each isomorphism `x' ≅ x`, exactly once.
This says that `f` is universal from the functor `x ⊗ -` to `u`.

## Main results

* `Published2.Links.CobordismLow.isUniversalArrow_iff`
-/

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionOne (IsUniversalArrow)

namespace Published2.Links.CobordismLow

section Algebra

variable {D E : Type*} [Category* D] [MonoidalCategory D] [Category* E] {P₀ P₁ μ : E ⥤ D}
  [(P₀.prod' P₁).IsEquivalence] (τ : P₀.prod' P₁ ⋙ tensor D ≅ μ)

/-- When pairs are objects of `E` and their tensor products are values of `μ`, the two ways to say
that an arrow out of a tensor product is universal agree. -/
theorem nonempty_isUniversal_iff_forall_existsUnique {T : E} {u : D} (f : μ.obj T ⟶ u) :
    Nonempty (CostructuredArrow.mk (S := tensorLeft (P₀.obj T)) (Y := P₁.obj T)
        (τ.hom.app T ≫ f)).IsUniversal ↔
      ∀ (S : E) (j : P₀.obj S ≅ P₀.obj T) (g : μ.obj S ⟶ u),
        ∃! Φ : S ⟶ T, P₀.map Φ = j.hom ∧ μ.map Φ ≫ f = g := by
  rw [CostructuredArrow.nonempty_isUniversal_iff]
  constructor
  · intro h S j g
    exact _root_.CobordismLow.DimensionOne.existsUnique_lift_of_bijective τ f
      ((Function.bijective_iff_existsUnique _).2 (h _)) j g
  · intro h z g
    obtain ⟨S, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := P₀.prod' P₁) (P₀.obj T, z)
    let j : P₀.obj S ≅ P₀.obj T := (CategoryTheory.Prod.fst D D).mapIso e
    let k : P₁.obj S ≅ z := (CategoryTheory.Prod.snd D D).mapIso e
    have key : ∀ (l : z ⟶ P₁.obj T) (Φ : S ⟶ T), P₀.map Φ = j.hom → P₁.map Φ = k.hom ≫ l →
        (P₀.obj T ◁ l ≫ τ.hom.app T ≫ f = g ↔
          μ.map Φ ≫ f = τ.inv.app S ≫ (j.hom ⊗ₘ k.hom) ≫ g) := by
      intro l Φ h₀ h₁
      have n : (P₀.map Φ ⊗ₘ P₁.map Φ) ≫ τ.hom.app T = τ.hom.app S ≫ μ.map Φ := τ.hom.naturality Φ
      rw [← cancel_epi (j.hom ⊗ₘ k.hom), ← cancel_epi (τ.hom.app S), ← reassoc_of% n, h₀, h₁]
      simp [tensorHom_def]
    obtain ⟨Φ, ⟨h₀, hΦ⟩, hu⟩ := h S j (τ.inv.app S ≫ (j.hom ⊗ₘ k.hom) ≫ g)
    refine ⟨k.inv ≫ P₁.map Φ, (key _ Φ h₀ (by simp)).2 hΦ, fun l hl => ?_⟩
    have hm := (P₀.prod' P₁).map_preimage (X := S) (Y := T) (Prod.mkHom j.hom (k.hom ≫ l))
    have h₀' := congrArg Prod.fst hm
    have h₁' := congrArg Prod.snd hm
    rw [← hu _ ⟨h₀', (key l _ h₀' h₁').1 hl⟩, k.eq_inv_comp]
    exact h₁'.symm

end Algebra

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  (c : InducedComparisons A) {t : hoCat (A.obj (2 : ℕ))} {u : hoCat (A.obj (1 : ℕ))}
  (f : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj t ⟶ u)

/-- **Universal arrows**, for every symmetric monoidal Segal space `A`: an arrow `f : x ⊗ y ⟶ u` is
universal in the sense of `CobordismLow.DimensionOne.IsUniversalArrow` exactly when it is universal
from the functor `x ⊗ -` on the homotopy category to `u`.  Here `t` is the object of `A⟨2⟩` that is
the pair of `x` and `y`, and `c` identifies its image with `x ⊗ y`. -/
theorem isUniversalArrow_iff : IsUniversalArrow A f ↔
    Nonempty (CostructuredArrow.mk
      (S := tensorLeft ((hoCat.map (A.map (SegalGamma.segalMorphism 2 0))).obj t))
      (Y := (hoCat.map (A.map (SegalGamma.segalMorphism 2 1))).obj t)
      (c.tensorIso.hom.app t ≫ f)).IsUniversal :=
  have := Bridge.isEquivalence_segalPair c.isSymmetricMonoidal
  (nonempty_isUniversal_iff_forall_existsUnique c.tensorIso f).symm

end Published2.Links.CobordismLow
