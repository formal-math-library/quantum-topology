/-
The shear map of a family of weak equivalences of simplicial sets.
-/
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.HigherCat.LoopCriterion

/-!
# The shear map of a family of weak equivalences

A map `h : A ⊗ K ⟶ L` of simplicial sets is a family of maps `K ⟶ L` over `A`.  If they are weak
homotopy equivalences at all vertices of `A`, then so is the shear map `(a, k) ↦ (a, h (a, k))`.

## Main result

* `HigherCat.isWeakEquivalence_lift_fst`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace HigherCat

variable {A K L : SSet.{u}}

/-- The shear map for Kan complexes. -/
theorem isWeakEquivalence_lift_fst_of_kanComplex [SSet.KanComplex K] [SSet.KanComplex L]
    (h : A ⊗ K ⟶ L) (H : ∀ a : A _⦋0⦌, IsWeakEquivalence (lift (SSet.const a) (𝟙 K) ≫ h)) :
    IsWeakEquivalence (lift (fst A K) h) := by
  have := fibration_fst A K
  have := fibration_fst A L
  obtain ⟨g, -, ⟨Φ, hΦ₀, hΦ₁, -⟩, Ψ, hΨ₀, hΨ₁, -⟩ := SSet.leftFibrations.exists_inverse_over
    (leftFibrations_of_fibration (fst A K)) (leftFibrations_of_fibration (fst A L))
    (lift (fst A K) h) (lift_fst _ _) fun a => by
      -- the fibres of the projections are the other factors
      have e (M : SSet.{u}) : (pullback.fst (fst A M) (SSet.const (X := Δ[0]) a) ≫ snd A M) ≫
          lift (SSet.const a) (𝟙 M) = pullback.fst _ _ := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
        rw [Category.assoc, lift_fst, pullback.condition, SSet.comp_const, SSet.comp_const]
      have i (M : SSet.{u}) :
          IsIso (pullback.fst (fst A M) (SSet.const (X := Δ[0]) a) ≫ snd A M) :=
        ⟨pullback.lift (lift (SSet.const a) (𝟙 M)) (SSet.stdSimplex.isTerminalObj₀.from M)
          (by rw [lift_fst, SSet.comp_const]), pullback.hom_ext
          (by rw [Category.assoc, pullback.lift_fst, e, Category.id_comp])
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), by rw [pullback.lift_fst_assoc, lift_snd]⟩
      refine .of_comp_right (isWeakEquivalence_of_isIso (pullback.fst _ _ ≫ snd A L)) ?_
      rw [pullback.lift_fst_assoc, Category.assoc, lift_snd, ← e K, Category.assoc]
      exact (isWeakEquivalence_of_isIso _).comp (H a)
  exact isWeakEquivalence_of_homotopyInverse _ g
    (HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk Φ hΦ₀ hΦ₁))
    (HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyMk Ψ hΨ₀ hΨ₁)).symm

/-- **The shear map** of a family of weak homotopy equivalences is one. -/
theorem isWeakEquivalence_lift_fst (h : A ⊗ K ⟶ L)
    (H : ∀ a : A _⦋0⦌, IsWeakEquivalence (lift (SSet.const a) (𝟙 K) ≫ h)) :
    IsWeakEquivalence (lift (fst A K) h) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_anodyneExtensions_kanComplex.{u}
  have := hR K
  have := hR L
  obtain ⟨h', hh'⟩ := exists_extension_of_anodyneExtensions ((hη K).whiskerLeft A) (h ≫ η.app L)
  have w := isWeakEquivalence_lift_fst_of_kanComplex h' fun a => by
    refine (IsWeakEquivalence.of_anodyneExtensions (hη K)).of_comp_left ?_
    rw [show η.app K ≫ lift (SSet.const a) (𝟙 _) ≫ h' = (lift (SSet.const a) (𝟙 K) ≫ h) ≫ η.app L by
      rw [Category.assoc, ← hh']; rfl]
    exact (H a).comp (.of_anodyneExtensions (hη L))
  refine .of_comp_right (.of_anodyneExtensions ((hη L).whiskerLeft A)) ?_
  rw [show lift (fst A K) h ≫ A ◁ η.app L = A ◁ η.app K ≫ lift (fst A _) h' from
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [hh'])]
  exact (IsWeakEquivalence.of_anodyneExtensions ((hη K).whiskerLeft A)).comp w

end HigherCat
