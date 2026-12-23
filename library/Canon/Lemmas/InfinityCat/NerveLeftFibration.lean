import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.NerveFibration
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Nerves of functors with cocartesian morphisms only

If maps out of images lift and every morphism of the source is cocartesian, that is, the functor
is cofibred in groupoids, then the map of nerves is a left fibration.

## Main results

* `InfinityCat.leftFibrations_nerveMap_of_existsUnique`
-/

universe v u

open CategoryTheory Simplicial Opposite Finset

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] (p : C ⥤ D)

/-- **The nerve of a functor cofibred in groupoids is a left fibration.** -/
theorem leftFibrations_nerveMap_of_existsUnique
    (hlift : ∀ (a : C) {S : D} (f : p.obj a ⟶ S), ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b : C} (φ : a ⟶ b) ⦃c : C⦄ (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g) :
    SSet.leftFibrations (nerveMap p) := by
  intro A B ι hι
  obtain @⟨n, i, hi⟩ := hι
  refine ⟨fun {σ₀ τ} sq => ?_⟩
  by_cases h0 : i = 0
  · subst h0
    cases n with
    | zero =>
      let a : ComposableArrows C 0 := σ₀.app _ hornZeroVertex
      obtain ⟨R, S, f, hf⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv τ)
      have hR : p.obj (a.obj 0) = R := by
        have := congrArg (fun φ => (φ.app (op ⦋0⦌) hornZeroVertex :
          ComposableArrows D 0).obj 0) sq.w
        refine this.trans ?_
        rw [SSet.yonedaEquiv.eq_symm_apply.2 hf]
        rfl
      obtain ⟨b, φ, hφ⟩ := hlift (a.obj 0) (eqToHom hR ≫ f)
      obtain ⟨hb, hφ'⟩ : ∃ hb : p.obj b = S, p.map φ = eqToHom hR ≫ f ≫ eqToHom hb.symm :=
        ⟨IsHomLift.codomain_eq p (eqToHom hR ≫ f) φ,
          (IsHomLift.fac' p (eqToHom hR ≫ f) φ).trans (by simp)⟩
      refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₁ φ), ?_, ?_⟩
      · exact horn_one_zero_hom_ext (ComposableArrows.ext₀ rfl)
      · apply SSet.yonedaEquiv.injective
        rw [hf]
        exact ComposableArrows.ext₁ hR hb hφ'
    | succ n =>
      have H : ({0, 0, 1} : Finset (Fin (n + 3))).card ≤ n + 2 := by
        refine (Finset.card_le_two (a := (0 : Fin (n + 3))) (b := 1)).trans' ?_ |>.trans (by omega)
        simp
      obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective
        (σ₀.app _ (SSet.horn.edge (n + 2) 0 0 1 (Fin.zero_le _) H))
      obtain ⟨σ, hσ, hσ'⟩ := exists_lift_horn_zero_of_isCoCartesian p f (hfac f) n σ₀ τ sq.w H hf
      exact CommSq.HasLift.mk' ⟨σ, hσ, hσ'⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero fun hn => by
      subst hn
      have := Fin.lt_def.1 hi
      simp only [Fin.val_last] at this
      exact h0 (Fin.ext (by simp only [Fin.val_zero]; omega))
    have := (innerFibration_nerveMap p).mem _
      (SSet.innerHornInclusions.intro i (Fin.pos_of_ne_zero h0) hi)
    exact this.sq_hasLift sq

end InfinityCat
