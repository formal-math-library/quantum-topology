import Canon.Lemmas.FusionFieldTheory.Components.Basic
import Canon.Lemmas.HigherCat.CoreFunctors
import Canon.Lemmas.HigherCat.MonoidalFunctorEvaluation

/-!
# Evaluation of families of symmetric monoidal functors

Let `A` and `B` be symmetric monoidal `(∞, n)`-categories. A family of symmetric monoidal functors
from `A` to `B` with parameters in a space `K` is a functor from `K × A` to `B` that is symmetric
monoidal in `A`. The family of their values at an object `p` of `A` is the restriction of this
functor to `K × {p}`.

## Main results

* `HigherCat.symmMonoidalFun.exists_equiv_comp_evalObj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace HigherCat

variable {n : ℕ}

/-- **The values of a family of symmetric monoidal functors.** A map `g` from a space `K` to the
space of objects of the symmetric monoidal functors from `A` to `B` is a functor from `K` to these,
hence a functor from `K × A` to `B` that is symmetric monoidal in `A`. Followed by evaluation at an
object `p` of `A`, it is the restriction of this functor to `K × {p}`. -/
theorem symmMonoidalFun.exists_equiv_comp_evalObj {H H' : Type*} [Category* H] [Category* H']
    (L : InftyNCat.{u} n ⥤ H) [L.IsLocalization fun _ _ f => ∀ k, IsWeakEquivalence (f.hom.app k)]
    (L' : (SegalGamma ⥤ InftyNCat.{u} n) ⥤ H')
    [L'.IsLocalization fun _ _ f => ∀ m k, IsWeakEquivalence ((f.app m).hom.app k)]
    {R : H' ⥤ H} (q : L' ⋙ R ≅ (evaluation _ _).obj (1 : ℕ) ⋙ L)
    (A B : SegalGamma ⥤ InftyNCat.{u} n) :
    ∃ (hX : IsCompleteNFoldSegal
        (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)))
      (e : ∀ E, (L.obj E ⟶ L.obj ⟨_, hX⟩) ≃ (L'.obj ((Functor.const _).obj E ⊗ A) ⟶ L'.obj B)),
      (∀ {E E' : InftyNCat.{u} n} (f : E ⟶ E') (F : L.obj E' ⟶ L.obj ⟨_, hX⟩),
        e E (L.map f ≫ F) = L'.map ((Functor.const _).map f ▷ A) ≫ e E' F) ∧
      ∀ (p : (A.obj (1 : ℕ)).obj.Obj) (K : SSet.{u}) [SSet.KanComplex K]
        (g : K ⟶ (symmMonoidalFun (A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _)).core),
        L.map (@InftyNCat.ofFamily n K _ (B.obj (1 : ℕ))
            (g ≫ symmMonoidalFun.evalObj (B ⋙ ObjectProperty.ι _) p)) =
          L.map ((InftyNCat.ofSpace n K).sliceAt p) ≫
            q.inv.app ((Functor.const _).obj (InftyNCat.ofSpace n K) ⊗ A) ≫
              R.map (e _ (L.map (InftyNCat.ofFamily g))) ≫ q.hom.app B := by
  obtain ⟨hX, e, c, he, hc, hc', h⟩ := symmMonoidalFun.exists_equiv_eval L L' q A B
  refine ⟨hX, e, he, fun p K _ g => Eq.trans ?_ (h p _ (L.map (InftyNCat.ofFamily g)))⟩
  refine (c _).injective ((hc _).trans (Eq.trans ?_ (hc' _ _).symm))
  rw [Equiv.apply_symm_apply, SSet.mapπ₀_mk]
  refine (coherentNat.mk_eq_mk_ofNatTrans (Checks.HigherCatDuals.isInitialZeroIndex n) _ _ ?_).symm
  let φ := symmMonoidalFun.eval (A := A ⋙ ObjectProperty.ι _) (B ⋙ ObjectProperty.ι _) p
  have h₁ := FusionFieldTheory.component_precomp (InftyNCat.ofFamily (E := ⟨_, hX⟩) g).hom φ
    (op (zeroIndex n))
  have h₂ := congrArg (· ≫ coherentNat.component φ (op (zeroIndex n)))
    (comp_coreInclusion_app_zeroIndex g)
  exact (comp_coreInclusion_app_zeroIndex _).trans (h₁.trans h₂).symm

end HigherCat
