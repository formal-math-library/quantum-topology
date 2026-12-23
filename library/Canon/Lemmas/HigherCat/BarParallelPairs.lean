import Canon.Lemmas.HigherCat.BarParallel
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.ParallelPairs

/-!
# Parallel pairs of cells of the bar construction

The levels of the `Γ`-object of the bar construction of a commutative monoid are discrete
simplicial sets. So two of its cells lie in one path component only if they are equal, and
a parallel pair of cells is determined by its two cells and its pair of ends, the paths
being constant.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

/-- Over a base with only constant paths, a vertex of a homotopy fibre product is determined
by its two components. -/
theorem hoPullback.vertex_ext_of_hasConstantPaths {X Y Z : SSet.{u}} (hZ : HasConstantPaths Z)
    {f : X ⟶ Z} {g : Y ⟶ Z} {p q : (hoPullback f g) _⦋0⦌}
    (h₁ : (hoPullback.fst f g).app (op ⦋0⦌) p = (hoPullback.fst f g).app (op ⦋0⦌) q)
    (h₂ : (hoPullback.snd f g).app (op ⦋0⦌) p = (hoPullback.snd f g).app (op ⦋0⦌) q) :
    p = q := by
  have e₁ : SSet.yonedaEquiv.symm p ≫ hoPullback.fst f g =
      SSet.yonedaEquiv.symm q ≫ hoPullback.fst f g := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]
  have e₂ : SSet.yonedaEquiv.symm p ≫ hoPullback.snd f g =
      SSet.yonedaEquiv.symm q ≫ hoPullback.snd f g := by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₂]
  have key : ∀ χ : Δ[0] ⟶ hoPullback f g, χ ≫ hoPullback.path f g =
      (χ ≫ hoPullback.fst f g) ≫ f ≫ pathSpace.const Z := fun χ => by
    rw [Category.assoc, hoPullback.condition₀_assoc, hZ.ev_comp_const, Category.comp_id]
  refine SSet.yonedaEquiv.symm.injective (hoPullback.hom_ext e₁ e₂ ?_)
  rw [key, key, e₁]

namespace barGamma

variable {k : ℕ} (A : Type u) [AddCommMonoid A]

/-- The levels of the `Γ`-object of the bar construction have only constant paths. -/
theorem hasConstantPaths_obj (m : ℕ) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    HasConstantPaths ((((barGamma k).obj (AddCommMonCat.of A)).obj m).obj K) :=
  hasConstantPaths_discrete _

/-- Two cells of the `Γ`-object of the bar construction in one path component are equal. -/
theorem π₀_mk_injective (m : ℕ) (K : (Fin k → SimplexCategory)ᵒᵖ) :
    Function.Injective
      (SSet.π₀.mk (X := (((barGamma k).obj (AddCommMonCat.of A)).obj m).obj K)) :=
  fun _ _ h => congrArg (π₀DiscreteEquiv _) h

end barGamma

end HigherCat
