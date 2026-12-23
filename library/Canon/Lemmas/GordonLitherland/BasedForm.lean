/-
The Gordon–Litherland form read on the abelianised fundamental group at a base point.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The Gordon–Litherland form at a base point

On a connected spanning surface the Hurewicz isomorphism turns the Gordon–Litherland form on
`H₁(F; ℤ)` into a form on the abelianised fundamental group at any base point, and back.  The
computations are done with the latter.

## Main results

* `Knot.GordonLitherland.curveClass_eq_of_representsLoop`: the class of a curve is that of every
  loop that represents it.
* `Knot.GordonLitherland.isGordonLitherlandForm_iff`: the two descriptions agree.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory

noncomputable section

namespace Knot.GordonLitherland

/-- The transfer linking numbers of loops at the base point `x₀` of `F` are the values of the
bilinear form `G` on the abelianised fundamental group. -/
def IsBasedForm (F : Set (EuclideanSpace ℝ (Fin 3))) (x₀ : F)
    (G : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))) : Prop :=
  ∀ (a b : C(Circle, F)) (g h : FundamentalGroup F x₀),
    ContDiff ℝ ∞ (fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
    ContDiff ℝ ∞ (fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) →
    FundamentalGroup.RepresentsLoop g a → FundamentalGroup.RepresentsLoop h b →
      IsTransferLinkingNumber F
        (fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (G (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of h)))

variable {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The class of a closed curve is the class of every loop that represents it. -/
theorem curveClass_eq_of_representsLoop {x₀ : F} {g : FundamentalGroup F x₀} {a : C(Circle, F)}
    (hg : FundamentalGroup.RepresentsLoop g a) :
    IsGordonLitherlandForm.curveClass a =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x₀ (Additive.ofMul g) := by
  obtain ⟨q, hq⟩ := hg
  rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) q
    (Additive.ofMul g)]
  change _ = Hurewicz.loopClass (coeffEquiv.{0} ℤ) (a 1) (Additive.ofMul
    (FundamentalGroup.fundamentalGroupMulEquivOfPath q g))
  rw [hq]
  refine (ModuleCat.mono_iff_injective
    ((Hurewicz.chains F (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyι 1)).1 inferInstance ?_
  rw [Hurewicz.homologyι_loopClass_mk, IsGordonLitherlandForm.curveClass,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Category.assoc,
    HomologicalComplex.homology_π_ι, HomologicalComplex.liftCycles_i_assoc]
  rfl

/-- The Hurewicz isomorphism at a base point of a path connected `F`. -/
def baseEquiv [PathConnectedSpace F] (x₀ : F) :
    Additive (Abelianization (FundamentalGroup F x₀)) ≃ₗ[ℤ]
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F) :=
  (TensorProduct.lid ℤ _).symm ≪≫ₗ Hurewicz.hurewiczLinearEquiv (coeffEquiv.{0} ℤ) x₀

/-- The isomorphism carries the class of a loop to the class of every curve it represents. -/
theorem baseEquiv_apply [PathConnectedSpace F] {x₀ : F} {g : FundamentalGroup F x₀}
    {a : C(Circle, F)} (hg : FundamentalGroup.RepresentsLoop g a) :
    baseEquiv x₀ (Additive.ofMul (Abelianization.of g)) = IsGordonLitherlandForm.curveClass a :=
  (Hurewicz.hurewiczAddEquiv_apply (coeffEquiv.{0} ℤ) x₀ g).trans
    (curveClass_eq_of_representsLoop hg).symm

/-- A form on `H₁(F; ℤ)` of a connected spanning surface is the Gordon–Litherland form exactly
when its pull-back to a base point has the transfer linking numbers of loops as values. -/
theorem isGordonLitherlandForm_iff {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hF : L.IsSpanningSurface F) [PathConnectedSpace F] (x₀ : F)
    {G : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of F))} :
    IsGordonLitherlandForm F G ↔
      IsBasedForm F x₀ (G.comp (baseEquiv x₀).toLinearMap (baseEquiv x₀).toLinearMap) := by
  constructor
  · rintro ⟨-, h⟩ a b g k ha hb hg hk
    simpa only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, baseEquiv_apply hg,
      baseEquiv_apply hk] using h a b ha hb
  · refine fun h => ⟨⟨n, L, hF⟩, fun a b ha hb => ?_⟩
    obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x₀ a
    obtain ⟨k, hk⟩ := FundamentalGroup.exists_representsLoop x₀ b
    simpa only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe, baseEquiv_apply hg,
      baseEquiv_apply hk] using h a b g k ha hb hg hk

end Knot.GordonLitherland
