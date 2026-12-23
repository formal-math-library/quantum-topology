/-
The Euler characteristic theory is not isomorphic to the trivial theory.
-/
import Canon.Bordism.EulerTheory
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.SumEulerCharacteristic
import Canon.Lemmas.CategoryTheory.ConstMonoidal

/-!
# The Euler characteristic theory is not trivial

The values of the Euler characteristic theory on closed 3-manifolds are those of the trivial
theory, and its value on the 4-sphere is `exp 2`.

## Main results

* `HandleCalculus.not_nonempty_iso_eulerTQFT_trivial`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal BordismB
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The Euler characteristic theory with parameters `1`, `0` is not isomorphic to the trivial
theory. -/
theorem not_nonempty_iso_eulerTQFT_trivial :
    ¬ Nonempty (eulerTQFT 3 1 0 ≅
      TQFT.ofBraided ((Functor.const (ClosedOrientedManifold 3)).obj (𝟙_ (ModuleCat.{0} ℂ)))
        (Functor.constUnitBraided (ClosedOrientedManifold 3))) := by
  rintro ⟨i⟩
  let S : ClosedOrientedManifold.empty 3 ⟶ ClosedOrientedManifold.empty 3 :=
    Hom.mk (BordismB.sphere 3)
  have hunit : ∀ z : ℂ, (i.hom.hom.hom.app (ClosedOrientedManifold.empty 3)).hom z = z := fun z =>
    congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℂ) ⟶ _ => φ.hom z) i.hom.hom.isMonoidal.unit
  have hnat : (i.hom.hom.hom.app (ClosedOrientedManifold.empty 3)).hom
        (((eulerTQFT 3 1 0).map S).hom (1 : ℂ)) = (1 : ℂ) :=
    (congrArg (fun φ => φ.hom (1 : ℂ)) (i.hom.hom.hom.naturality S)).trans (hunit 1)
  have hclosed : eulerWeight 1 0 (BordismB.sphere 3) * 1 = (1 : ℂ) := (hunit _).symm.trans hnat
  have hweight : Complex.exp (1 * AlgebraicTopology.eulerCharacteristic
      (BordismB.sphere 3).carrier) * 1 = (1 : ℂ) := by
    simpa only [eulerWeight, ClosedOrientedManifold.eulerCharacteristic_empty, Int.cast_zero,
      mul_zero, sub_zero] using hclosed
  have hχ : AlgebraicTopology.eulerCharacteristic (BordismB.sphere 3).carrier = 2 := by
    show AlgebraicTopology.eulerCharacteristic
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) = 2
    rw [AlgebraicTopology.eulerCharacteristic_unitSphere 4]
    norm_num
  rw [hχ] at hweight
  have h3 := congrArg norm hweight
  rw [mul_one, Complex.norm_exp, norm_one] at h3
  have h4 := (Real.exp_eq_one_iff _).1 h3
  norm_num at h4

end HandleCalculus
