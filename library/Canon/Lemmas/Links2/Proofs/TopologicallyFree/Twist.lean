/-
Twists of associators of a Lie algebra.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Associator
import Canon.Lie.LegPair
import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist

/-!
# Twists of associators

An invertible series in `U(g)^{⊗ 2}[[ℏ]]` twists a series in `U(g)^{⊗ 3}[[ℏ]]`.  The formula of the
proofs, in which the legs are given by maps of finite sets, is the official one.

## Main result

* `Published2.Links.TopologicallyFree.twistSeries_eq_twistedAssociator`: the twisted series.
-/

open PowerSeries

namespace Published2.Links.TopologicallyFree

open Canon.FiniteType UniversalEnvelopingAlgebra

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]

/-- **Twisted series agree**: a series `Φ` twisted by an invertible series `F` is the official
twisted associator, over every commutative ring. -/
theorem twistSeries_eq_twistedAssociator (F : (PowerSeries (EnvelopingPower k g 2))ˣ)
    (Φ : PowerSeries (EnvelopingPower k g 3)) :
    twistSeries F Φ = twistedAssociator k g F Φ := by
  have h : ∀ (f : Fin 3 → Option (Fin 2)), Canon.FiniteType.legMapSeries (k := k) (g := g) f =
      PowerSeries.map (tensorPowerMap k g f).toRingHom := fun f => by
    have e : EnvelopingPower.legMap f = tensorPowerMap k g f := tensorPower_algHom_ext fun i x => by
      rw [tensorPowerMap_apply_legι]
      exact (EnvelopingPower.lift_leg _ _ i x).trans (EnvelopingPower.legFibre_apply f i x)
    exact congrArg (fun φ : EnvelopingPower k g 2 →ₐ[k] EnvelopingPower k g 3 =>
      PowerSeries.map φ.toRingHom) e
  have h₁ : legs k g (Fin.succEmb 2) = tensorPowerMap k g ![none, some 0, some 1] :=
    legs_eq_pull k g _ _ (by decide)
  have h₂ : legs k g Fin.castSuccEmb = tensorPowerMap k g ![some 0, some 1, none] :=
    legs_eq_pull k g _ _ (by decide)
  have h₃ : (fun a : Fin 3 => some ((0 : Fin 2).predAbove a)) = ![some 0, some 0, some 1] := by
    decide
  have h₄ : (fun a : Fin 3 => some ((1 : Fin 2).predAbove a)) = ![some 0, some 1, some 1] := by
    decide
  rw [twistSeries, twistedAssociator, h, h, h, h, h₁, h₂, comulAt, comulAt, h₃, h₄]

end Published2.Links.TopologicallyFree
