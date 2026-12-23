import Canon.InfinityCat.Dualisable
import Canon.Lemmas.InfinityCat.Operators.Basic

/-!
# Duality in a category of operators is symmetric

An evaluation that exhibits `y` as a dual of `x` gives, with the symmetry of the two factors, one
that exhibits `x` as a dual of `y`: the two triangle identities change places.

## Main results

* `InfinityCat.IsDualPair.symm`: the statement.
-/

universe v u w

open CategoryTheory

namespace InfinityCat

open Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

/-- If `y` is a dual of `x`, then `x` is a dual of `y`. -/
theorem IsDualPair.symm (hP : IsOperatorCategory P) {x y : E} (H : IsDualPair P x y) :
    IsDualPair P y x := by
  obtain ⟨hx, hy, z, u, q, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, hκ⟩, hh, hc, hη, hε,
    ⟨hs, hs₀, hs₁⟩, ⟨hs', hs'₀, hs'₁⟩, z₁, z₂⟩ := H
  have lc : P.IsHomLift (FinPtd.fold.{w} 2) c := hc.toIsHomLift
  have hp : P.obj p = FinPtd.of 2 := IsHomLift.domain_eq P (FinPtd.fold.{w} 2) c
  have hq : P.obj q = FinPtd.of 2 := IsHomLift.domain_eq P (FinPtd.fold.{w} 2) ε
  have e₁ : s ≫ s' = 𝟙 p := hπ.hom_ext hP hp fun i => match i with
    | 0 => by erw [Category.assoc, hs'₀, hs₁, Category.id_comp]
    | 1 => by erw [Category.assoc, hs'₁, hs₀, Category.id_comp]
  have e₂ : s' ≫ s = 𝟙 q := hκ.hom_ext hP hq fun i => match i with
    | 0 => by erw [Category.assoc, hs₀, hs'₁, Category.id_comp]
    | 1 => by erw [Category.assoc, hs₁, hs'₀, Category.id_comp]
  have hswap : ofFun.{w} ![some (1 : Fin 2), some 0] ≫ FinPtd.fold.{w} 2 = FinPtd.fold.{w} 2 :=
    funext fun (i : Fin 2) => by fin_cases i <;> rfl
  have : IsIso s' := ⟨s, e₂, e₁⟩
  have cs' : P.IsStronglyCocartesian (ofFun.{w} ![some (1 : Fin 2), some 0]) s' :=
    Functor.IsStronglyCocartesian.of_isIso P _ _
  have hc' : P.IsStronglyCocartesian (FinPtd.fold.{w} 2) (s' ≫ c) := by
    rw [← hswap]
    infer_instance
  have hε' : P.IsHomLift (FinPtd.fold.{w} 2) (s ≫ ε) := by
    rw [← hswap]
    infer_instance
  refine ⟨hy, hx, z, u, p, h, π, s ≫ ε, t, q, κ, s' ≫ c, η, s', s, ⟨hκ, hπ⟩, hh, hc', hη, hε',
    ⟨hs', hs'₀, hs'₁⟩, ⟨hs, hs₀, hs₁⟩, z₂, ?_⟩
  rwa [← Category.assoc, e₁, Category.id_comp, ← Category.assoc, e₂, Category.id_comp]

end InfinityCat
