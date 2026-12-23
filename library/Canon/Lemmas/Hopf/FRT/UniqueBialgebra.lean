/-
The coproduct of the FRT bialgebra is determined by its values at the generators.
-/
import Canon.Hopf.FRT.Bialgebra

/-!
# Uniqueness of the bialgebra structure of `A(R)`

The coproduct and the counit of the bialgebra of Faddeev, Reshetikhin and Takhtajan are given in the
literature by their values at the generators `t i j`.

## Main results

* `FRTBialgebra.eq_instBialgebra_iff`: the coalgebra structures that are compatible with the product
  and have these values are exactly the one of `FRTBialgebra.instBialgebra`.
-/

open scoped TensorProduct

universe u

namespace FRTBialgebra

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι]
  {R : Matrix (ι × ι) (ι × ι) k}

/-- **The FRT bialgebra has exactly one coproduct and counit with the usual values**: a coalgebra
structure on `A(R)` is that of `FRTBialgebra.instBialgebra` if and only if its comultiplication and
counit are algebra maps with `Δ (t i j) = ∑ l, t i l ⊗ t l j` and `ε (t i j) = δ i j`. -/
theorem eq_instBialgebra_iff (S : Coalgebra k (FRTBialgebra R)) :
    S = (instBialgebra R).toCoalgebra ↔
      ((S.comul 1 = 1 ∧ ∀ a b, S.comul (a * b) = S.comul a * S.comul b) ∧
        ∀ i j, S.comul (gen R i j) = ∑ l, gen R i l ⊗ₜ[k] gen R l j) ∧
      (S.counit 1 = 1 ∧ ∀ a b, S.counit (a * b) = S.counit a * S.counit b) ∧
        ∀ i j, S.counit (gen R i j) = if i = j then 1 else 0 := by
  refine ⟨?_, fun ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, h5⟩, h6⟩ => ?_⟩
  · rintro rfl
    exact ⟨⟨⟨Bialgebra.comul_one, Bialgebra.comul_mul⟩, comul_gen R⟩,
      ⟨Bialgebra.counit_one, Bialgebra.counit_mul⟩, counit_gen R⟩
  · have hΔ : S.comul = (instBialgebra R).comul := congrArg AlgHom.toLinearMap
      (hom_ext (f := AlgHom.ofLinearMap S.comul h1 h2) (g := comulHom R) fun i j =>
        (h3 i j).trans (comulHom_gen R i j).symm)
    have hε : S.counit = (instBialgebra R).counit := congrArg AlgHom.toLinearMap
      (hom_ext (f := AlgHom.ofLinearMap S.counit h4 h5) (g := counitHom R) fun i j =>
        (h6 i j).trans (counitHom_gen R i j).symm)
    have h : S.toCoalgebraStruct = (instBialgebra R).toCoalgebraStruct :=
      congrArg₂ CoalgebraStruct.mk hΔ hε
    generalize (instBialgebra R).toCoalgebra = S' at h ⊢
    cases S
    cases S'
    cases h
    rfl

end FRTBialgebra
