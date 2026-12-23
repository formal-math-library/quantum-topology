/-
Quasi-bialgebras for a completed tensor product: the algebraic ones among them.
-/
import Canon.Hopf.QuasiBialgebra
import Canon.Lemmas.Hopf.AdicExamples

/-!
# Quasi-bialgebras for a completed tensor product and for the algebraic one

A quasi-bialgebra over `k`, for the algebraic tensor product, gives a quasi-bialgebra for the
`I`-adically completed tensor product at every ideal `I` of `k`
(`Hopf.AdicQuasiBialgebra.ofQuasiBialgebra`). Conversely, when the tensor powers of `H` are
separated, a quasi-bialgebra structure for the completed tensor product whose comultiplication
and associator come from `H ⊗ H` and `(H ⊗ H) ⊗ H` is of this form
(`Hopf.AdicQuasiBialgebra.toQuasiBialgebra`), and when they are separated and complete, as
for `I = ⊥`, the two kinds of structure correspond bijectively
(`Hopf.AdicQuasiBialgebra.ofQuasiBialgebra_toQuasiBialgebra`).
-/

open scoped TensorProduct

open AdicAlgebra

namespace Hopf

namespace AdicQuasiBialgebra

universe u v

variable {k : Type u} [CommRing k] (I : Ideal k) {H : Type v} [Ring H] [Algebra k H]

/-- A quasi-bialgebra over `k` is a quasi-bialgebra for the `I`-adically completed tensor
product: its comultiplication and associator are read in the completions of `H ⊗ H` and
`(H ⊗ H) ⊗ H`. -/
noncomputable def ofQuasiBialgebra (Q : QuasiBialgebra k H) : AdicQuasiBialgebra I H :=
  ofAlgebraicData I Q.comul Q.counit Q.associator Q.comul_associator Q.pentagon Q.counit_comul
    Q.comul_counit Q.counit_associator

/-- The twisted associator for the images in the completions of a quasi-bialgebra over `k`
and of an invertible element `J` of `H ⊗ H` is the image of the twisted associator
`(1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) (J ⊗ 1)`. -/
theorem twistAssociator_of (Q : QuasiBialgebra k H) (J : (H ⊗[k] H)ˣ) :
    (Units.map (oneTensor I H).toMonoidHom (Units.map (of I (H ⊗[k] H)).toMonoidHom J))⁻¹ *
        (Units.map (comulRight I H ((of I (H ⊗[k] H)).comp Q.comul)).toMonoidHom
          (Units.map (of I (H ⊗[k] H)).toMonoidHom J))⁻¹ *
        Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Q.associator *
        Units.map (comulLeft I ((of I (H ⊗[k] H)).comp Q.comul)).toMonoidHom
          (Units.map (of I (H ⊗[k] H)).toMonoidHom J) *
        Units.map (tensorOne I H).toMonoidHom (Units.map (of I (H ⊗[k] H)).toMonoidHom J) =
      Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom (Q.twistAssociator J) :=
  twistAssociator_of_algebraicData I Q.comul Q.associator J

section Separated

variable [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)] [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)]
  [IsHausdorff I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)]

/-- When the tensor powers of `H` are separated, a quasi-bialgebra for the completed tensor
product whose comultiplication and associator come from `H ⊗ H` and `(H ⊗ H) ⊗ H` is a
quasi-bialgebra over `k`. -/
noncomputable def toQuasiBialgebra (Q : AdicQuasiBialgebra I H) (Δ₀ : H →ₐ[k] H ⊗[k] H)
    (Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ) (hΔ : Q.comul = (of I (H ⊗[k] H)).comp Δ₀)
    (hΦ : Q.associator = Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀) :
    QuasiBialgebra k H where
  comul := Δ₀
  counit := Q.counit
  associator := Φ₀
  comul_associator h := by
    apply of_injective I ((H ⊗[k] H) ⊗[k] H)
    have e := Q.comul_associator h
    simp only [hΔ, hΦ, comulRight_of_comp, comulLeft_of_comp, coe_units_map_of,
      AlgHom.comp_apply, map_of] at e
    rw [map_mul, map_mul]
    exact e
  pentagon := by
    apply of_injective I (((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
    have e := Q.pentagon
    simp only [hΔ, hΦ, comulRight_of_comp, comulLeft_of_comp, tensorMap_map_comp_of,
      coe_units_map_of, map_of] at e
    rw [map_mul, map_mul, map_mul]
    exact e
  counit_comul h := by
    apply of_injective I H
    have e := Q.counit_comul h
    simp only [hΔ, AlgHom.comp_apply, map_of] at e
    exact e
  comul_counit h := by
    apply of_injective I H
    have e := Q.comul_counit h
    simp only [hΔ, AlgHom.comp_apply, map_of] at e
    exact e
  counit_associator := by
    apply of_injective I (H ⊗[k] H)
    have e := Q.counit_associator
    simp only [hΦ, coe_units_map_of, map_of] at e
    rw [map_one]
    exact e

/-- A quasi-bialgebra for the completed tensor product whose comultiplication and associator
come from `H ⊗ H` and `(H ⊗ H) ⊗ H` is the one given by the quasi-bialgebra over `k` with the
same comultiplication, counit and associator. -/
theorem ofQuasiBialgebra_toQuasiBialgebra (Q : AdicQuasiBialgebra I H)
    (Δ₀ : H →ₐ[k] H ⊗[k] H) (Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ)
    (hΔ : Q.comul = (of I (H ⊗[k] H)).comp Δ₀)
    (hΦ : Q.associator = Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀) :
    ofQuasiBialgebra I (toQuasiBialgebra I Q Δ₀ Φ₀ hΔ hΦ) = Q :=
  ext_data I hΔ.symm rfl hΦ.symm

end Separated

/-- The function algebra of a finite monoid `M` with a normalised 3-cocycle `ω` with invertible
values, as a quasi-bialgebra over `k`: `(Δ f)(a, b) = f (a * b)`, `ε f = f 1` and the
associator has the values `ω a b c`. -/
noncomputable def baseOfCocycle [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M]
    [Monoid M] (ω : M → M → M → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) : QuasiBialgebra k (M → k) where
  comul := FunAlg.comul k (· * ·)
  counit := FunAlg.counit k 1
  associator := FunAlg.unitThree ω
  comul_associator := (FunAlg.comul_associator_iff (· * ·) (FunAlg.unitThree ω)).2
    fun a b c => (mul_assoc a b c).symm
  pentagon := (FunAlg.pentagon_iff (· * ·) (FunAlg.unitThree ω)).2 fun a b c d => by
    simp only [FunAlg.evalThree_unitThree]
    exact_mod_cast hω a b c d
  counit_comul := (FunAlg.counit_comul_iff (· * ·) 1).2 one_mul
  comul_counit := (FunAlg.comul_counit_iff (· * ·) 1).2 mul_one
  counit_associator := (FunAlg.counit_associator_iff 1 (FunAlg.unitThree ω)).2 fun a c => by
    simp only [FunAlg.evalThree_unitThree]
    exact Units.val_eq_one.2 (hn a c)

end AdicQuasiBialgebra

end Hopf
