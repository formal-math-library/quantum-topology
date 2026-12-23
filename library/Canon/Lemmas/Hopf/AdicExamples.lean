/-
Quasi-bialgebras for a completed tensor product from algebraic data.
-/
import Canon.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Hopf.AdicFunAlg
import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Quasi-bialgebras for a completed tensor product from algebraic data

Let `k` be a commutative ring, `I` an ideal of `k` and `H` a `k`-algebra.  A comultiplication with
values in `H ⊗ H`, a counit and an invertible element of `(H ⊗ H) ⊗ H` that satisfy the laws of a
quasi-bialgebra give a quasi-bialgebra for the `I`-adically completed tensor product
(`Hopf.AdicQuasiBialgebra.ofAlgebraicData`).  So do the bialgebras, with associator `1`
(`Hopf.AdicQuasiBialgebra.ofBialgebra`), and the function algebras of finite monoids with a
normalised 3-cocycle (`Hopf.AdicQuasiBialgebra.ofCocycle`).
-/

open scoped TensorProduct

open AdicAlgebra

namespace Hopf

namespace AdicQuasiBialgebra

universe u v

variable {k : Type u} [CommRing k] (I : Ideal k) {H : Type v} [Ring H] [Algebra k H]

/-- A quasi-bialgebra structure for the completed tensor product is determined by its
comultiplication, counit and associator. -/
theorem ext_data {Q Q' : AdicQuasiBialgebra I H} (h₁ : Q.comul = Q'.comul)
    (h₂ : Q.counit = Q'.counit) (h₃ : Q.associator = Q'.associator) : Q = Q' := by
  cases Q
  cases Q'
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  rfl

section Algebraic

variable (Δ₀ : H →ₐ[k] H ⊗[k] H) (ε₀ : H →ₐ[k] k) (Φ₀ : ((H ⊗[k] H) ⊗[k] H)ˣ)

/-- Data over `k` with the laws of a quasi-bialgebra, as a quasi-bialgebra for the `I`-adically
completed tensor product: the comultiplication and the associator are read in the completions of
`H ⊗ H` and `(H ⊗ H) ⊗ H`. -/
noncomputable def ofAlgebraicData
    (h₁ : ∀ h, comulLast H Δ₀ (Δ₀ h) * Φ₀.val =
      Φ₀.val * Algebra.TensorProduct.map Δ₀ (AlgHom.id k H) (Δ₀ h))
    (h₂ : comulLast (H ⊗[k] H) Δ₀ Φ₀.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ₀ (AlgHom.id k H))
          (AlgHom.id k H) Φ₀.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) Φ₀.val *
        Algebra.TensorProduct.map (comulLast H Δ₀) (AlgHom.id k H) Φ₀.val * Φ₀.val ⊗ₜ[k] (1 : H))
    (h₃ : ∀ h, Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map ε₀ (AlgHom.id k H) (Δ₀ h)) = h)
    (h₄ : ∀ h, Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) ε₀ (Δ₀ h)) = h)
    (h₅ : Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε₀)) (AlgHom.id k H) Φ₀.val = 1) :
    AdicQuasiBialgebra I H where
  comul := (of I (H ⊗[k] H)).comp Δ₀
  counit := ε₀
  associator := Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀
  comul_associator h := (comul_associator_of_iff I Δ₀ Φ₀ h).2 (congrArg _ (h₁ h))
  pentagon := (pentagon_of_iff I Δ₀ Φ₀).2 (congrArg _ h₂)
  counit_comul h := (counit_comul_of_iff I Δ₀ ε₀ h).2 (congrArg _ (h₃ h))
  comul_counit h := (comul_counit_of_iff I Δ₀ ε₀ h).2 (congrArg _ (h₄ h))
  counit_associator := (counit_associator_of_iff I ε₀ Φ₀).2 (congrArg _ h₅)

/-- The twisted associator for the images in the completions of algebraic data and of an invertible
element `J` of `H ⊗ H` is the image of the twisted associator
`(1 ⊗ J)⁻¹ (id ⊗ Δ)(J)⁻¹ Φ (Δ ⊗ id)(J) (J ⊗ 1)`. -/
theorem twistAssociator_of_algebraicData (J : (H ⊗[k] H)ˣ) :
    (Units.map (oneTensor I H).toMonoidHom (Units.map (of I (H ⊗[k] H)).toMonoidHom J))⁻¹ *
        (Units.map (comulRight I H ((of I (H ⊗[k] H)).comp Δ₀)).toMonoidHom
          (Units.map (of I (H ⊗[k] H)).toMonoidHom J))⁻¹ *
        Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom Φ₀ *
        Units.map (comulLeft I ((of I (H ⊗[k] H)).comp Δ₀)).toMonoidHom
          (Units.map (of I (H ⊗[k] H)).toMonoidHom J) *
        Units.map (tensorOne I H).toMonoidHom (Units.map (of I (H ⊗[k] H)).toMonoidHom J) =
      Units.map (of I ((H ⊗[k] H) ⊗[k] H)).toMonoidHom
        ((Units.map (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
            H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
          (Units.map (comulLast H Δ₀).toMonoidHom J)⁻¹ * Φ₀ *
          Units.map (Algebra.TensorProduct.map Δ₀ (AlgHom.id k H)).toMonoidHom J *
          Units.map (Algebra.TensorProduct.includeLeft :
            H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) := by
  simp only [comulRight_of_comp, comulLeft_of_comp, tensorOne, oneTensor, units_map_map_of,
    map_mul, map_inv]

end Algebraic

/-- A bialgebra over `k` as a quasi-bialgebra for the `I`-adically completed tensor product,
with associator `1`. -/
noncomputable def ofBialgebra (H : Type v) [Ring H] [Bialgebra k H] : AdicQuasiBialgebra I H :=
  ofAlgebraicData I (Bialgebra.comulAlgHom k H) (Bialgebra.counitAlgHom k H) 1
    (fun h => by
      rw [Units.val_one, mul_one, one_mul]
      exact Coalgebra.coassoc_symm_apply (R := k) h)
    (by
      simp only [Units.val_one, map_one, mul_one, one_mul]
      rfl)
    (fun h => by
      have h1 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
          (Bialgebra.comulAlgHom k H h) = 1 ⊗ₜ[k] h :=
        Coalgebra.rTensor_counit_comul (R := k) h
      rw [h1]
      simp)
    (fun h => by
      have h1 : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
          (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 :=
        Coalgebra.lTensor_counit_comul (R := k) h
      rw [h1]
      simp)
    (by simp)

/-- The comultiplication of a bialgebra, for the completed tensor product, is its
comultiplication read in the completion of `H ⊗ H`. -/
theorem ofBialgebra_comul (H : Type v) [Ring H] [Bialgebra k H] :
    (ofBialgebra I H).comul = (of I (H ⊗[k] H)).comp (Bialgebra.comulAlgHom k H) :=
  rfl

/-- The associator of a bialgebra, for the completed tensor product, is `1`. -/
theorem ofBialgebra_associator (H : Type v) [Ring H] [Bialgebra k H] :
    (ofBialgebra I H).associator = 1 :=
  map_one _

section FunctionAlgebra

variable [Nontrivial k] {M : Type v} [Fintype M] [DecidableEq M] [Monoid M]
  (ω : M → M → M → kˣ)
  (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
  (hn : ∀ a c, ω a 1 c = 1) (j : M → M → kˣ)

/-- The function algebra of a finite monoid `M` with a normalised 3-cocycle `ω` with invertible
values, as a quasi-bialgebra for the `I`-adically completed tensor product:
`(Δ f)(a, b) = f (a * b)`, `ε f = f 1` and the associator has the values `ω a b c`. -/
noncomputable def ofCocycle : AdicQuasiBialgebra I (M → k) :=
  ofAlgebraicData I (FunAlg.comul k (· * ·)) (FunAlg.counit k 1) (FunAlg.unitThree ω)
    ((FunAlg.comul_associator_iff (· * ·) (FunAlg.unitThree ω)).2
      fun a b c => (mul_assoc a b c).symm)
    ((FunAlg.pentagon_iff (· * ·) (FunAlg.unitThree ω)).2 fun a b c d => by
      simp only [FunAlg.evalThree_unitThree]
      exact_mod_cast hω a b c d)
    ((FunAlg.counit_comul_iff (· * ·) 1).2 one_mul)
    ((FunAlg.comul_counit_iff (· * ·) 1).2 mul_one)
    ((FunAlg.counit_associator_iff 1 (FunAlg.unitThree ω)).2 fun a c => by
      simp only [FunAlg.evalThree_unitThree]
      exact Units.val_eq_one.2 (hn a c))

/-- The twisted associator of the function algebra of a finite monoid for the twist with the
values `j a b`, in the completion: it has the values
`j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)`. -/
theorem twistAssociator_ofCocycle :
    (Units.map (oneTensor I (M → k)).toMonoidHom
          (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)))⁻¹ *
        (Units.map (comulRight I (M → k) (ofCocycle I ω hω hn).comul).toMonoidHom
          (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)))⁻¹ *
        (ofCocycle I ω hω hn).associator *
        Units.map (comulLeft I (ofCocycle I ω hω hn).comul).toMonoidHom
          (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) *
        Units.map (tensorOne I (M → k)).toMonoidHom
          (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree fun a b c =>
          (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b) :=
  (twistAssociator_of_algebraicData I (FunAlg.comul k (· * ·)) (FunAlg.unitThree ω)
    (FunAlg.unitTwo j)).trans
    (congrArg (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom)
      (FunAlg.twist_unitThree (· * ·) ω j))

/-- The associator of the function algebra of a finite monoid with cocycle `ω`, in the
completion, is the image of the element with the values `ω a b c`. -/
theorem ofCocycle_associator :
    (ofCocycle I ω hω hn).associator =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitThree ω) :=
  rfl

omit [Nontrivial k] [Monoid M] in
/-- For the function algebra of a finite monoid, `1 ⊗̂ J` has the values `j b c` when `J` has
the values `j a b`. -/
theorem units_map_oneTensor_unitTwo :
    Units.map (oneTensor I (M → k)).toMonoidHom
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree fun _ b c => j b c) := by
  rw [oneTensor, units_map_map_of]
  exact congrArg _ (Units.ext (FunAlg.ext_evalThree fun a b c => by simp))

omit [Nontrivial k] [Monoid M] in
/-- For the function algebra of a finite monoid, `J ⊗̂ 1` has the values `j a b` when `J` has
the values `j a b`. -/
theorem units_map_tensorOne_unitTwo :
    Units.map (tensorOne I (M → k)).toMonoidHom
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree fun a b _ => j a b) := by
  rw [tensorOne, units_map_map_of]
  exact congrArg _ (Units.ext (FunAlg.ext_evalThree fun a b c => by simp))

/-- For the function algebra of a finite monoid, `(Δ ⊗̂ id)(J)` has the values `j (a * b) c`
when `J` has the values `j a b`. -/
theorem units_map_comulLeft_unitTwo :
    Units.map (comulLeft I (ofCocycle I ω hω hn).comul).toMonoidHom
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree fun a b c => j (a * b) c) := by
  change Units.map (comulLeft I ((of I _).comp (FunAlg.comul k (· * ·)))).toMonoidHom _ = _
  rw [comulLeft_of_comp, units_map_map_of]
  exact congrArg _ (Units.ext (FunAlg.ext_evalThree fun a b c => by simp))

/-- For the function algebra of a finite monoid, `(id ⊗̂ Δ)(J)` has the values `j a (b * c)`
when `J` has the values `j a b`. -/
theorem units_map_comulRight_unitTwo :
    Units.map (comulRight I (M → k) (ofCocycle I ω hω hn).comul).toMonoidHom
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)) =
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
        (FunAlg.unitThree fun a b c => j a (b * c)) := by
  change Units.map (comulRight I (M → k) ((of I _).comp (FunAlg.comul k (· * ·)))).toMonoidHom _
    = _
  rw [comulRight_of_comp, units_map_map_of]
  exact congrArg _ (Units.ext (FunAlg.ext_evalThree fun a b c => by simp))

/-- In the function algebra of a finite monoid, the element with the values `j a b` is
normalised on the left when `j 1 a = 1` for all `a`. -/
theorem map_lid_counit_unitTwo (h : ∀ a, j 1 a = 1) :
    map I ((Algebra.TensorProduct.lid k (M → k)).toAlgHom.comp
        (Algebra.TensorProduct.map (ofCocycle I ω hω hn).counit (AlgHom.id k (M → k))))
      (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val = 1 := by
  rw [coe_units_map_of, map_of, ← map_one (of I (M → k))]
  refine congrArg _ ((FunAlg.lid_map_counit_eq_one_iff 1 _).2 fun a => ?_)
  rw [FunAlg.evalTwo_unitTwo, h, Units.val_one]

/-- In the function algebra of a finite monoid, the element with the values `j a b` is
normalised on the right when `j a 1 = 1` for all `a`. -/
theorem map_rid_counit_unitTwo (h : ∀ a, j a 1 = 1) :
    map I ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (ofCocycle I ω hω hn).counit))
      (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val = 1 := by
  rw [coe_units_map_of, map_of, ← map_one (of I (M → k))]
  refine congrArg _ ((FunAlg.rid_map_counit_eq_one_iff 1 _).2 fun a => ?_)
  rw [FunAlg.evalTwo_unitTwo, h, Units.val_one]

/-- In the function algebra of a finite monoid, conjugation by the element with the values
`j a b` does not change the comultiplication, the algebra being commutative. -/
theorem conj_comul_unitTwo (x : M → k) :
    (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j))⁻¹.val *
        (ofCocycle I ω hω hn).comul x *
        (Units.map (of I ((M → k) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitTwo j)).val =
      (ofCocycle I ω hω hn).comul x := by
  change of I _ (FunAlg.unitTwo j)⁻¹.val * of I _ (FunAlg.comul k (· * ·) x) *
    of I _ (FunAlg.unitTwo j).val = of I _ (FunAlg.comul k (· * ·) x)
  rw [← map_mul, ← map_mul, FunAlg.units_inv_mul_mul]

omit [Nontrivial k] [Monoid M] in
/-- When the threefold tensor power of the function algebra is separated, the image in its
completion of the element with the invertible values `w a b c` determines these values. -/
theorem units_map_of_unitThree_injective [IsHausdorff I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))] :
    Function.Injective fun w : M → M → M → kˣ =>
      Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom (FunAlg.unitThree w) :=
  fun _ _ h => FunAlg.unitThree_injective
    (Units.ext (of_injective I _ (congrArg Units.val h)))

end FunctionAlgebra

end AdicQuasiBialgebra

end Hopf
