/-
The laws of a quasi-bialgebra in completed tensor powers, for the functions on a finite set.
-/
import Canon.Lemmas.Hopf.AdicLaws
import Canon.Lemmas.Hopf.FunAlg

/-!
# The laws of a quasi-bialgebra in completed tensor powers, for a function algebra

Let `M` be a finite set with a binary operation `m` and an element `e`, and let `ω` be a
function of three arguments on `M` with invertible values in `k`. On the algebra of functions
`M → k` take the comultiplication `(Δ f)(a, b) = f (m a b)`, the counit `f ↦ f e` and the
element of the threefold tensor power with the values `ω a b c`, and read them in the `I`-adic
completions of the tensor powers. Each law of a quasi-bialgebra then follows from a property of
`m`, `e` and `ω`, and is equivalent to it when the tensor powers are separated, as for `I = ⊥`:

* quasi-coassociativity: `m` is associative;
* the pentagon identity: `ω a b (m c d) * ω (m a b) c d = ω b c d * ω a (m b c) d * ω a b c`;
* the counit laws: `m e a = a` and `m a e = a`;
* the normalisation of the associator: `ω a e c = 1`.
-/

namespace AdicAlgebra

open scoped TensorProduct

open Hopf

set_option maxSynthPendingDepth 2

variable {k : Type*} [CommRing k] (I : Ideal k) {M : Type*} [Fintype M] [DecidableEq M]
  (m : M → M → M) (e : M) (ω : M → M → M → kˣ)

/-- Quasi-coassociativity for the function algebra, in the completed tensor cube, when `m` is
associative. -/
theorem funAlg_comul_associator [Nontrivial k] (h : ∀ a b c, m a (m b c) = m (m a b) c)
    (f : M → k) :
    comulRight I (M → k) ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
          ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) *
        (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
          (FunAlg.unitThree ω)).val =
      (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
          (FunAlg.unitThree ω)).val *
        comulLeft I ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
          ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) :=
  (comul_associator_of_iff I _ _ f).2
    (congrArg _ ((FunAlg.comul_associator_iff m (FunAlg.unitThree ω)).2 h f))

/-- Quasi-coassociativity for the function algebra, in the completed tensor cube, says that
`m` is associative, when the tensor cube is separated. -/
theorem funAlg_comul_associator_iff [Nontrivial k]
    [IsHausdorff I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))] :
    (∀ f : M → k,
      comulRight I (M → k) ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
            ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) *
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val =
        (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val *
          comulLeft I ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
            ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f)) ↔
      ∀ a b c, m a (m b c) = m (m a b) c :=
  ⟨fun h => (FunAlg.comul_associator_iff m (FunAlg.unitThree ω)).1 fun f =>
      of_injective I _ ((comul_associator_of_iff I _ _ f).1 (h f)),
    fun h f => funAlg_comul_associator I m ω h f⟩

/-- The pentagon identity for the function algebra, in the completed fourfold tensor power,
when `ω` is a cocycle for `m`. -/
theorem funAlg_pentagon
    (h : ∀ a b c d, ω a b (m c d) * ω (m a b) c d = ω b c d * ω a (m b c) d * ω a b c) :
    comulRight I ((M → k) ⊗[k] (M → k))
          ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val *
        tensorMap I ((comulLeft I ((of I ((M → k) ⊗[k] (M → k))).comp
            (FunAlg.comul k m))).comp (of I ((M → k) ⊗[k] (M → k)))) (of I (M → k))
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
          (AlgHom.id k (M → k))) (AlgHom.id k (M → k)))
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val *
        tensorMap I ((comulRight I (M → k) ((of I ((M → k) ⊗[k] (M → k))).comp
            (FunAlg.comul k m))).comp (of I ((M → k) ⊗[k] (M → k)))) (of I (M → k))
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val *
        map I (Algebra.TensorProduct.includeLeft :
          ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k) →ₐ[k]
            (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k))
          (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
            (FunAlg.unitThree ω)).val :=
  (pentagon_of_iff I _ _).2 (congrArg _ ((FunAlg.pentagon_iff m (FunAlg.unitThree ω)).2
    fun a b c d => by
      simp only [FunAlg.evalThree_unitThree]
      exact_mod_cast h a b c d))

/-- The pentagon identity for the function algebra, in the completed fourfold tensor power,
says that `ω` is a cocycle for `m`, when the fourfold tensor power is separated. -/
theorem funAlg_pentagon_iff
    [IsHausdorff I ((((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k))] :
    comulRight I ((M → k) ⊗[k] (M → k))
            ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m))
            (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
              (FunAlg.unitThree ω)).val *
          tensorMap I ((comulLeft I ((of I ((M → k) ⊗[k] (M → k))).comp
              (FunAlg.comul k m))).comp (of I ((M → k) ⊗[k] (M → k)))) (of I (M → k))
            (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
              (FunAlg.unitThree ω)).val =
        map I (Algebra.TensorProduct.map (Algebra.TensorProduct.map
            (Algebra.TensorProduct.includeRight : (M → k) →ₐ[k] (M → k) ⊗[k] (M → k))
            (AlgHom.id k (M → k))) (AlgHom.id k (M → k)))
            (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
              (FunAlg.unitThree ω)).val *
          tensorMap I ((comulRight I (M → k) ((of I ((M → k) ⊗[k] (M → k))).comp
              (FunAlg.comul k m))).comp (of I ((M → k) ⊗[k] (M → k)))) (of I (M → k))
            (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
              (FunAlg.unitThree ω)).val *
          map I (Algebra.TensorProduct.includeLeft :
            ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k) →ₐ[k]
              (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) ⊗[k] (M → k))
            (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
              (FunAlg.unitThree ω)).val ↔
      ∀ a b c d, ω a b (m c d) * ω (m a b) c d = ω b c d * ω a (m b c) d * ω a b c :=
  ⟨fun h a b c d => by
      have h' := (FunAlg.pentagon_iff m (FunAlg.unitThree ω)).1
        (of_injective I _ ((pentagon_of_iff I _ _).1 h)) a b c d
      simp only [FunAlg.evalThree_unitThree] at h'
      exact_mod_cast h',
    funAlg_pentagon I m ω⟩

/-- The left counit law for the function algebra, in the completion, when `e` is a left
identity for `m`. -/
theorem funAlg_counit_comul [Nontrivial k] (h : ∀ a, m e a = a) (f : M → k) :
    map I ((Algebra.TensorProduct.lid k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (FunAlg.counit k e) (AlgHom.id k (M → k))))
        ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) = of I (M → k) f :=
  (counit_comul_of_iff I _ _ f).2 (congrArg _ ((FunAlg.counit_comul_iff m e).2 h f))

/-- The left counit law for the function algebra, in the completion, says that `e` is a left
identity for `m`, when the function algebra is separated. -/
theorem funAlg_counit_comul_iff [Nontrivial k] [IsHausdorff I (M → k)] :
    (∀ f : M → k, map I ((Algebra.TensorProduct.lid k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (FunAlg.counit k e) (AlgHom.id k (M → k))))
        ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) = of I (M → k) f) ↔
      ∀ a, m e a = a :=
  ⟨fun h => (FunAlg.counit_comul_iff m e).1 fun f =>
      of_injective I _ ((counit_comul_of_iff I _ _ f).1 (h f)),
    fun h f => funAlg_counit_comul I m e h f⟩

/-- The right counit law for the function algebra, in the completion, when `e` is a right
identity for `m`. -/
theorem funAlg_comul_counit [Nontrivial k] (h : ∀ a, m a e = a) (f : M → k) :
    map I ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (FunAlg.counit k e)))
        ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) = of I (M → k) f :=
  (comul_counit_of_iff I _ _ f).2 (congrArg _ ((FunAlg.comul_counit_iff m e).2 h f))

/-- The right counit law for the function algebra, in the completion, says that `e` is a
right identity for `m`, when the function algebra is separated. -/
theorem funAlg_comul_counit_iff [Nontrivial k] [IsHausdorff I (M → k)] :
    (∀ f : M → k, map I ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (FunAlg.counit k e)))
        ((of I ((M → k) ⊗[k] (M → k))).comp (FunAlg.comul k m) f) = of I (M → k) f) ↔
      ∀ a, m a e = a :=
  ⟨fun h => (FunAlg.comul_counit_iff m e).1 fun f =>
      of_injective I _ ((comul_counit_of_iff I _ _ f).1 (h f)),
    fun h f => funAlg_comul_counit I m e h f⟩

/-- The normalisation of the associator of the function algebra, in the completed tensor
square, when `ω a e c = 1`. -/
theorem funAlg_counit_associator (h : ∀ a c, ω a e c = 1) :
    map I (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (FunAlg.counit k e)))
          (AlgHom.id k (M → k)))
        (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
          (FunAlg.unitThree ω)).val = 1 :=
  (counit_associator_of_iff I _ _).2 (congrArg _
    ((FunAlg.counit_associator_iff e (FunAlg.unitThree ω)).2 fun a c => by
      rw [FunAlg.evalThree_unitThree, h, Units.val_one]))

/-- The normalisation of the associator of the function algebra, in the completed tensor
square, says that `ω a e c = 1`, when the tensor square is separated. -/
theorem funAlg_counit_associator_iff [IsHausdorff I ((M → k) ⊗[k] (M → k))] :
    map I (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (M → k)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (M → k)) (FunAlg.counit k e)))
          (AlgHom.id k (M → k)))
        (Units.map (of I (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))).toMonoidHom
          (FunAlg.unitThree ω)).val = 1 ↔
      ∀ a c, ω a e c = 1 :=
  ⟨fun h a c => by
      have h' := (FunAlg.counit_associator_iff e (FunAlg.unitThree ω)).1
        (of_injective I _ ((counit_associator_of_iff I _ _).1 h)) a c
      rw [FunAlg.evalThree_unitThree] at h'
      exact Units.val_eq_one.1 h',
    funAlg_counit_associator I e ω⟩

end AdicAlgebra
