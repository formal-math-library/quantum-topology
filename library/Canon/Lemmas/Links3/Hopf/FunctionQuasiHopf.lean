/-
Quasitriangular quasi-Hopf algebras of functions on a finite commutative group.
-/
import Canon.Hopf.QuasitriangularQuasiHopf
import Canon.Lemmas.Hopf.AbelianCocycle
import Canon.Lemmas.Hopf.AdicQuasiBialgebra

/-!
# Functions on a finite commutative group

The functions on a finite commutative group `G`, with the values `ω(a, b, c)` and `r(a, b)` of an
abelian 3-cocycle as associator and R-matrix, form a quasitriangular quasi-Hopf algebra.  For the
cyclic group of order three there is one whose associator is not `1`.
-/

open scoped TensorProduct

namespace Published3

namespace FunctionQuasiHopf

open AdicAlgebra Hopf

variable {k : Type*} [CommRing k] [Nontrivial k] (I : Ideal k) {G : Type*} [Fintype G]
  [DecidableEq G] [CommGroup G] (ω : G → G → G → kˣ)
  (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
  (hn : ∀ a c, ω a 1 c = 1) (r : G → G → kˣ)

/-- The antipode of the functions on a finite group with the associator of values `ω`. -/
theorem exists_antipode :
    ∃ (S : (G → k) →ₗ[k] G → k) (α β : G → k),
      S 1 = 1 ∧ (∀ a b, S (a * b) = S b * S a) ∧
      (∀ a, mapLinear I (mulInsertTwo S α LinearMap.id)
        ((AdicQuasiBialgebra.ofCocycle I ω hω hn).comul a) =
          of I _ ((AdicQuasiBialgebra.ofCocycle I ω hω hn).counit a • α)) ∧
      (∀ a, mapLinear I (mulInsertTwo LinearMap.id β S)
        ((AdicQuasiBialgebra.ofCocycle I ω hω hn).comul a) =
          of I _ ((AdicQuasiBialgebra.ofCocycle I ω hω hn).counit a • β)) ∧
      mapLinear I (mulInsertThree LinearMap.id β S α LinearMap.id)
        (AdicQuasiBialgebra.ofCocycle I ω hω hn).associator.val = 1 ∧
      mapLinear I (mulInsertThree S α LinearMap.id β S)
        (AdicQuasiBialgebra.ofCocycle I ω hω hn).associator⁻¹.val = 1 ∧
      Function.Bijective S := by
  have hl : ∀ c d, ω 1 c d = 1 := fun c d => by
    have h := hω 1 1 c d
    simp only [one_mul, hn, mul_one] at h
    exact mul_eq_left.1 h.symm
  have hr : ∀ a b, ω a b 1 = 1 := fun a b => by
    have h := hω a b 1 1
    simp only [one_mul, hn, mul_one] at h
    exact mul_eq_left.1 h.symm
  have key : ∀ g, (ω g⁻¹ g g⁻¹)⁻¹ * (ω g g⁻¹ g)⁻¹ = 1 := fun g => by
    have h := hω g g⁻¹ g g⁻¹
    rw [mul_inv_cancel, inv_mul_cancel, hn, hl, hr, mul_one, mul_one] at h
    rw [← mul_inv, ← h, inv_one]
  refine ⟨(FunAlg.pull k fun g : G => g⁻¹).toLinearMap, fun g => ((ω g g⁻¹ g)⁻¹ : kˣ), 1,
    map_one (FunAlg.pull k fun g : G => g⁻¹), fun a b => ?_, fun f => ?_, fun f => ?_, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact map_mul (FunAlg.pull k fun g : G => g⁻¹) b a
  · exact (mapLinear_of I _ _).trans (congrArg (of I _)
      ((FunAlg.antipode_left_iff (· * ·) 1 _ _).2 (fun g => Or.inl (inv_mul_cancel g)) f))
  · exact (mapLinear_of I _ _).trans (congrArg (of I _)
      ((FunAlg.antipode_right_iff (· * ·) 1 _ _).2 (fun g => Or.inl (mul_inv_cancel g)) f))
  · refine (mapLinear_of I _ (FunAlg.unitThree ω).val).trans
      ((congrArg (of I _) ((FunAlg.antipode_associator_iff _ _ _ _).2 fun g => ?_)).trans
        (map_one _))
    rw [FunAlg.evalThree_unitThree, Pi.one_apply, mul_one, Units.mul_inv]
  · refine (mapLinear_of I _ (FunAlg.unitThree ω)⁻¹.val).trans
      ((congrArg (of I _) ((FunAlg.antipode_associator_inv_iff _ _ _ _).2 fun g => ?_)).trans
        (map_one _))
    rw [FunAlg.evalThree_unitThree_inv, Pi.one_apply, mul_one]
    simpa using congrArg Units.val (key g)
  · have h : Function.Involutive (FunAlg.pull k fun g : G => g⁻¹) :=
      fun f => funext fun g => congrArg f (inv_inv g)
    exact h.bijective

/-- The functions on a finite commutative group, with the associator and the R-matrix whose values
are an abelian 3-cocycle `(ω, r)`, as a quasitriangular quasi-Hopf algebra. -/
noncomputable def quasiHopf
    (h₁ : ∀ a b c, r (a * b) c = ω c a b * r a c * (ω a c b)⁻¹ * r b c * ω a b c)
    (h₂ : ∀ a b c, r a (b * c) = (ω b c a)⁻¹ * r a c * ω b a c * r a b * (ω a b c)⁻¹) :
    QuasitriangularQuasiHopfAlgebra I (G → k) :=
  { AdicQuasiBialgebra.ofCocycle I ω hω hn with
    exists_antipode := exists_antipode I ω hω hn
    rMatrix := Units.map (of I _).toMonoidHom (FunAlg.unitTwo r)
    rMatrix_comul := fun f => by
      change of I _ (FunAlg.unitTwo r).val * of I _ (FunAlg.comul k (· * ·) f) =
        map I _ (of I _ (FunAlg.comul k (· * ·) f)) * of I _ (FunAlg.unitTwo r).val
      rw [map_of, ← map_mul, ← map_mul]
      exact congrArg _ ((FunAlg.mul_comul_iff (· * ·) _).2 mul_comm f)
    hexagon_fst := by
      change comulLeft I ((of I _).comp (FunAlg.comul k (· * ·))) (of I _ (FunAlg.unitTwo r).val) =
        map I _ (of I _ (FunAlg.unitThree ω).val) * map I _ (of I _ (FunAlg.unitTwo r).val) *
          map I _ (of I _ (FunAlg.unitThree ω)⁻¹.val) *
          oneTensor I _ (of I _ (FunAlg.unitTwo r).val) * of I _ (FunAlg.unitThree ω).val
      simp only [comulLeft_of_comp, oneTensor, map_of]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      refine congrArg (of I _) ((FunAlg.hexagon_fst_iff (· * ·) (FunAlg.unitThree ω)
        (FunAlg.unitTwo r)).2 fun a b c => ?_)
      simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
        FunAlg.evalThree_unitThree_inv, h₁ a b c, Units.val_mul]
    hexagon_snd := by
      change comulRight I _ ((of I _).comp (FunAlg.comul k (· * ·)))
          (of I _ (FunAlg.unitTwo r).val) =
        map I _ (of I _ (FunAlg.unitThree ω)⁻¹.val) * map I _ (of I _ (FunAlg.unitTwo r).val) *
          map I _ (of I _ (FunAlg.unitThree ω).val) *
          tensorOne I _ (of I _ (FunAlg.unitTwo r).val) * of I _ (FunAlg.unitThree ω)⁻¹.val
      simp only [comulRight_of_comp, tensorOne, map_of]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      refine congrArg (of I _) ((FunAlg.hexagon_snd_iff (· * ·) (FunAlg.unitThree ω)
        (FunAlg.unitTwo r)).2 fun a b c => ?_)
      simp only [FunAlg.evalTwo_unitTwo, FunAlg.evalThree_unitThree,
        FunAlg.evalThree_unitThree_inv, h₂ a b c, Units.val_mul] }

/-- An associator of the functions on a finite group is `1` only if its values are, the tensor
powers not being completed. -/
theorem eq_one_of_associator_eq_one
    (h : (AdicQuasiBialgebra.ofCocycle ⊥ ω hω hn).associator = 1) (a b c : G) : ω a b c = 1 := by
  have e := congrArg Units.val h
  rw [AdicQuasiBialgebra.ofCocycle_associator, AdicAlgebra.coe_units_map_of, Units.val_one,
    ← map_one (of ⊥ _)] at e
  have e' := congrArg (FunAlg.evalThree k a b c) (of_injective ⊥ _ e)
  rw [FunAlg.evalThree_one, FunAlg.evalThree_unitThree] at e'
  exact Units.val_eq_one.1 e'

/-- Over the rational numbers there is a quasitriangular quasi-Hopf algebra whose associator is not
`1`: the functions on the cyclic group of order three, with the associator of values
`cocycleThree 2`. -/
theorem exists_associator_ne_one :
    ∃ T : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Multiplicative (ZMod 3) → ℚ),
      T.associator ≠ 1 := by
  refine ⟨quasiHopf ⊥ (FunAlg.cocycleThree (Units.mk0 2 two_ne_zero))
    (FunAlg.cocycleThree_cocycle _) (FunAlg.cocycleThree_normalised _)
    (FunAlg.braidThree (Units.mk0 2 two_ne_zero)) (FunAlg.braidThree_hexagon_fst _)
    (FunAlg.braidThree_hexagon_snd _), fun h => ?_⟩
  have e := congrArg Units.val (eq_one_of_associator_eq_one (k := ℚ) (G := Multiplicative (ZMod 3))
    (FunAlg.cocycleThree (Units.mk0 2 two_ne_zero)) (FunAlg.cocycleThree_cocycle _)
    (FunAlg.cocycleThree_normalised _) h (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
  rw [FunAlg.cocycleThree_ofAdd_one] at e
  norm_num at e

end FunctionQuasiHopf

end Published3
