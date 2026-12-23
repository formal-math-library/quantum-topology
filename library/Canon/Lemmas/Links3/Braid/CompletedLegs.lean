/-
Legs in the factors of a completed tensor power.
-/
import Canon.Hadic.Core
import Canon.Lemmas.Hadic.Completion
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Legs in the factors of a completed tensor power

Let `A` be an algebra over a power series ring. An element of the completed tensor product `A ⊗̂ A`
may be placed in any two different factors of a completed tensor power of `A`, and the permutations
act on the completed tensor power by permutations of its factors.

## Main definitions

* `Published3.completedLegs h`: the algebra map from `A ⊗̂ A` that places the two legs.
* `Published3.permuteLegs`, `Published3.permuteUnits`: the action of the permutations on a completed
  tensor power and on its units.

## Main statements

* `Published3.permuteLegs_completedLegs`: permutations move the legs.
* `Published3.commute_completedLegs`: elements with legs in disjoint pairs of factors commute.
-/

noncomputable section

namespace Published3

open PowerSeries TensorProduct

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

/-- The algebra map from `A ⊗̂ A` to a completed tensor power that takes `a ⊗ b` to the element with
`a` in the factor `i`, `b` in the factor `j` and `1` in the other factors. -/
def completedLegs {i j : Fin n} (h : i ≠ j) :
    Hadic.completedTensor k A A →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  Hadic.completionMap k (Algebra.TensorProduct.lift
    (PiTensorProduct.singleAlgHom (A := fun _ => A) i)
    (PiTensorProduct.singleAlgHom (A := fun _ => A) j)
    fun a b => (Pi.mulSingle_commute (f := fun _ => A) h a b).tprod)

/-- The permutation `π` of the factors of a tensor power. It moves the factor `i` to the place
`π i`. -/
def permuteFactors (π : Equiv.Perm (Fin n)) :
    (⨂[k⟦X⟧] _ : Fin n, A) →ₐ[k⟦X⟧] ⨂[k⟦X⟧] _ : Fin n, A :=
  PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod k⟦X⟧).domDomCongr π.symm) rfl
    fun _ _ => (PiTensorProduct.tprod_mul_tprod _ _).symm

theorem permuteFactors_tprod (π : Equiv.Perm (Fin n)) (x : Fin n → A) :
    permuteFactors π (PiTensorProduct.tprod k⟦X⟧ x) = PiTensorProduct.tprod k⟦X⟧ (x ∘ π.symm) := by
  exact PiTensorProduct.lift.tprod x

/-- The action of the permutations on a completed tensor power by permutations of its factors. -/
def permuteLegs :
    Equiv.Perm (Fin n) →* (Hadic.completedPower k A n →ₐ[k⟦X⟧] Hadic.completedPower k A n) where
  toFun π := Hadic.completionMap k (permuteFactors π)
  map_one' := by
    refine Eq.trans ?_ (Hadic.completionMap_id k)
    congr 1
    refine AlgHom.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    exact permuteFactors_tprod 1 x
  map_mul' π ρ := by
    refine Eq.trans ?_ (Hadic.completionMap_comp k (permuteFactors π) (permuteFactors ρ))
    congr 1
    refine AlgHom.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun x => ?_))
    exact (permuteFactors_tprod _ x).trans
      ((congrArg (permuteFactors π) (permuteFactors_tprod ρ x)).trans
        (permuteFactors_tprod π _)).symm

/-- The action of the permutations on the units of a completed tensor power. -/
def permuteUnits : Equiv.Perm (Fin n) →* MulAut (Hadic.completedPower k A n)ˣ where
  toFun π := MonoidHom.toMulEquiv
    (Units.map (permuteLegs (k := k) (A := A) π).toMonoidHom)
    (Units.map (permuteLegs (k := k) (A := A) π⁻¹).toMonoidHom)
    (MonoidHom.ext fun u => Units.ext <| by
      have h := AlgHom.congr_fun (map_mul (permuteLegs (k := k) (A := A)) π⁻¹ π) u
      rw [inv_mul_cancel, map_one] at h
      exact h.symm)
    (MonoidHom.ext fun u => Units.ext <| by
      have h := AlgHom.congr_fun (map_mul (permuteLegs (k := k) (A := A)) π π⁻¹) u
      rw [mul_inv_cancel, map_one] at h
      exact h.symm)
  map_one' := MulEquiv.ext fun u => Units.ext <|
    AlgHom.congr_fun (map_one (permuteLegs (k := k) (A := A))) (u : Hadic.completedPower k A n)
  map_mul' π ρ := MulEquiv.ext fun u => Units.ext <|
    AlgHom.congr_fun (map_mul (permuteLegs (k := k) (A := A)) π ρ) (u : Hadic.completedPower k A n)

theorem coe_permuteUnits (π : Equiv.Perm (Fin n)) (u : (Hadic.completedPower k A n)ˣ) :
    (permuteUnits π u : Hadic.completedPower k A n) =
      permuteLegs π (u : Hadic.completedPower k A n) :=
  rfl

theorem permuteLegs_toCompletion (π : Equiv.Perm (Fin n)) (x : ⨂[k⟦X⟧] _ : Fin n, A) :
    permuteLegs π (Hadic.toCompletion k _ x) = Hadic.toCompletion k _ (permuteFactors π x) :=
  Hadic.completionMap_toCompletion k (permuteFactors π) x

/-- The value at a pure tensor. -/
theorem completedLegs_tmul {i j : Fin n} (h : i ≠ j) (a b : A) :
    completedLegs h (Hadic.tmul k a b) = Hadic.toCompletion k _
      (PiTensorProduct.tprod k⟦X⟧ (Pi.mulSingle i a * Pi.mulSingle j b)) := by
  rw [completedLegs, Hadic.tmul, Hadic.completionMap_toCompletion]
  refine congrArg _ ((Algebra.TensorProduct.lift_tmul _ _ _ a b).trans ?_)
  exact PiTensorProduct.tprod_mul_tprod _ _

/-- Permutations move the legs. -/
theorem permuteLegs_completedLegs (π : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j)
    (x : Hadic.completedTensor k A A) :
    permuteLegs π (completedLegs h x) = completedLegs (π.injective.ne h) x := by
  refine LinearMap.congr_fun (f := ((permuteLegs π).comp (completedLegs h)).toLinearMap)
    (g := (completedLegs (π.injective.ne h)).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun a b => ?_) x
  refine (congrArg (permuteLegs π) (completedLegs_tmul h a b)).trans
    (Eq.trans ?_ (completedLegs_tmul (π.injective.ne h) a b).symm)
  rw [permuteLegs_toCompletion, permuteFactors_tprod]
  congr 2 with l
  simp [Pi.mulSingle_apply, Equiv.symm_apply_eq]

/-- Permutations move the legs, with names for the new places. -/
theorem permuteLegs_completedLegs_of_eq (π : Equiv.Perm (Fin n)) {i j i' j' : Fin n} (h : i ≠ j)
    (h' : i' ≠ j') (hi : π i = i') (hj : π j = j') (x : Hadic.completedTensor k A A) :
    permuteLegs π (completedLegs h x) = completedLegs h' x := by
  subst hi hj
  exact permuteLegs_completedLegs π h x

/-- Elements with legs in disjoint pairs of factors commute. -/
theorem commute_completedLegs {i j l m : Fin n} (hij : i ≠ j) (hlm : l ≠ m) (hil : i ≠ l)
    (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (x y : Hadic.completedTensor k A A) :
    Commute (completedLegs hij x) (completedLegs hlm y) := by
  refine LinearMap.congr_fun
    (f := (LinearMap.mulRight k⟦X⟧ (completedLegs hlm y)).comp (completedLegs hij).toLinearMap)
    (g := (LinearMap.mulLeft k⟦X⟧ (completedLegs hlm y)).comp (completedLegs hij).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun a b => ?_) x
  refine LinearMap.congr_fun
    (f := (LinearMap.mulLeft k⟦X⟧ (completedLegs hij (Hadic.tmul k a b))).comp
      (completedLegs hlm).toLinearMap)
    (g := (LinearMap.mulRight k⟦X⟧ (completedLegs hij (Hadic.tmul k a b))).comp
      (completedLegs hlm).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun c d => ?_) y
  have h {p q : Fin n} (hpq : p ≠ q) (x y : A) :
      Commute (Pi.mulSingle p x : Fin n → A) (Pi.mulSingle q y) :=
    Pi.mulSingle_commute (f := fun _ => A) hpq x y
  have h1 := (((h hil a c).mul_right (h him a d)).mul_left
    ((h hjl b c).mul_right (h hjm b d))).tprod (R := k⟦X⟧)
  have h2 := h1.map (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A))
  rw [← completedLegs_tmul hij, ← completedLegs_tmul hlm] at h2
  exact h2

/-- Exchange of the legs. -/
theorem completedLegs_comm {i j : Fin n} (h : i ≠ j) (x : Hadic.completedTensor k A A) :
    completedLegs h (Hadic.completedTensorComm k A A x) = completedLegs h.symm x := by
  refine LinearMap.congr_fun
    (f := ((completedLegs h).comp (Hadic.completedTensorComm k A A)).toLinearMap)
    (g := (completedLegs h.symm).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun a b => ?_) x
  refine (completedLegs_tmul h b a).trans (Eq.trans ?_ (completedLegs_tmul h.symm a b).symm)
  rw [(Pi.mulSingle_commute (f := fun _ => A) h b a).eq]

/-- The algebra map from `A` to a completed tensor power that puts an element in the factor `i`. -/
def completedLeg (i : Fin n) : A →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  (Hadic.toCompletion k _).comp (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) i)

/-- The two legs of a pure tensor. -/
theorem completedLegs_tmul_eq_mul {i j : Fin n} (h : i ≠ j) (a b : A) :
    completedLegs h (Hadic.tmul k a b) = completedLeg i a * completedLeg j b := by
  refine (completedLegs_tmul h a b).trans
    (Eq.trans ?_ (map_mul (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)) _ _))
  exact congrArg _ (PiTensorProduct.tprod_mul_tprod _ _).symm

/-- Elements in different factors commute. -/
theorem commute_completedLeg {i j : Fin n} (h : i ≠ j) (a b : A) :
    Commute (completedLeg i a : Hadic.completedPower k A n) (completedLeg j b) :=
  ((Pi.mulSingle_commute (f := fun _ => A) h a b).tprod (R := k⟦X⟧)).map
    (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A))

/-- An element with two legs commutes with an element in a third factor. -/
theorem commute_completedLegs_completedLeg {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (x : Hadic.completedTensor k A A) (a : A) :
    Commute (completedLegs hij x) (completedLeg l a) := by
  refine LinearMap.congr_fun
    (f := (LinearMap.mulRight k⟦X⟧ (completedLeg l a)).comp (completedLegs hij).toLinearMap)
    (g := (LinearMap.mulLeft k⟦X⟧ (completedLeg l a)).comp (completedLegs hij).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun b c => ?_) x
  have h := (commute_completedLeg (k := k) hil b a).mul_left (commute_completedLeg hjl c a)
  rw [← completedLegs_tmul_eq_mul hij] at h
  exact h

private theorem exists_completedTensorLift {B D E : Type*} [Ring B] [Ring D] [Ring E]
    [Algebra k⟦X⟧ B] [Algebra k⟦X⟧ D] [Algebra k⟦X⟧ E] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) E]
    (f : B →ₐ[k⟦X⟧] E) (g : D →ₐ[k⟦X⟧] E) (h : ∀ b d, Commute (f b) (g d)) :
    ∃ Φ : Hadic.completedTensor k B D →ₐ[k⟦X⟧] E, ∀ b d, Φ (Hadic.tmul k b d) = f b * g d :=
  ⟨_, Hadic.completedTensorLift_tmul k f g h⟩

private theorem map_yangBaxter {B E : Type*} [Ring B] [Ring E] [Algebra k⟦X⟧ B] [Algebra k⟦X⟧ E]
    (f : B →ₐ[k⟦X⟧] E) {a b c : B} {x y z : E} (h : a * (b * c) = c * b * a) (ha : f a = x)
    (hb : f b = y) (hc : f c = z) : x * y * z = z * y * x := by
  have h1 := congrArg f h
  rwa [map_mul, map_mul, map_mul, map_mul, ha, hb, hc, ← mul_assoc] at h1

section YangBaxter

variable {i j l : Fin n} (hij : i ≠ j)
  {Φ : Hadic.completedTensor k (Hadic.completedTensor k A A) A →ₐ[k⟦X⟧] Hadic.completedPower k A n}
  (hΦ : ∀ x a, Φ (Hadic.tmul k x a) = completedLegs hij x * completedLeg l a)

include hΦ

private theorem map_completedTensorMap_inl (hil : i ≠ l) (x : Hadic.completedTensor k A A) :
    Φ (Hadic.completedTensorMap k (Hadic.inl k A A) (AlgHom.id k⟦X⟧ A) x) =
      completedLegs hil x := by
  refine LinearMap.congr_fun
    (f := (Φ.comp (Hadic.completedTensorMap k (Hadic.inl k A A) (AlgHom.id k⟦X⟧ A))).toLinearMap)
    (g := (completedLegs hil).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun a b => ?_) x
  refine (hΦ (Hadic.inl k A A a) b).trans ?_
  refine (congrArg (· * completedLeg l b) (completedLegs_tmul_eq_mul hij a 1)).trans ?_
  rw [map_one, mul_one]
  exact (completedLegs_tmul_eq_mul hil a b).symm

private theorem map_completedTensorMap_inr (hjl : j ≠ l) (x : Hadic.completedTensor k A A) :
    Φ (Hadic.completedTensorMap k (Hadic.inr k A A) (AlgHom.id k⟦X⟧ A) x) =
      completedLegs hjl x := by
  refine LinearMap.congr_fun
    (f := (Φ.comp (Hadic.completedTensorMap k (Hadic.inr k A A) (AlgHom.id k⟦X⟧ A))).toLinearMap)
    (g := (completedLegs hjl).toLinearMap)
    (Hadic.completedTensor_linearMap_ext k fun a b => ?_) x
  refine (hΦ (Hadic.inr k A A a) b).trans ?_
  refine (congrArg (· * completedLeg l b) (completedLegs_tmul_eq_mul hij 1 a)).trans ?_
  rw [map_one, one_mul]
  exact (completedLegs_tmul_eq_mul hjl a b).symm

end YangBaxter

/-- The Yang–Baxter equation in `(A ⊗̂ A) ⊗̂ A` gives that in any three factors of a completed
tensor power. -/
theorem completedLegs_yangBaxter {R : Hadic.completedTensor k A A}
    (hR : Hadic.inl k (Hadic.completedTensor k A A) A R *
        (Hadic.completedTensorMap k (Hadic.inl k A A) (AlgHom.id k⟦X⟧ A) R *
          Hadic.completedTensorMap k (Hadic.inr k A A) (AlgHom.id k⟦X⟧ A) R) =
      Hadic.completedTensorMap k (Hadic.inr k A A) (AlgHom.id k⟦X⟧ A) R *
          Hadic.completedTensorMap k (Hadic.inl k A A) (AlgHom.id k⟦X⟧ A) R *
        Hadic.inl k (Hadic.completedTensor k A A) A R)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    completedLegs hij R * completedLegs hil R * completedLegs hjl R =
      completedLegs hjl R * completedLegs hil R * completedLegs hij R := by
  obtain ⟨Φ, hΦ⟩ := exists_completedTensorLift (completedLegs (k := k) (A := A) hij)
    (completedLeg l) (fun x a => commute_completedLegs_completedLeg hij hil hjl x a)
  exact map_yangBaxter Φ hR ((hΦ R 1).trans (by rw [map_one, mul_one]))
    (map_completedTensorMap_inl hij hΦ hil R) (map_completedTensorMap_inr hij hΦ hjl R)

end Published3

end
