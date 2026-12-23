/-
The universal property of the Weyl modules of a restricted quantum group over any commutative
ring.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralKernel
import Canon.Lemmas.Tilting.Ribbon.WeylUniversal

/-!
# The universal property of Weyl modules over any commutative ring

Let `C` be a Cartan datum of finite type, `U_A` Lusztig's integral form of the quantum group of
its root lattice datum, `A = ℤ[q, q⁻¹]`, and `U_A⁻` its negative part.  For a dominant weight `x`
the kernel of `U_A⁻ → U_A v_x` is generated, as a left ideal, by the divided powers `F_i^(r)` with
`r > x i`: the integral presentation of `V(λ)`, carried to the quantum group.  So the Weyl module
`B ⊗_A (U_A v_x)` is presented by generators and relations over every commutative ring `B` and at
every unit of `B`, fields of positive characteristic included.  Over fields of characteristic zero
these are the theorems of `Canon.Lemmas.Tilting.Ribbon.WeylUniversal`.

## Main results

* `FurtherTheory.TiltingRibbon.mem_span_of_smul_genericVector_eq_zero`: the kernel of `U_A⁻` on
  the highest weight vector.
* `FurtherTheory.TiltingRibbon.exists_linearMap_weylModule_of_F_apply_eq_zero`,
  `FurtherTheory.TiltingRibbon.exists_linearMap_weylModule_of_E_apply_eq_zero`: the Weyl module as
  a module over the negative part, and its twin for the positive part.
* `FurtherTheory.TiltingRibbon.exists_isRepHom_weylModule`: **the universal property**.
-/

namespace FurtherTheory.TiltingRibbon

open QuantumGroup TensorProduct Tilting

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The kernel of `U_A⁻` on the highest weight vector**, `A = ℤ[q, q⁻¹]`.  Let `x` be a dominant
weight.  An element of `U_A⁻` that kills the highest weight vector of the simple module of highest
weight `x` of the generic quantum group is a combination over `A` of products `z F_i^(r)` with `z`
in `U_A⁻` and `r > x i`. -/
theorem mem_span_of_smul_genericVector_eq_zero (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x)
    {y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)}
    (hy : y ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
    (h0 : y • WeylModule.genericVector C x = 0) :
    y ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {z | ∃ (i : I) (r : ℕ) (z' : Uq (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C)), x i < r ∧
        z' ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
        z = z' * dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r} := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  obtain ⟨P, hP, rfl⟩ := exists_negMap_eq_of_mem_lusztigFormNeg C hC hy
  have h1 : P • IntegrableModule.RootForm.vector C (fun i => (x i).toNat) = 0 := by
    rw [← negMap_smul C hC]
    exact smul_vector_eq_zero_of_smul_genericVector_eq_zero C hC hx h0
  have h2 := mem_span_mul_dividedPower_of_smul_vector_eq_zero C (fun i => (x i).toNat) hP h1
  clear h1 h0 hP hy
  induction h2 using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨i, r, y', hr, hy', rfl⟩ := hP
    refine Submodule.subset_span ⟨i, r, negMap C hC y', ?_, ?_, ?_⟩
    · have := hx i
      omega
    · have h := LusztigAlgebraB.map_integralForm_liftOfSerre hC
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
        (Uq.lift_F_eq_zero_iff (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
      have h' : negMap C hC y' ∈ (LusztigAlgebraB.integralForm C).map
          ((negMap C hC).restrictScalars (laurentSubalgebra ℤ ℚ)) := ⟨_, hy', rfl⟩
      rwa [negMap, h] at h'
    · rw [map_mul, negMap_dividedPower]
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    have h : negMap C hC (c • a) = c • negMap C hC a :=
      map_smul ((negMap C hC).restrictScalars (laurentSubalgebra ℤ ℚ)) c a
    rw [h]
    exact Submodule.smul_mem _ c ha

section Ring

variable {B : Type*} [CommRing B] (ζ : Bˣ) {x : I → ℤ} {T : Type*} [AddCommGroup T] [Module B T]
  (τ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B T)

/-- Let `x` be a dominant weight and `t` a vector of a module of the restricted quantum group over
a commutative ring with `F_i^(r) t = 0` for `r > x i`.  If an element `y` of the negative part of
Lusztig's integral form kills the generator `v_x` of the lattice `U_A v_x`, then `1 ⊗ y` kills
`t`. -/
theorem apply_eq_zero_of_smul_latticeVector_eq_zero (hC : C.IsFiniteType)
    (hx : C.IsDominant x) {t : T}
    (hF : ∀ i (r : ℕ), x i < r → τ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) t = 0)
    {y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)}
    (hy : (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
      Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))
    (h0 : y • WeylModule.latticeVector C x = 0) :
    τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) t = 0 := by
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have hneg : Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ≤
      Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
    Algebra.adjoin_mono fun z hz => Or.inl (Or.inr hz)
  have h0' : (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) •
      WeylModule.genericVector C x = 0 := congrArg Subtype.val h0
  have key : ∀ z ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {z | ∃ (i : I) (r : ℕ) (z' : Uq (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C)), x i < r ∧
        z' ∈ Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) ∧
        z = z' * dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r},
      ∃ hz : z ∈ Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
        τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ ⟨z, hz⟩) t = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, r, z', hr, hz', rfl⟩ := hz
      refine ⟨mul_mem (hneg hz') (Uq.dividedPower_F_mem_lusztigForm i r), ?_⟩
      have e : (⟨z' * dividedPowerB (genericParameter ℚ ^ C.d i)
            (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r,
          mul_mem (hneg hz') (Uq.dividedPower_F_mem_lusztigForm i r)⟩ :
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
          ⟨z', hneg hz'⟩ * ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ := rfl
      rw [e, map_mul, map_mul, Module.End.mul_apply]
      have hFr : τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ
          ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩) t = 0 := hF i r hr
      rw [hFr, map_zero]
    | zero =>
      refine ⟨zero_mem _, ?_⟩
      have e : (⟨0, zero_mem _⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = 0 := rfl
      rw [e, map_zero, map_zero, LinearMap.zero_apply]
    | add a b _ _ ha hb =>
      obtain ⟨ha', ha⟩ := ha
      obtain ⟨hb', hb⟩ := hb
      refine ⟨add_mem ha' hb', ?_⟩
      have e : (⟨a + b, add_mem ha' hb'⟩ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) =
          ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      rw [e, map_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha =>
      obtain ⟨ha', ha⟩ := ha
      refine ⟨Subalgebra.smul_mem _ ha' c, ?_⟩
      have e : (⟨c • a, Subalgebra.smul_mem _ ha' c⟩ :
          Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) = c • ⟨a, ha'⟩ := rfl
      rw [e, RestrictedUq.ofLusztigForm_smul, map_smul, LinearMap.smul_apply, ha, smul_zero]
  obtain ⟨_, h1⟩ := key _ (mem_span_of_smul_genericVector_eq_zero C hC hx hy h0')
  exact h1

/-- Let `x` be a dominant weight and `t` a vector of a module `τ` of the restricted quantum group
over a commutative ring with `F_i^(r) t = 0` for `r > x i`.  There is a linear map `h` from the
Weyl module `W(x)` with `h ((1 ⊗ y) η) = (1 ⊗ y) t` for the generator `η` of `W(x)` and all `y` in
the negative part of Lusztig's integral form. -/
theorem exists_linearMap_weylModule_forall_lusztigFormNeg (hC : C.IsFiniteType)
    (hx : C.IsDominant x) {t : T}
    (hF : ∀ i (r : ℕ), x i < r → τ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) t = 0) :
    ∃ h : WeylModule C B ζ x →ₗ[B] T,
      ∀ y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
        (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
          Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) →
        h (WeylModule.action C B ζ x
            (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y)
            (WeylModule.highestWeightVector C B ζ x)) =
          τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) t := by
  let _ := specializationAlgebra B ζ
  let _ : Module (laurentSubalgebra ℤ ℚ) T :=
    Module.compHom T (RestrictedUq.specializationHom B ζ)
  have : IsScalarTower (laurentSubalgebra ℤ ℚ) B T :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let Ψ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →ₗ[laurentSubalgebra ℤ ℚ] T :=
    { toFun := fun u => τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ u) t
      map_add' := fun a b => by rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun a u => by
        rw [RestrictedUq.ofLusztigForm_smul, map_smul, LinearMap.smul_apply]
        rfl }
  let p : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) →ₗ[laurentSubalgebra ℤ ℚ]
      WeylModule.IntegralForm C x :=
    { toFun := fun u => u • WeylModule.latticeVector C x
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a u => smul_assoc a u _ }
  let M : Submodule (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :=
    (Subalgebra.toSubmodule (Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C))).comap
      (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).val.toLinearMap
  have hp : Function.Surjective (p.domRestrict M) := by
    intro l
    obtain ⟨y, hy, rfl⟩ := WeylModule.exists_mem_lusztigFormNeg_smul_latticeVector_eq C x l
    exact ⟨⟨y, hy⟩, rfl⟩
  have hker : LinearMap.ker (p.domRestrict M) ≤ LinearMap.ker (Ψ.domRestrict M) := by
    intro y hy
    exact apply_eq_zero_of_smul_latticeVector_eq_zero C ζ τ hC hx hF y.2 hy
  let h₀ : WeylModule.IntegralForm C x →ₗ[laurentSubalgebra ℤ ℚ] T :=
    ((LinearMap.ker (p.domRestrict M)).liftQ (Ψ.domRestrict M) hker).comp
      ((p.domRestrict M).quotKerEquivOfSurjective hp).symm.toLinearMap
  have h₀p : ∀ y : M, h₀ (p y) = Ψ y := by
    intro y
    have e : ((p.domRestrict M).quotKerEquivOfSurjective hp).symm (p y) =
        Submodule.Quotient.mk y :=
      (LinearEquiv.symm_apply_eq _).mpr
        (LinearMap.quotKerEquivOfSurjective_apply_mk _ hp y).symm
    change (LinearMap.ker (p.domRestrict M)).liftQ (Ψ.domRestrict M) hker
      (((p.domRestrict M).quotKerEquivOfSurjective hp).symm (p y)) = Ψ y
    rw [e, Submodule.liftQ_apply]
    rfl
  refine ⟨LinearMap.liftBaseChange B h₀, fun y hy => ?_⟩
  rw [WeylModule.action_ofLusztigForm_highestWeightVector]
  refine (LinearMap.liftBaseChange_tmul B h₀ 1 _).trans ?_
  rw [one_smul]
  exact h₀p ⟨y, hy⟩

end Ring

section Universal

variable {B : Type*} [CommRing B]

/-- Let `x` be a dominant weight and `t` a vector of a module `τ` of the restricted quantum group
at a unit `ζ` of a commutative ring, with `F_i^(r) t = 0` for `r > x i`.  There is a linear map
from the Weyl module `W(x)` that sends the highest weight vector to `t` and commutes with the
divided powers `F_i^(r)`. -/
theorem exists_linearMap_weylModule_of_F_apply_eq_zero (hC : C.IsFiniteType) (ζ : Bˣ)
    {x : I → ℤ} (hx : C.IsDominant x) {T : Type*} [AddCommGroup T] [Module B T]
    (τ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B T) {t : T}
    (hF : ∀ i (r : ℕ), x i < r → τ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) t = 0) :
    ∃ h : WeylModule C B ζ x →ₗ[B] T, h (WeylModule.highestWeightVector C B ζ x) = t ∧
      ∀ i (r : ℕ) (w : WeylModule C B ζ x),
        h (WeylModule.action C B ζ x (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w) =
          τ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) (h w) := by
  obtain ⟨h, hh⟩ := exists_linearMap_weylModule_forall_lusztigFormNeg C ζ τ hC hx hF
  have h1 := hh 1 (one_mem _)
  rw [map_one, map_one, map_one, Module.End.one_apply, Module.End.one_apply] at h1
  have hFr : ∀ i (r : ℕ), dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) r ∈
      Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) :=
    fun i r => Algebra.subset_adjoin ⟨i, r, rfl⟩
  -- `h` commutes with the negative part of the integral form
  have key : ∀ (w : WeylModule C B ζ x) (y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)),
      (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
        Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) →
      h (WeylModule.action C B ζ x
          (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) w) =
        τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) (h w) := by
    intro w
    refine WeylModule.induction_F C ζ x (p := fun w =>
      ∀ y : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
        (y : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) ∈
          Uq.lusztigFormNeg ℤ ℚ (RootDatum.rootLattice C) →
        h (WeylModule.action C B ζ x
            (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) w) =
          τ (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y) (h w))
      (fun y hy => ?_) (fun a b ha hb y hy => ?_) (fun c a ha y hy => ?_)
      (fun i r w hw y hy => ?_) w
    · rw [hh y hy, h1]
    · rw [map_add, map_add, ha y hy, hb y hy, map_add, map_add]
    · rw [map_smul, map_smul, ha y hy, map_smul, map_smul]
    · have eF : RestrictedUq.F (RootDatum.rootLattice C) B ζ i r =
          RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ
            ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ := rfl
      have e1 : WeylModule.action C B ζ x
            (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ y)
            (WeylModule.action C B ζ x (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ
              ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩) w) =
          WeylModule.action C B ζ x (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ
            (y * ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩)) w := by
        rw [map_mul, map_mul, Module.End.mul_apply]
      rw [eF, e1, hw _ (mul_mem hy (hFr i r)), hw _ (hFr i r), map_mul, map_mul,
        Module.End.mul_apply]
  exact ⟨h, h1, fun i r w => key w ⟨_, Uq.dividedPower_F_mem_lusztigForm i r⟩ (hFr i r)⟩

/-- **The universal property of Weyl modules**, at every unit `ζ` of a commutative ring, for a
Cartan datum of finite type: a vector `v` of weight `x` of a module, killed by the `E_i^(r)`,
`r ≠ 0`, and by the `F_i^(r)`, `r > x i`, is the image of the highest weight vector under a
homomorphism from the Weyl module `W(x)`. -/
theorem exists_isRepHom_weylModule (hC : C.IsFiniteType) (ζ : Bˣ) {x : I → ℤ}
    (hx : C.IsDominant x) {V : Type*} [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ i (r : ℕ), r ≠ 0 → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) v = 0)
    (hF : ∀ i (r : ℕ), x i < r → ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) v = 0) :
    ∃ g : WeylModule C B ζ x →ₗ[B] V, Hopf.IsRepHom (WeylModule.action C B ζ x) ρ g ∧
      g (WeylModule.highestWeightVector C B ζ x) = v := by
  obtain ⟨h, h1, h2⟩ := exists_linearMap_weylModule_of_F_apply_eq_zero C hC ζ hx ρ hF
  exact ⟨h, WeylModule.isRepHom_of_forall_F_apply C ζ (by rw [h1]; exact hv)
    (by rw [h1]; exact hE) h2, h1⟩

/-- Let `a` be a dominant weight and `m` a vector of a module `ρ` over a commutative ring with
`E_i^(r) m = 0` for `r > a i`.  There is a linear map from the Weyl module `W(a)` that sends the
highest weight vector to `m` and turns the action of `F_i^(r)` on `W(a)` into the action of
`E_i^(r)`: a map of modules over the positive part from the twist of `W(a)` by the Chevalley
involution. -/
theorem exists_linearMap_weylModule_of_E_apply_eq_zero (hC : C.IsFiniteType) (ζ : Bˣ)
    {a : I → ℤ} (ha : C.IsDominant a) {M : Type*} [AddCommGroup M] [Module B M]
    (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B M) {m : M}
    (hE : ∀ i (r : ℕ), a i < r → ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) m = 0) :
    ∃ h : WeylModule C B ζ a →ₗ[B] M, h (WeylModule.highestWeightVector C B ζ a) = m ∧
      ∀ i (r : ℕ) (w : WeylModule C B ζ a),
        h (WeylModule.action C B ζ a (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) w) =
          ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) (h w) := by
  obtain ⟨h, h1, h2⟩ := exists_linearMap_weylModule_of_F_apply_eq_zero C hC ζ ha
    (ρ.comp (RestrictedUq.chevalley (RootDatum.rootLattice C) B ζ)) (t := m) (fun i r hr => by
      rw [AlgHom.comp_apply, RestrictedUq.chevalley_F]
      exact hE i r hr)
  refine ⟨h, h1, fun i r w => ?_⟩
  rw [h2, AlgHom.comp_apply, RestrictedUq.chevalley_F]

end Universal

end FurtherTheory.TiltingRibbon
