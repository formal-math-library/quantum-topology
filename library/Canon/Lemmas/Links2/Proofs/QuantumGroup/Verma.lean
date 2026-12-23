/-
The Verma module on the negative half of the generic quantum group and the official Verma module.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Lemmas.QuantumGroup.HighestWeight.Verma
import Canon.Other.Proofs.Lemmas.QuantumGroup.VermaModule

/-!
# Verma modules of the generic quantum group

`Canon.VermaModule.action D n` is a representation of the generic quantum group of the root
lattice on its negative half, with highest weight vector `1`, for a weight given by its values
`n i` on the simple coroots.  The official Verma module `QuantumGroup.VermaModuleB q R wt` is the
quotient of the quantum group by the left ideal of a highest weight vector.  They are isomorphic,
for every Cartan datum and all integers `n i`; the exponents are `wt α_i = d_i n_i`.  The Cartan
data of the two correspond, by the equivalence `Published2.Links.QuantumGroup.cartanDatum`.

## Main definitions

* `corootWeight C n`: the exponents of the weight with values `n i` on the simple coroots.

## Main statements

* `existsUnique_vermaModule_equiv`: the isomorphism.
-/

noncomputable section

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} (C : CartanDatum I) (n : I → ℤ)

/-- The weight with the values `n i` on the simple coroots, as the additive map of exponents on the
root lattice that the official Verma module takes: the `i`-th simple root goes to `d i * n i`. -/
def corootWeight : (I →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun i => zmultiplesHom ℤ ((C.d i : ℤ) * n i)

/-- The exponents agree with those of the representation on the negative half. -/
private theorem corootWeight_eq (μ : I →₀ ℤ) :
    corootWeight C n μ = Canon.VermaModule.weightExp C.toOther n μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single i m => simp [corootWeight, Canon.VermaModule.weightExp]

/-- The official generic quantum group of the root lattice. -/
private abbrev U : Type _ := Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)

/-- The official Verma module. -/
private abbrev M : Type _ :=
  VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (corootWeight C n)

/-- The representation on the negative half, read on the official quantum group. -/
private def rep : U C →ₐ[RatFunc ℚ]
    Module.End (RatFunc ℚ) (Canon.NegativeHalf C.toOther) :=
  (Canon.VermaModule.action C.toOther n).comp (Uq.genericEquiv C : _ →ₐ[RatFunc ℚ] _)

/-- The representation at an element. -/
private theorem rep_apply (u : U C) :
    rep C n u = Canon.VermaModule.action C.toOther n (Uq.genericEquiv C u) :=
  rfl

/-- The map from the official Verma module that sends the highest weight vector to `1`. -/
private def fromVerma : M C n →ₗ[U C] RepModule (rep C n) :=
  Submodule.liftQ _ (LinearMap.toSpanSingleton _ _ (RepModule.of (rep C n) 1)) <| by
    rw [Submodule.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨μ, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, RepModule.smul_of,
        rep_apply, Uq.genericEquiv_E, Canon.VermaModule.action_E, Canon.VermaModule.opE_one,
        map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, RepModule.smul_of,
        map_sub, AlgHom.commutes, rep_apply, Uq.genericEquiv_K, Canon.VermaModule.action_K,
        LinearMap.sub_apply, Canon.VermaModule.opK_one, Module.algebraMap_end_apply,
        corootWeight_eq]
      exact (congrArg _ (sub_self _)).trans (map_zero _)

/-- The map from the official Verma module on the highest weight vector. -/
private theorem fromVerma_vermaVac :
    fromVerma C n (vermaVac _ _ _) = RepModule.of (rep C n) 1 := by
  change (1 : U C) • RepModule.of (rep C n) 1 = _
  rw [one_smul]

/-- The negative half as a subalgebra of the official quantum group: `θ_i` goes to `F_i`. -/
private def toUq : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] U C :=
  ((Uq.genericEquiv C).symm : Canon.GenericQuantumGroup C.toOther →ₐ[RatFunc ℚ] _).comp
    (Canon.NegativeHalf.toQuantumGroup C.toOther.rootLattice)

/-- The image of `toUq` in the other quantum group. -/
private theorem genericEquiv_toUq (x : Canon.NegativeHalf C.toOther) :
    Uq.genericEquiv C (toUq C x) = Canon.NegativeHalf.toQuantumGroup C.toOther.rootLattice x :=
  (Uq.genericEquiv C).apply_symm_apply _

/-- The value of `toUq` on a generator. -/
private theorem toUq_theta (i : I) :
    toUq C (Canon.NegativeHalf.theta i) = Uq.F _ _ (RootDatum.rootLattice C) i :=
  (Uq.genericEquiv C).injective <| by simp [genericEquiv_toUq]

/-- The map from the official Verma module is inverse to `x ↦ x v`, `v` the highest weight
vector. -/
private theorem fromVerma_toUq_smul (x : Canon.NegativeHalf C.toOther) :
    fromVerma C n (toUq C x • vermaVac _ _ _) = RepModule.of (rep C n) x := by
  rw [map_smul, fromVerma_vermaVac, RepModule.smul_of, rep_apply, genericEquiv_toUq,
    Canon.VermaModule.action_toQuantumGroup, mul_one]

/-- The vectors `x v` of the official Verma module, with `x` in the negative half. -/
private def lower : Submodule (RatFunc ℚ) (M C n) :=
  LinearMap.range ((LinearMap.toSpanSingleton _ _ (vermaVac _ _ _)).restrictScalars (RatFunc ℚ) ∘ₗ
    (toUq C).toLinearMap)

/-- Membership of `x v`. -/
private theorem toUq_smul_mem (x : Canon.NegativeHalf C.toOther) :
    toUq C x • vermaVac _ _ _ ∈ lower C n :=
  ⟨x, rfl⟩

/-- The vectors `x v` are closed under the `F_i`. -/
private theorem F_smul_mem (i : I) {m : M C n} (hm : m ∈ lower C n) :
    (Uq.F _ _ _ i : U C) • m ∈ lower C n := by
  obtain ⟨x, rfl⟩ := hm
  change (Uq.F _ _ _ i : U C) • toUq C x • (vermaVac _ _ _ : M C n) ∈ _
  rw [← mul_smul, ← toUq_theta, ← map_mul]
  exact toUq_smul_mem C n _

/-- The vectors `x v` are closed under the `K_μ`. -/
private theorem K_smul_mem (μ : I →₀ ℤ) {m : M C n} (hm : m ∈ lower C n) :
    (Uq.K _ _ _ μ : U C) • m ∈ lower C n := by
  obtain ⟨x, rfl⟩ := hm
  change (Uq.K _ _ _ μ : U C) • toUq C x • (vermaVac _ _ _ : M C n) ∈ _
  induction x using Canon.NegativeHalf.induction_left with
  | one =>
    rw [map_one, one_smul, K_smul_vermaVac]
    exact Submodule.smul_mem _ _ (by simpa using toUq_smul_mem C n 1)
  | theta l x ih =>
    rw [map_mul, toUq_theta, mul_smul, ← mul_smul, Uq.K_mul_F, smul_assoc, mul_smul]
    exact Submodule.smul_mem _ _ (F_smul_mem C n l ih)
  | add x y hx hy => rw [map_add, add_smul, smul_add]; exact add_mem hx hy
  | smul c x hx =>
    rw [map_smul, smul_assoc, smul_comm]
    exact Submodule.smul_mem _ _ hx

/-- The vectors `x v` are closed under the `E_i`. -/
private theorem E_smul_mem (i : I) {m : M C n} (hm : m ∈ lower C n) :
    (Uq.E _ _ _ i : U C) • m ∈ lower C n := by
  obtain ⟨x, rfl⟩ := hm
  change (Uq.E _ _ _ i : U C) • toUq C x • (vermaVac _ _ _ : M C n) ∈ _
  induction x using Canon.NegativeHalf.induction_left with
  | one =>
    rw [map_one, one_smul, E_smul_vermaVac]
    exact zero_mem _
  | theta l x ih =>
    rw [map_mul, toUq_theta, mul_smul, ← mul_smul]
    rcases eq_or_ne i l with rfl | h
    · rw [← sub_add_cancel (Uq.E _ _ _ i * Uq.F _ _ _ i : U C) (Uq.F _ _ _ i * Uq.E _ _ _ i),
        Uq.E_mul_F_sub, add_smul, smul_assoc, sub_smul, mul_smul]
      exact add_mem (Submodule.smul_mem _ _ (sub_mem (K_smul_mem C n _ (toUq_smul_mem C n x))
        (K_smul_mem C n _ (toUq_smul_mem C n x)))) (F_smul_mem C n i ih)
    · rw [Uq.E_mul_F_comm h, mul_smul]
      exact F_smul_mem C n l ih
  | add x y hx hy => rw [map_add, add_smul, smul_add]; exact add_mem hx hy
  | smul c x hx =>
    rw [map_smul, smul_assoc, smul_comm]
    exact Submodule.smul_mem _ _ hx

/-- Every vector of the official Verma module is `x v` for some `x` in the negative half. -/
private theorem exists_toUq_smul (m : M C n) :
    ∃ x, toUq C x • vermaVac _ _ _ = m := by
  suffices h : ∀ (u : U C), ∀ m ∈ lower C n, u • m ∈ lower C n by
    obtain ⟨u, rfl⟩ := VermaModuleB.mk_surjective _ _ _ m
    rw [VermaModuleB.mk_eq_smul_vermaVac]
    exact h u _ (by simpa using toUq_smul_mem C n 1)
  intro u
  induction u using Uq.induction_on with
  | algebraMap r =>
    intro m hm
    rw [algebraMap_smul]
    exact Submodule.smul_mem _ _ hm
  | E i => exact fun m => E_smul_mem C n i
  | F i => exact fun m => F_smul_mem C n i
  | K μ => exact fun m => K_smul_mem C n μ
  | add u v hu hv => intro m hm; rw [add_smul]; exact add_mem (hu m hm) (hv m hm)
  | mul u v hu hv => intro m hm; rw [mul_smul]; exact hu _ (hv m hm)

/-- The representation `Canon.VermaModule.action` on the negative half of the generic quantum group
is the official Verma module `QuantumGroup.VermaModuleB` of the same weight, for every Cartan datum
and every integral weight `n`: exactly one linear isomorphism carries the highest weight vector to
`1` and the action of the official quantum group of the root lattice to that representation. -/
theorem existsUnique_vermaModule_equiv :
    ∃! e : VermaModuleB (genericParameter ℚ) (RootDatum.rootLattice C) (corootWeight C n)
        ≃ₗ[RatFunc ℚ] Canon.NegativeHalf C.toOther,
      e (vermaVac _ _ _) = 1 ∧ ∀ u m,
        e (u • m) = Canon.VermaModule.action C.toOther n (Uq.genericEquiv C u) (e m) := by
  let f : M C n →ₗ[RatFunc ℚ] Canon.NegativeHalf C.toOther :=
    (RepModule.of (rep C n)).symm.toLinearMap ∘ₗ (fromVerma C n).restrictScalars (RatFunc ℚ)
  have hf : ∀ x, f (toUq C x • vermaVac _ _ _) = x := fun x =>
    (congrArg _ (fromVerma_toUq_smul C n x)).trans ((RepModule.of (rep C n)).symm_apply_apply x)
  refine ⟨LinearEquiv.ofBijective f ⟨fun m m' h => ?_, fun x => ⟨_, hf x⟩⟩, ⟨?_, fun u m => ?_⟩,
    fun e he => LinearEquiv.ext fun m => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_toUq_smul C n m
    obtain ⟨y, rfl⟩ := exists_toUq_smul C n m'
    rw [hf, hf] at h
    rw [h]
  · exact (congrArg _ (fromVerma_vermaVac C n)).trans ((RepModule.of (rep C n)).symm_apply_apply 1)
  · exact congrArg (RepModule.of (rep C n)).symm (map_smul (fromVerma C n) u m)
  · obtain ⟨x, rfl⟩ := exists_toUq_smul C n m
    rw [he.2, he.1, genericEquiv_toUq, Canon.VermaModule.action_toQuantumGroup, mul_one]
    exact (hf x).symm

end Published2.Links.QuantumGroup
