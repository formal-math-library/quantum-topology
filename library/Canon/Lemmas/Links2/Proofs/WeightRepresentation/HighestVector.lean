/-
Highest weight vectors of weight representations of the proofs and official highest weight vectors.
-/
import Canon.Lemmas.Links2.Proofs.WeightRepresentation.Action
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.HighestWeight
import Canon.QuantumGroup.WeightModule

/-!
# Highest weight vectors of weight representations

A weight representation of a root datum over a field is a module over the official quantum group,
whose torus part is indexed by the integral functionals on the weight lattice.  A weight `μ` becomes
the official weight `γ ↦ γ(μ)`.  For a parameter that is not a root of unity and a lattice whose
integral functionals separate its elements, the weight spaces and the highest weight vectors of the
proofs are the official ones.  For any parameter this holds for vectors of a weight space.

## Main statements

* `Published2.Links.WeightRepresentation.weightSpace_eq`: the weight spaces agree.
* `Published2.Links.WeightRepresentation.exists_highestVector_iff`: the highest weight vectors
  agree.
* `Published2.Links.WeightRepresentation.exists_highestVector_iff_of_mem`: the same at any
  parameter, for the vectors of a weight space.
-/

open QuantumGroup (Uq)

namespace Published2.Links.WeightRepresentation

universe u v w

variable {I : Type w} {X : Type v} [AddCommGroup X] {D : Canon.CartanDatum I}
  {R : Canon.RootDatum D X} {k : Type u} [Field k] {q : kˣ} (V : Canon.WeightRepresentation R q)
  (hq : ∀ i, ((q ^ D.d i : kˣ) : k) ≠ (((q ^ D.d i)⁻¹ : kˣ) : k))

/-- A weight of the proofs as an official one, the exponents by which the generators `K γ` act. -/
def weight (μ : X) : (X →ₗ[ℤ] ℤ) →+ ℤ :=
  (LinearMap.applyₗ μ).toAddMonoidHom

/-- A weight representation as a module over the official quantum group. -/
@[instance_reducible]
noncomputable def module : Module (Uq k q (latticeDatum R)) V.space :=
  Module.compHom V.space (action V hq).toRingHom

/-- The module structure extends that over the field. -/
theorem isScalarTower :
    letI := module V hq
    IsScalarTower k (Uq k q (latticeDatum R)) V.space :=
  letI := module V hq
  ⟨fun c a v => LinearMap.congr_fun (map_smul (action V hq) c a) v⟩

/-- Weight spaces of the proofs lie in the official ones. -/
theorem weightSpace_le (μ : X) :
    letI := module V hq
    haveI := isScalarTower V hq
    V.weightSpace μ ≤ QuantumGroup.weightSpace q (latticeDatum R) V.space (weight μ) := by
  intro v hv γ
  change action V hq _ v = _
  rw [action_K, torus_apply V γ hv]
  rfl

/-- If `q` is not a root of unity then no `q_i` is its own inverse. -/
theorem ne_inv_of_pow_ne_one (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) :
    ((q ^ D.d i : kˣ) : k) ≠ (((q ^ D.d i)⁻¹ : kˣ) : k) := fun h =>
  hq (D.d i + D.d i) (Nat.add_pos_left (D.d_pos i) _) (by
    rw [pow_add, mul_eq_one_iff_eq_inv]
    exact Units.ext h)

/-- The weight spaces of the proofs are the official ones if `q` is not a root of unity and integral
functionals separate the weights, as for a lattice of finite rank. -/
theorem weightSpace_eq (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hX : ∀ μ : X, (∀ γ : X →ₗ[ℤ] ℤ, γ μ = 0) → μ = 0) (μ : X) :
    letI := module V (ne_inv_of_pow_ne_one hq)
    haveI := isScalarTower V (ne_inv_of_pow_ne_one hq)
    V.weightSpace μ = QuantumGroup.weightSpace q (latticeDatum R) V.space (weight μ) := by
  classical
  refine le_antisymm (weightSpace_le V _ μ) fun v hv => ?_
  obtain ⟨s, hs⟩ := V.exists_weights
  have hsum := LinearMap.congr_fun (V.sum_weightProj (s := insert μ s)
    fun ν hν => hs ν fun h => hν (Finset.mem_insert_of_mem h)) v
  rw [LinearMap.sum_apply, Module.End.one_apply] at hsum
  have hzero : ∀ ν, ν ≠ μ → V.weightProj ν v = 0 := fun ν hν => by
    obtain ⟨γ, hγ⟩ : ∃ γ : X →ₗ[ℤ] ℤ, γ (ν - μ) ≠ 0 := by
      by_contra! h
      exact hν (sub_eq_zero.1 (hX _ h))
    have hc : V.weightProj ν * torus V γ = torus V γ * V.weightProj ν :=
      V.ext_weight fun ρ x hx => by
        rcases eq_or_ne ρ ν with rfl | hρ
        · simp [torus_apply V γ hx, V.weightProj_self hx]
        · simp [torus_apply V γ hx, V.weightProj_ne hρ hx]
    have h := LinearMap.congr_fun hc v
    have hvγ : torus V γ v = ((q ^ γ μ : kˣ) : k) • v := by
      rw [← action_K V (ne_inv_of_pow_ne_one hq)]
      exact hv γ
    rw [Module.End.mul_apply, Module.End.mul_apply, hvγ, map_smul,
      torus_apply V γ (V.weightProj_mem ν v), ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h
    refine h.resolve_left fun e => ?_
    have e' : q ^ γ (ν - μ) = 1 := by
      rw [map_sub, zpow_sub, ← Units.ext (sub_eq_zero.1 e), mul_inv_cancel]
    rcases Int.natAbs_eq (γ (ν - μ)) with hn | hn
    · exact hq _ (Int.natAbs_pos.2 hγ) (by rwa [hn, zpow_natCast] at e')
    · exact hq _ (Int.natAbs_pos.2 hγ) (by rwa [hn, zpow_neg, zpow_natCast, inv_eq_one] at e')
  rw [← hsum]
  refine Submodule.sum_mem _ fun ν _ => ?_
  rcases eq_or_ne ν μ with rfl | h
  · exact V.weightProj_mem ν v
  · rw [hzero ν h]
    exact zero_mem _

/-- A highest weight vector of the proofs is one in the official sense, in the module over the
official quantum group. -/
theorem isHighestWeightVector_vec (h : V.HighestVector) :
    letI := module V hq
    haveI := isScalarTower V hq
    QuantumGroup.IsHighestWeightVector q (latticeDatum R) V.space (weight h.weight) h.vec :=
  ⟨h.ne_zero, weightSpace_le V hq _ h.mem, fun i => by
    change action V hq _ h.vec = 0
    rw [action_E, h.E_eq_zero]⟩

/-- A vector of a weight space is a highest weight vector of the proofs exactly if it is one in the
official sense. -/
theorem exists_highestVector_iff_of_mem {μ : X} {v : V.space} (hv : v ∈ V.weightSpace μ) :
    letI := module V hq
    haveI := isScalarTower V hq
    (∃ h : V.HighestVector, h.weight = μ ∧ h.vec = v) ↔
      QuantumGroup.IsHighestWeightVector q (latticeDatum R) V.space (weight μ) v := by
  refine ⟨?_, fun h => ⟨⟨μ, v, h.1, hv, fun i => ?_⟩, rfl, rfl⟩⟩
  · rintro ⟨h, rfl, rfl⟩
    exact isHighestWeightVector_vec V hq h
  · rw [← action_E V hq]
    exact h.2.2 i

/-- The highest weight vectors of the proofs are the official ones if `q` is not a root of unity and
integral functionals separate the weights. -/
theorem exists_highestVector_iff (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hX : ∀ μ : X, (∀ γ : X →ₗ[ℤ] ℤ, γ μ = 0) → μ = 0) (μ : X) (v : V.space) :
    letI := module V (ne_inv_of_pow_ne_one hq)
    haveI := isScalarTower V (ne_inv_of_pow_ne_one hq)
    (∃ h : V.HighestVector, h.weight = μ ∧ h.vec = v) ↔
      QuantumGroup.IsHighestWeightVector q (latticeDatum R) V.space (weight μ) v := by
  refine ⟨?_, fun h => (exists_highestVector_iff_of_mem V _
    ((weightSpace_eq V hq hX μ).ge h.2.1)).2 h⟩
  rintro ⟨h, rfl, rfl⟩
  exact isHighestWeightVector_vec V _ h

end Published2.Links.WeightRepresentation
