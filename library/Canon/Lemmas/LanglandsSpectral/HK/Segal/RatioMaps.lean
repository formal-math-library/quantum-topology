import Canon.LanglandsStatement.SemilinearTransfer
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.PicardGroup

/-!
# Maps recovered from their ratios

For invertible modules a map between two of them is the same as an element of their quotient, so a
semilinear map out of the first and one between the quotients give exactly one out of the second.

## Main results

* `LanglandsSpectral.bijective_of_span_range`
* `LanglandsSpectral.existsUnique_map_of_ratioMap`
-/

noncomputable section

universe u

open TensorProduct LanglandsStatement

namespace LanglandsSpectral

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
  {M M' N N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup N] [Module S N] [AddCommGroup N'] [Module S N']

/-- In an invertible module the value of a functional moves between two elements. -/
theorem dual_smul_comm [Module.Invertible R M] (ξ : Module.Dual R M) (x z : M) :
    ξ x • z = ξ z • x := by
  simpa using congrArg (TensorProduct.lift ((LinearMap.lsmul R M).comp ξ))
    (Module.Invertible.tmul_comm (m₁ := x) (m₂ := z))

variable (R M) in
/-- One is a sum of values of functionals on an invertible module. -/
theorem exists_sum_dual_eq_one [Module.Invertible R M] :
    ∃ (n : ℕ) (ξ : Fin n → Module.Dual R M) (x : Fin n → M), ∑ i, ξ i (x i) = 1 := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((Module.Invertible.linearEquiv R M).symm 1)
  refine ⟨s.card, fun i => (s.equivFin.symm i).1.1, fun i => (s.equivFin.symm i).1.2, ?_⟩
  have h := (LinearEquiv.symm_apply_eq _).1 hs
  rw [h, map_sum]
  refine (Equiv.sum_comp s.equivFin.symm fun p => p.1.1 p.1.2).trans ?_
  rw [Finset.sum_coe_sort s fun p => p.1 p.2]
  exact Finset.sum_congr rfl fun p _ => (contractLeft_apply p.1 p.2).symm

/-- The maps between two invertible modules form one. -/
theorem invertible_linearMap [Module.Invertible R M] [Module.Invertible R M'] :
    Module.Invertible R (M →ₗ[R] M') :=
  Module.Invertible.congr (dualTensorHomEquiv R M M')

/-- A semilinear map with spanning image between invertible modules, along an isomorphism of
rings, is bijective. -/
theorem bijective_of_span_range [Module.Invertible R M] [Module.Invertible S N]
    (hσ : Function.Bijective σ) (φ : M →ₛₗ[σ] N) (hφ : Submodule.span S (Set.range φ) = ⊤) :
    Function.Bijective φ := by
  let e := RingEquiv.ofBijective σ hσ
  obtain ⟨g, ⟨-, hg⟩, -⟩ := existsUnique_semilinear_factor (σ := σ) (τ := e.symm.toRingHom)
    φ.toAddMonoidHom φ.map_smulₛₗ hφ (AddMonoidHom.id M) fun r x =>
      congrArg (· • x) (e.symm_apply_apply r).symm
  refine ⟨Function.LeftInverse.injective hg, fun y => ?_⟩
  induction (hφ.ge (Submodule.mem_top (x := y))) using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact ⟨0, map_zero φ⟩
  | add a b _ _ ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add φ a' b'⟩
  | smul c a _ ha =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨r, rfl⟩ := hσ.2 c
    exact ⟨r • a', map_smulₛₗ φ r a'⟩

/-- A map at the first end and one between the ratios give one at the second end. -/
theorem existsUnique_map_of_ratioMap [Module.Invertible R M] (φ : M →ₛₗ[σ] N)
    (Ψ : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N')) :
    ∃! φ' : M' →ₛₗ[σ] N', ∀ u x, Ψ u (φ x) = φ' (u x) := by
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one R M
  let φ' : M' →ₛₗ[σ] N' :=
    { toFun := fun y => ∑ i, Ψ ((ξ i).smulRight y) (φ (e i))
      map_add' := fun y z => by
        simp [← Finset.sum_add_distrib, ← LinearMap.add_apply,
          ← map_add, show ∀ i, (ξ i).smulRight (y + z) = (ξ i).smulRight y + (ξ i).smulRight z from
            fun i => LinearMap.ext fun w => by simp]
      map_smul' := fun r y => by
        simp [Finset.smul_sum, show ∀ i, (ξ i).smulRight (r • y) = r • (ξ i).smulRight y from
          fun i => LinearMap.ext fun w => smul_comm _ r y] }
  refine ⟨φ', fun u x => ?_, fun f hf => LinearMap.ext fun y => ?_⟩
  · have h : ∀ i, (ξ i).smulRight (u x) = ξ i x • u := fun i => LinearMap.ext fun z => by
      rw [LinearMap.smulRight_apply, LinearMap.smul_apply, ← map_smul, ← map_smul,
        dual_smul_comm]
    change Ψ u (φ x) = ∑ i, Ψ ((ξ i).smulRight (u x)) (φ (e i))
    rw [Finset.sum_congr rfl fun i _ =>
      show Ψ ((ξ i).smulRight (u x)) (φ (e i)) = Ψ u (φ (ξ i (e i) • x)) by
        rw [h i, map_smulₛₗ Ψ, LinearMap.smul_apply, ← map_smul (Ψ u), ← map_smulₛₗ φ,
          dual_smul_comm], ← map_sum, ← map_sum, ← Finset.sum_smul, he, one_smul]
  · change f y = ∑ i, Ψ ((ξ i).smulRight y) (φ (e i))
    simp only [hf, LinearMap.smulRight_apply, ← map_sum, ← Finset.sum_smul, he, one_smul]

/-- The map at the second end spans when the other two do. -/
theorem span_range_map_of_ratioMap [Module.Invertible S N] {φ : M →ₛₗ[σ] N}
    (hφ : Submodule.span S (Set.range φ) = ⊤) {Ψ : (M →ₗ[R] M') →ₛₗ[σ] (N →ₗ[S] N')}
    (hΨ : Submodule.span S (Set.range Ψ) = ⊤) {φ' : M' →ₛₗ[σ] N'}
    (h : ∀ u x, Ψ u (φ x) = φ' (u x)) : Submodule.span S (Set.range φ') = ⊤ := by
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one S N
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have key : ∀ (v : N →ₗ[S] N') (y : N), v y ∈ Submodule.span S (Set.range φ') := by
    intro v
    induction (hΨ.ge (Submodule.mem_top (x := v))) using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨u, rfl⟩ := hv
      intro y
      have hy := hφ.ge (Submodule.mem_top (x := y))
      refine (Submodule.span_le.2 ?_ : Submodule.span S (Set.range φ) ≤
        (Submodule.span S (Set.range φ')).comap (Ψ u)) hy
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨u x, (h u x).symm⟩
    | zero => simp
    | add a b _ _ ha hb => exact fun y => add_mem (ha y) (hb y)
    | smul c a _ ha => exact fun y => Submodule.smul_mem _ c (ha y)
  have hz : z = ∑ i, (ξ i).smulRight z (e i) := by
    simp only [LinearMap.smulRight_apply, ← Finset.sum_smul, he, one_smul]
  rw [hz]
  exact Submodule.sum_mem _ fun i _ => key _ _

end LanglandsSpectral

end
