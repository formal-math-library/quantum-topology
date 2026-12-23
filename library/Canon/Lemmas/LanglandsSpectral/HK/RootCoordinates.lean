import Canon.Lemmas.RingTheory.InvertibleSubringDescent
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Coordinates on invertible modules and on their square roots

An invertible module has finitely many elements `e i` and forms `ψ i` with `∑ ψ i (e i) = 1`, and
then every element is `∑ ψ i x • e i`.  Conversely elements and forms with these properties and
the exchange rule make a module invertible.  A submodule of an invertible module on which a
surjective pairing of the module with itself already generates is the whole module.

## Main results

* `LanglandsSpectral.exists_invertible_coordinates`, `LanglandsSpectral.sum_apply_smul_eq`
* `LanglandsSpectral.invertible_of_coordinates`
* `LanglandsSpectral.eq_top_of_pairing_mem_span`
-/

universe u v

open TensorProduct

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- An invertible module has finitely many elements and forms with `∑ ψ i (e i) = 1`. -/
theorem exists_invertible_coordinates [Module.Invertible R M] :
    ∃ (n : ℕ) (e : Fin n → M) (ψ : Fin n → Module.Dual R M), ∑ i, ψ i (e i) = 1 := by
  have key : ∀ t : Module.Dual R M ⊗[R] M, ∃ (n : ℕ) (e : Fin n → M)
      (ψ : Fin n → Module.Dual R M), ∑ i, ψ i (e i) = contractLeft R M t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | tmul f m => exact ⟨1, fun _ => m, fun _ => f, by simp⟩
    | add a b ha hb =>
      obtain ⟨n, e, ψ, h⟩ := ha
      obtain ⟨n', e', ψ', h'⟩ := hb
      exact ⟨n + n', Fin.append e e', Fin.append ψ ψ', by simp [Fin.sum_univ_add, h, h']⟩
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
  exact ht ▸ key t

/-- In coordinates every element is the combination with its values as coefficients. -/
theorem sum_apply_smul_eq {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    [Module.Invertible R M] {ι : Type*} [Fintype ι] {e : ι → M} {ψ : ι → Module.Dual R M}
    (h : ∑ i, ψ i (e i) = 1) (x : M) : ∑ i, ψ i x • e i = x := by
  simp_rw [fun i => Module.Invertible.apply_smul_eq_swap (ψ i) x (e i), ← Finset.sum_smul, h,
    one_smul]

/-- Elements and forms that give coordinates, with the exchange rule, make a module invertible. -/
theorem invertible_of_coordinates {ι : Type*} [Fintype ι] (e : ι → M) (c : ι → Module.Dual R M)
    (h₁ : ∑ i, c i (e i) = 1) (h : ∀ m, ∑ i, c i m • e i = m)
    (hswap : ∀ i (m m' : M), c i m • m' = c i m' • m) : Module.Invertible R M := by
  classical
  let u : Module.Dual R M ⊗[R] M := ∑ i, c i ⊗ₜ[R] e i
  have hu : contractLeft R M u = 1 := by simp [u, h₁]
  have key : ∀ t : Module.Dual R M ⊗[R] M, t = contractLeft R M t • u := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
    | tmul f m =>
      have hf : ∀ i, c i m • f = f m • c i := fun i => LinearMap.ext fun x => by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [mul_comm (f m) (c i x), ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
          hswap i m x]
      conv_lhs => rw [← h m]
      simp only [u, contractLeft_apply, tmul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [tmul_smul, smul_tmul', hf, ← smul_tmul']
  exact ⟨fun a b hab => by rw [key a, key b, hab],
    fun r => ⟨r • u, by rw [map_smul, hu, smul_eq_mul, mul_one]⟩⟩

/-- A submodule of an invertible module whose squares under a surjective pairing generate the
values is the whole module. -/
theorem eq_top_of_pairing_mem_span {L : Type*} [AddCommGroup L] [Module R L]
    [Module.Invertible R M] [Module.Invertible R L] (S : M →ₗ[R] M →ₗ[R] L)
    (hS : Function.Surjective (TensorProduct.lift S)) (P : Submodule R M)
    (h : ∀ z, z ∈ Submodule.map₂ S P P) : P = ⊤ := by
  have hbij := Module.Invertible.bijective_of_surjective (R := R) hS
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := M)).2 1
  suffices ∀ (f : Module.Dual R M) (w : M), f w • z ∈ P by
    rw [← one_smul R z, ← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul f w => exact this f w
    | add a b ha hb => rw [map_add, add_smul]; exact P.add_mem ha hb
  intro f w
  have hmap : Submodule.map₂ S P P = (Submodule.map₂ (TensorProduct.mk R M M) P P).map
      (TensorProduct.lift S) := by
    refine le_antisymm (Submodule.map₂_le.2 fun a ha b hb => ?_) (Submodule.map_le_iff_le_comap.2
      (Submodule.map₂_le.2 fun a ha b hb => ?_))
    · exact ⟨a ⊗ₜ b, Submodule.apply_mem_map₂ _ ha hb, lift.tmul a b⟩
    · exact Submodule.apply_mem_map₂ S ha hb
  obtain ⟨u, hu, hu'⟩ := hmap ▸ h (S z w)
  obtain rfl : u = z ⊗ₜ w := hbij.1 (hu'.trans (lift.tmul z w).symm)
  have hle : Submodule.map₂ (TensorProduct.mk R M M) P P ≤
      P.comap ((TensorProduct.rid R M).toLinearMap ∘ₗ f.lTensor M) :=
    Submodule.map₂_le.2 fun a ha b _ => by simpa using P.smul_mem (f b) ha
  simpa using hle hu

end LanglandsSpectral
