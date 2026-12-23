import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Homogeneous maps between graded modules

Maps between graded modules that raise the degrees by different integers are linearly independent,
so the finite sums of homogeneous maps are graded.
-/

open DirectSum

/-- Induction on the elements of a graded module: it suffices to treat homogeneous ones and sums. -/
theorem DirectSum.IsInternal.induction_on {ι k V : Type*} [DecidableEq ι] [CommRing k]
    [AddCommGroup V] [Module k V] {P : ι → Submodule k V} (h : IsInternal P) {motive : V → Prop}
    (v : V) (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (mem : ∀ i, ∀ x ∈ P i, motive x) : motive v :=
  Submodule.iSup_induction P (motive := motive) (h.submodule_iSup_eq_top.symm ▸ Submodule.mem_top)
    mem zero add

namespace Submodule

variable {ι k V : Type*} [DecidableEq ι] [CommRing k] [AddCommGroup V] [Module k V]

/-- An independent family of submodules is a grading of its sum. -/
theorem isInternal_comap_iSup {P : ι → Submodule k V} (h : iSupIndep P) :
    IsInternal fun i => (P i).comap (⨆ i, P i).subtype := by
  refine isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_) ?_
  · refine Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext ?_
    refine Submodule.disjoint_def.1 (h i) x hx ?_
    have := Submodule.mem_map_of_mem (f := (⨆ i, P i).subtype) hx'
    rw [Submodule.map_iSup] at this
    refine (iSup_mono fun j => ?_ : _ ≤ ⨆ j, ⨆ (_ : j ≠ i), P j) this
    rw [Submodule.map_iSup]
    exact iSup_mono fun _ => by rw [Submodule.map_comap_subtype]; exact inf_le_right
  · refine Submodule.map_injective_of_injective (⨆ i, P i).injective_subtype ?_
    rw [Submodule.map_iSup, Submodule.map_subtype_top]
    refine iSup_congr fun i => ?_
    rw [Submodule.map_comap_subtype, inf_eq_right]
    exact le_iSup P i

end Submodule

namespace LinearMap

variable {k M N : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {𝒜 : ℤ → Submodule k M} {ℬ : ℤ → Submodule k N}

/-- A map is zero if it raises degrees by `i` and is a sum of maps that raise them by other
integers. -/
theorem eq_zero_of_degrees {V : Type*} [AddCommGroup V] [Module k V] (c : V →ₗ[k] M →ₗ[k] N)
    (hA : ⨆ i, 𝒜 i = ⊤) (hB : iSupIndep ℬ) {P : ℤ → Submodule k V}
    (hP : ∀ i, ∀ f ∈ P i, ∀ j, ∀ m ∈ 𝒜 j, c f m ∈ ℬ (j + i)) {i : ℤ} {f : V} (hf : f ∈ P i)
    (hf' : f ∈ ⨆ (j) (_ : j ≠ i), P j) : c f = 0 := by
  refine LinearMap.ext fun m => ?_
  induction hA.symm ▸ Submodule.mem_top (x := m) using Submodule.iSup_induction' with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mem j m hm =>
    refine Submodule.disjoint_def.1 (hB (j + i)) _ (hP i f hf j m hm) ?_
    have hle : (⨆ (l) (_ : l ≠ i), P l) ≤ (⨆ (l) (_ : l ≠ j + i), ℬ l).comap (c.flip m) :=
      iSup₂_le fun l hl g hg => Submodule.mem_iSup_of_mem (j + l)
        (Submodule.mem_iSup_of_mem (fun h => hl (add_left_cancel h)) (hP l g hg j m hm))
    exact hle hf'

/-- A differential on a space `V` of maps from `M` to `N` that is the commutator with the
differentials of `M` and `N` is `p`-nilpotent in characteristic `p` if these are. -/
theorem pow_eq_zero_of_commutator {V : Type*} [AddCommGroup V] [Module k V] {p : ℕ} (hp : p.Prime)
    (hpk : (p : k) = 0) {dM : Module.End k M} {dN : Module.End k N} (hM : dM ^ p = 0)
    (hN : dN ^ p = 0) {c : V →ₗ[k] M →ₗ[k] N} (hc : Function.Injective c) {D : Module.End k V}
    (hD : ∀ f, c (D f) = dN.comp (c f) - (c f).comp dM) : D ^ p = 0 := by
  let X : Module.End k (M →ₗ[k] N) := LinearMap.llcomp k M N N dN
  let Y : Module.End k (M →ₗ[k] N) := LinearMap.lcomp k N dM
  have hX (i : ℕ) (g : M →ₗ[k] N) : (X ^ i) g = (dN ^ i).comp g := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ']; rfl
  have hY (i : ℕ) (g : M →ₗ[k] N) : (Y ^ i) g = g.comp (dM ^ i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ]; rfl
  have hcomm : Commute X (-Y) := (show Commute X Y from
    LinearMap.ext fun g => LinearMap.ext fun w => rfl).neg_right
  obtain ⟨r, hr⟩ := hcomm.exists_add_pow_prime_eq hp
  rw [← sub_eq_add_neg, show (p : Module.End k (M →ₗ[k] N)) = 0 by
    rw [← map_natCast (algebraMap k (Module.End k (M →ₗ[k] N))), hpk, map_zero]] at hr
  simp only [zero_mul, add_zero] at hr
  have hX0 : X ^ p = 0 := LinearMap.ext fun g => by simp [hX, hN]
  have hY0 : (-Y) ^ p = 0 := (neg_pow Y p).trans <| by
    rw [show Y ^ p = 0 from LinearMap.ext fun g => by simp [hY, hM], mul_zero]
  have hpow (i : ℕ) (f : V) : c ((D ^ i) f) = ((X - Y) ^ i) (c f) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hD, ih]
      rfl
  refine LinearMap.ext fun f => hc ?_
  rw [hpow, hr, hX0, hY0]
  simp

end LinearMap
