import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Algebra.Basic

/-!
# Modules over Weyl algebras supported on coordinate subspaces

Let `x` and `∂` be endomorphisms of a vector space in characteristic zero with `∂ x - x ∂ = 1`,
such that every vector is killed by a power of `x`. Then `∂` is injective and its range is a
complement of the kernel of `x`. For commuting pairs this iterates: the de Rham complex in the
transversal variables of a module supported on a coordinate subspace is concentrated in top
degree, where it is the module of vectors killed by all the coordinates. This is the local input
of purity for de Rham cohomology with supports.

## Main results

* `WeylTorsion.ker_eq_bot_of_commutator`: the derivative is injective.
* `WeylTorsion.isCompl_ker_range`: the kernel of the coordinate complements the derivatives.
* `WeylTorsion.isCompl_iInf_ker_iSup_range`: the same for commuting pairs.
* `WeylTorsion.mem_iSup_range_of_apply_mem`: the derivatives form a regular sequence.
-/

namespace WeylTorsion

variable {k N : Type*} [Field k] [AddCommGroup N] [Module k N] {x d : Module.End k N}

/-- The derivative of a power of the coordinate times a vector. -/
theorem apply_pow_apply (h : d * x - x * d = 1) (a : ℕ) (n : N) :
    d ((x ^ (a + 1)) n) = (x ^ (a + 1)) (d n) + (a + 1 : k) • (x ^ a) n := by
  have h₁ : ∀ m, d (x m) = x (d m) + m := fun m => by
    have := LinearMap.congr_fun h m
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply] at this
    rw [← sub_eq_iff_eq_add', this]
  induction a generalizing n with
  | zero => simp [h₁]
  | succ a ih =>
    have hp : ∀ (c : ℕ) (m : N), (x ^ (c + 1)) m = x ((x ^ c) m) := fun c m => by
      rw [pow_succ', Module.End.mul_apply]
    rw [hp (a + 1) n, h₁, ih, map_add, map_smul, hp (a + 1) (d n), ← hp a n, Nat.cast_succ,
      add_smul (a + 1 : k), one_smul, add_assoc]

variable [CharZero k]

section
variable (h : d * x - x * d = 1) (hx : ∀ n, ∃ a, (x ^ a) n = 0)

include h hx in
/-- On a module supported on the hyperplane, the transversal derivative is injective. -/
theorem ker_eq_bot_of_commutator : LinearMap.ker d = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun n hn => ?_
  rw [LinearMap.mem_ker] at hn
  obtain ⟨a, ha⟩ := hx n
  induction a with
  | zero => simpa using ha
  | succ a ih =>
    apply ih
    have := apply_pow_apply h a n
    rw [ha, hn, map_zero, map_zero, zero_add] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero a)

include h hx in
/-- On a module supported on the hyperplane, the vectors killed by the coordinate complement the
range of the transversal derivative. -/
theorem isCompl_ker_range : IsCompl (LinearMap.ker x) (LinearMap.range d) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro n hn ⟨m, rfl⟩
    rw [LinearMap.mem_ker] at hn
    obtain ⟨a, ha⟩ := hx m
    suffices ∀ a, (x ^ a) m = 0 → m = 0 by rw [this a ha, map_zero]
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      intro ha
      apply ih
      have h₂ : (x ^ (a + 1)) (d m) = 0 := by rw [pow_succ, Module.End.mul_apply, hn, map_zero]
      have := apply_pow_apply h a m
      rw [ha, h₂, map_zero, zero_add] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero a)
  · rw [codisjoint_iff, eq_top_iff]
    intro n _
    obtain ⟨a, ha⟩ := hx n
    induction a generalizing n with
    | zero => rw [show n = 0 by simpa using ha]; exact zero_mem _
    | succ a ih =>
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact Submodule.mem_sup_left (by simpa using ha)
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hne : (b + 1 : k) ≠ 0 := Nat.cast_add_one_ne_zero b
      have hmem : n + (b + 1 : k)⁻¹ • d (x n) ∈ LinearMap.ker x ⊔ LinearMap.range d := by
        refine ih Submodule.mem_top ?_
        have := apply_pow_apply h b (x n)
        rw [← Module.End.mul_apply (x ^ (b + 1)) x, ← pow_succ, ha, map_zero,
          ← Module.End.mul_apply (x ^ b) x, ← pow_succ] at this
        rw [map_add, map_smul, eq_neg_of_add_eq_zero_left this.symm, smul_neg, smul_smul,
          inv_mul_cancel₀ hne, one_smul, add_neg_cancel]
      simpa using sub_mem hmem (Submodule.mem_sup_right
        ((LinearMap.range d).smul_mem (b + 1 : k)⁻¹ ⟨x n, rfl⟩))

end

variable {ι : Type*} {x d : ι → Module.End k N} (h : ∀ i, d i * x i - x i * d i = 1)
  (hxd : Pairwise fun i j => Commute (x i) (d j)) (hxx : ∀ i j, Commute (x i) (x j))
  (hdd : ∀ i j, Commute (d i) (d j)) (hx : ∀ i n, ∃ a, (x i ^ a) n = 0)

include h hxd hxx hdd hx in
/-- On a module supported on a coordinate subspace, the vectors killed by all the coordinates
complement the sum of the ranges of the transversal derivatives. -/
theorem isCompl_iInf_ker_iSup_range (s : Finset ι) :
    IsCompl (⨅ i ∈ s, LinearMap.ker (x i)) (⨆ i ∈ s, LinearMap.range (d i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isCompl_top_bot
  | insert i s hi ih =>
    simp only [Finset.iInf_insert, Finset.iSup_insert]
    set K := ⨅ j ∈ s, LinearMap.ker (x j) with hK
    set R := ⨆ j ∈ s, LinearMap.range (d j) with hR
    have hKx : ∀ n ∈ K, x i n ∈ K := fun n hn => by
      simp only [hK, Submodule.mem_iInf, LinearMap.mem_ker] at hn ⊢
      intro j hj
      rw [← Module.End.mul_apply, (hxx j i).eq, Module.End.mul_apply, hn j hj, map_zero]
    have hKd : ∀ n ∈ K, d i n ∈ K := fun n hn => by
      simp only [hK, Submodule.mem_iInf, LinearMap.mem_ker] at hn ⊢
      intro j hj
      rw [← Module.End.mul_apply, (hxd (ne_of_mem_of_not_mem hj hi)).eq, Module.End.mul_apply,
        hn j hj, map_zero]
    have hRd : R.map (d i) ≤ R := by
      simp only [hR, Submodule.map_iSup]
      refine iSup₂_mono fun j _ => ?_
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨d i m, by rw [← Module.End.mul_apply, (hdd j i).eq, Module.End.mul_apply]⟩
    have hc := isCompl_ker_range (x := (x i).restrict hKx) (d := (d i).restrict hKd)
      (LinearMap.ext fun n => Subtype.ext (LinearMap.congr_fun (h i) n))
      (fun n => (hx i n).imp fun a ha => Subtype.ext <| by
        rw [Module.End.pow_restrict]; exact ha)
    constructor
    · rw [Submodule.disjoint_def]
      rintro n ⟨hn, hnK⟩ hn'
      obtain ⟨_, ⟨m, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hn'
      obtain ⟨mK, hmK, mR, hmR, rfl⟩ := Submodule.mem_sup.1 (ih.sup_eq_top ▸ Submodule.mem_top :
        m ∈ K ⊔ R)
      have hmR' : d i mR ∈ R := hRd ⟨mR, hmR, rfl⟩
      have hzero : d i mR + r = 0 := Submodule.disjoint_def.1 ih.disjoint _
        (by simpa [add_assoc] using sub_mem hnK (hKd mK hmK)) (add_mem hmR' hr)
      have hm : d i (mK + mR) + r = d i mK := by rw [map_add, add_assoc, hzero, add_zero]
      rw [hm] at hn ⊢
      exact congrArg Subtype.val (Submodule.disjoint_def.1 hc.disjoint ⟨d i mK, hKd mK hmK⟩
        (Subtype.ext hn) ⟨⟨mK, hmK⟩, rfl⟩)
    · rw [codisjoint_iff, eq_top_iff]
      intro n _
      obtain ⟨nK, hnK, nR, hnR, rfl⟩ := Submodule.mem_sup.1 (ih.sup_eq_top ▸ Submodule.mem_top :
        n ∈ K ⊔ R)
      refine add_mem ?_ (Submodule.mem_sup_right (Submodule.mem_sup_right hnR))
      obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top :
        (⟨nK, hnK⟩ : K) ∈ LinearMap.ker ((x i).restrict hKx) ⊔
          LinearMap.range ((d i).restrict hKd))
      obtain ⟨m, rfl⟩ := hq
      rw [← show (p : N) + d i m = nK from congrArg Subtype.val hpq]
      exact add_mem (Submodule.mem_sup_left ⟨congrArg Subtype.val hp, p.2⟩)
        (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨m, rfl⟩))

include h hxd hxx hdd hx in
/-- The transversal derivatives form a regular sequence: each is injective modulo the ranges of
any others. -/
theorem mem_iSup_range_of_apply_mem {s : Finset ι} {i : ι} (hi : i ∉ s) {n : N}
    (hn : d i n ∈ ⨆ j ∈ s, LinearMap.range (d j)) : n ∈ ⨆ j ∈ s, LinearMap.range (d j) := by
  have hc := isCompl_iInf_ker_iSup_range h hxd hxx hdd hx s
  set K := ⨅ j ∈ s, LinearMap.ker (x j) with hK
  set R := ⨆ j ∈ s, LinearMap.range (d j) with hR
  obtain ⟨nK, hnK, nR, hnR, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top :
    n ∈ K ⊔ R)
  have hR' : d i nR ∈ R := by
    refine (show R.map (d i) ≤ R from ?_) ⟨nR, hnR, rfl⟩
    simp only [hR, Submodule.map_iSup]
    refine iSup₂_mono fun j _ => ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨d i m, by rw [← Module.End.mul_apply, (hdd j i).eq, Module.End.mul_apply]⟩
  have hK' : d i nK ∈ K := by
    simp only [hK, Submodule.mem_iInf, LinearMap.mem_ker] at hnK ⊢
    intro j hj
    rw [← Module.End.mul_apply, (hxd (ne_of_mem_of_not_mem hj hi)).eq, Module.End.mul_apply,
      hnK j hj, map_zero]
  rw [map_add] at hn
  have h0 : d i nK = 0 := Submodule.disjoint_def.1 hc.disjoint _ hK'
    ((add_mem_cancel_right hR').1 hn)
  rw [(Submodule.eq_bot_iff _).1 (ker_eq_bot_of_commutator (h i) (hx i)) nK h0, zero_add]
  exact hnR

end WeylTorsion
