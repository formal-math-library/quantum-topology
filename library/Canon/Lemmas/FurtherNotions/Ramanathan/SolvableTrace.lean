/-
Nilpotent elements of solvable Lie algebras and traces.
-/
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.LieTheorem

/-!
# Nilpotent elements in representations of solvable Lie algebras

A Lie algebra with a faithful representation by nilpotent endomorphisms is solvable.  Conversely, by
Lie's theorem a solvable Lie algebra acts by triangular matrices, so the product of a nilpotent
element with any other element has trace zero.

## Main results

* `LieAlgebra.isSolvable_of_forall_isNilpotent`: Lie algebras of nilpotent endomorphisms.
* `LieAlgebra.trace_mul_eq_zero_of_isSolvable`: the trace of the product.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra

/-- A Lie algebra with a faithful representation by nilpotent endomorphisms is solvable. -/
theorem isSolvable_of_forall_isNilpotent {K L A : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [Ring A] [Algebra K A] {f : L →ₗ⁅K⁆ A}
    (hf : Function.Injective f) (h : ∀ x, IsNilpotent (f x)) : IsSolvable L := by
  have : LieRing.IsNilpotent L := (isNilpotent_iff_forall (R := K)).2 fun x ↦ by
    obtain ⟨n, hn⟩ := ad_nilpotent_of_nilpotent (R := K) (h x)
    refine ⟨n, LinearMap.ext fun y ↦ hf ?_⟩
    have key (m : ℕ) : f ((ad K L x ^ m) y) = (ad K A (f x) ^ m) (f y) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih, ad_apply,
          ad_apply, LieHom.map_lie]
    rw [key, hn, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  infer_instance

/-- **Nilpotent elements of a solvable Lie algebra.** In a representation over an algebraically
closed field of characteristic zero the product of a nilpotent element with any other has trace
zero. -/
theorem trace_mul_eq_zero_of_isSolvable {K L V : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [IsSolvable L] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : L →ₗ⁅K⁆ Module.End K V) {x : L} (hx : IsNilpotent (f x)) (y : L) :
    LinearMap.trace K V (f x * f y) = 0 := by
  let _ := LieRingModule.compLieHom V f
  have := LieModule.compLieHom V f
  have hf (a : L) (v : V) : ⁅a, v⁆ = f a v := rfl
  suffices key : ∀ W : LieSubmodule K L V, ∃ n, ∀ v, ((f x * f y) ^ n) v ∈ W by
    obtain ⟨n, hn⟩ := key ⊥
    exact (LinearMap.isNilpotent_trace_of_isNilpotent
      ⟨n, LinearMap.ext fun v ↦ (LieSubmodule.mem_bot _).1 (hn v)⟩).eq_zero
  intro W
  induction W using (wellFounded_gt (α := LieSubmodule K L V)).induction with
  | _ W ih =>
    by_cases hW : W = ⊤
    · exact ⟨0, fun v ↦ hW ▸ LieSubmodule.mem_top _⟩
    have : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 fun h ↦
      hW (LieSubmodule.toSubmodule_injective h)
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K L (V ⧸ W)
    obtain ⟨⟨q, hq⟩, hq0⟩ := exists_ne (0 : LieModule.weightSpace (V ⧸ W) χ)
    rw [LieModule.mem_weightSpace] at hq
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hv : v ∉ W := fun hv ↦ hq0 (Subtype.ext ((Submodule.Quotient.mk_eq_zero _).2 hv))
    have hav (a : L) : f a v - χ a • v ∈ W := (Submodule.Quotient.eq _).1 (hq a)
    have hfW (a : L) {w : V} (hw : w ∈ W) : f a w ∈ W := W.lie_mem hw
    let W' : LieSubmodule K L V :=
      { W.toSubmodule ⊔ Submodule.span K {v} with
        lie_mem := fun {a u} hu ↦ by
          obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
          refine Submodule.mem_sup.2 ⟨f a w + c • (f a v - χ a • v),
            add_mem (hfW a hw) (W.smul_mem c (hav a)), (c * χ a) • v,
            Submodule.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
          rw [hf, map_add, map_smul, smul_sub, smul_smul]
          abel }
    have hvW' : v ∈ W' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    obtain ⟨n, hn⟩ := ih W' (lt_of_le_of_ne (fun w hw ↦ Submodule.mem_sup_left hw)
      fun h ↦ hv (h ▸ hvW'))
    have hχx : χ x = 0 := by
      obtain ⟨m, hm⟩ := hx
      have key (m : ℕ) : (f x ^ m) v - χ x ^ m • v ∈ W := by
        induction m with
        | zero => simp
        | succ m ih =>
          have h : (f x ^ (m + 1)) v - χ x ^ (m + 1) • v =
              f x ((f x ^ m) v - χ x ^ m • v) + χ x ^ m • (f x v - χ x • v) := by
            rw [pow_succ', Module.End.mul_apply, map_sub, map_smul, smul_sub, smul_smul, ← pow_succ]
            abel
          rw [h]
          exact add_mem (hfW x ih) (W.smul_mem _ (hav x))
      have h := key m
      rw [hm, LinearMap.zero_apply, zero_sub, neg_mem_iff] at h
      by_contra h0
      exact hv ((Submodule.smul_mem_iff W.toSubmodule (pow_ne_zero m h0)).1 h)
    refine ⟨n + 1, fun u ↦ ?_⟩
    rw [pow_succ', Module.End.mul_apply]
    obtain ⟨w, hw, z, hz, h⟩ := Submodule.mem_sup.1 (hn u)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h1 := hav x
    rw [hχx, zero_smul, sub_zero] at h1
    have h2 : f x (f y v) ∈ W := by
      rw [← sub_add_cancel (f y v) (χ y • v), map_add, map_smul]
      exact add_mem (hfW x (hav y)) (W.smul_mem _ h1)
    rw [← h, map_add, map_smul, Module.End.mul_apply, Module.End.mul_apply]
    exact add_mem (hfW x (hfW y hw)) (W.smul_mem _ h2)

end LieAlgebra
