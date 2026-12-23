/-
Integrable modules of an affine Lie algebra are simple.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Energy
import Canon.Lemmas.FurtherProofs.AffineModules.Labels

/-!
# Integrable highest weight modules are simple

An integrable highest weight module of an affine Lie algebra of level `K` is simple, and the
multiples of its generator are its only vectors killed by the raising generators (Kac).  Such a
vector of content `c` has a weight with natural values, and the energy operator then gives `c = 0`.
So the module maps to every module of level `K` with a vector of the same highest weight on which
the lowering generators act nilpotently.

## Main results

* `LieAlgebra.AffineDatum.IsIntegrable.content_eq_zero`
* `LieAlgebra.AffineDatum.IsIntegrable.eq_bot_or_top`
* `LieAlgebra.AffineDatum.IsIntegrable.mem_span`
* `LieAlgebra.AffineDatum.IsIntegrable.exists_hom`, `exists_equiv`
-/

noncomputable section

open scoped TensorProduct
open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

open AffineLaurent LaurentSeries

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g] {D : AffineDatum ι g}

/-- A combination of the contents with positive coefficients vanishes for the content zero only. -/
theorem content_eq_zero_of_sum {K : ℂ} {w w' : ι → ℂ} {a b : Option ι → ℕ}
    (ha : ∀ o, D.value K w o = a o) (hb : ∀ o, D.value K w' o = b o) {c : Option ι → ℕ}
    (h : 2 * (K + D.coxeter) * -(c none : ℂ) =
      ∑ j, ((c (some j) : ℂ) - c none * (D.comark j * D.ratio j)) * (w j + w' j + 2) / D.ratio j) :
    c = 0 := by
  have hr : ∀ j, (D.ratio j : ℂ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
  have h1 : (c none : ℂ) * (a none + b none + 2) +
      ∑ j, (c (some j) : ℂ) * (a (some j) + b (some j) + 2) / D.ratio j = 0 := by
    have h2 : ∀ j, ((c (some j) : ℂ) - c none * (D.comark j * D.ratio j)) * (w j + w' j + 2) /
        D.ratio j = (c (some j) : ℂ) * (a (some j) + b (some j) + 2) / D.ratio j -
          c none * (D.comark j * w j + D.comark j * w' j + 2 * D.comark j) := fun j => by
      rw [← ha, ← hb, value, value]
      have := hr j
      field_simp
    rw [sum_congr rfl fun j _ => h2 j, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      sum_add_distrib, ← mul_sum, coxeter] at h
    rw [← ha, ← hb, value, value]
    push_cast at h
    linear_combination -h
  have h3 : (c none : ℚ) * (a none + b none + 2) +
      ∑ j, (c (some j) : ℚ) * (a (some j) + b (some j) + 2) / D.ratio j = 0 :=
    Rat.cast_injective (α := ℂ) (by push_cast; exact h1)
  have h4 : ∀ j, 0 ≤ (c (some j) : ℚ) * (a (some j) + b (some j) + 2) / D.ratio j := fun j => by
    positivity
  rw [add_eq_zero_iff_of_nonneg (by positivity) (sum_nonneg fun j _ => h4 j),
    sum_eq_zero_iff_of_nonneg fun j _ => h4 j] at h3
  refine funext fun o => ?_
  cases o with
  | none => exact_mod_cast (mul_eq_zero.1 h3.1).resolve_right (by positivity)
  | some j =>
    have := h3.2 j (mem_univ j)
    have hj : (D.ratio j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (D.ratio_pos j).ne'
    rw [div_eq_zero_iff, or_iff_left hj] at this
    exact_mod_cast (mul_eq_zero.1 this).resolve_right (by positivity)

/-- The level of an integrable module is not critical. -/
theorem add_coxeter_ne_zero (D : AffineDatum ι g) (K : ℕ) : (K : ℂ) + D.coxeter ≠ 0 := by
  rw [coxeter]
  exact_mod_cast (by omega : K + (1 + ∑ i, D.comark i) ≠ 0)

/-- The weight of the vectors of content `c` at a coroot of the finite-dimensional algebra. -/
theorem contentWeight_some {a : Option ι → ℂ} (c : Option ι → ℕ) (i : ι) :
    contentWeight (fun o p => D.matrix p o) a c (some i) =
      a (some i) - ∑ j, ((c (some j) : ℂ) - c none * (D.comark j * D.ratio j)) * D.gen.A j i := by
  have h := D.mark_eq i
  push_cast at h
  simp only [contentWeight, Fintype.sum_option, matrix]
  push_cast
  rw [h]
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, mul_comm (D.gen.A _ i : ℂ)]
  ring

/-- The contents are separated by their weights and the number of generators of degree `-1`. -/
theorem content_eq_of_weight {a : Option ι → ℂ} {c c' : Option ι → ℕ} (h0 : c none = c' none)
    (h : ∀ i, contentWeight (fun o p => D.matrix p o) a c (some i) =
      contentWeight (fun o p => D.matrix p o) a c' (some i)) : c = c' := by
  classical
  have h1 : (fun j => (c (some j) : ℤ) - c' (some j)) = 0 := by
    refine Matrix.eq_zero_of_vecMul_eq_zero D.gen.nondegen.det_ne_zero (funext fun i => ?_)
    have := h i
    rw [contentWeight_some, contentWeight_some, sub_right_inj, h0, ← sub_eq_zero,
      ← sum_sub_distrib] at this
    simp only [← sub_mul, sub_sub_sub_cancel_right] at this
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct]
    exact_mod_cast this
  refine funext fun o => ?_
  cases o with
  | none => exact h0
  | some j => exact_mod_cast sub_eq_zero.1 (congrFun h1 j)

variable [DecidableEq ι] [LieAlgebra.IsSimple ℂ g] [FiniteDimensional ℂ g]
  {K : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : D.LevelModule (K : ℂ) M} {w : ι → ℂ}
  {u v : M}

/-- The generator is the only vector of an integrable module that the raising generators kill,
among those which have a content. -/
theorem IsIntegrable.content_eq_zero (h : D.IsIntegrable ρ w v) (hu : u ≠ 0)
    (he : ∀ o, ρ.toLieHom (D.e o) u = 0) {c : Option ι → ℕ}
    (hc : u ∈ loweredSpace ρ.toLieHom D.f v c) : c = 0 := by
  have hρ := isSmoothModule_of_cyclic h.pos h.gen
  have hu' : D.IsHighest ρ
      (fun i => contentWeight (fun o p => D.matrix p o) (D.value K w) c (some i)) u :=
    isHighest_of_e hρ he fun i => by
      have := coroot_apply_loweredSpace D.isChevalley (a := D.value K w)
        (fun o => by rw [e_lie_f, h.h_apply]) hc (some i)
      rwa [e_lie_f] at this
  choose a ha using h.toIsHighest.exists_natCast h.ne_zero h.nil
  choose b hb using hu'.exists_natCast hu fun o => h.exists_pow_f o u
  obtain ⟨Δ, hΔ⟩ := h.toIsHighest.exists_energy (hρ := hρ)
  have := energy_sub (D.add_coxeter_ne_zero K) h.toIsHighest hu' h.ne_zero hu hΔ
    (energy_loweredSpace (D.add_coxeter_ne_zero K) hΔ hc) _ fun i => contentWeight_some c i
  rw [sub_add_cancel_left] at this
  exact content_eq_zero_of_sum ha hb this

/-- A vector in a subspace which the energy operator and the coroots map to itself is a sum of
vectors in it which have contents. -/
theorem IsIntegrable.exists_finsupp (h : D.IsIntegrable ρ w v) {hρ : IsSmoothModule ρ}
    {S : Submodule ℂ M} (hE : ∀ u ∈ S, energy ρ hρ u ∈ S)
    (hH : ∀ i, ∀ u ∈ S, ρ.toLieHom (D.h (some i)) u ∈ S) (hu : u ∈ S) :
    ∃ x : (Option ι → ℕ) →₀ M, (∀ c, x c ∈ loweredSpace ρ.toLieHom D.f v c ∧ x c ∈ S) ∧
      x.sum (fun _ y => y) = u := by
  obtain ⟨Δ, hΔ⟩ := h.toIsHighest.exists_energy (hρ := hρ)
  obtain ⟨x, hx, hxu⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ u).1
    (h.toIsHighest.iSup_loweredSpace h.gen ▸ Submodule.mem_top)
  have hS := mem_of_sum_mem_of_eigen
    (fun o : Option ι => o.elim (energy ρ hρ) fun i => ρ.toLieHom (D.h (some i)))
    (fun (c : Option ι → ℕ) o => o.elim (Δ + c none) fun i =>
      contentWeight (fun o p => D.matrix p o) (D.value K w) c (some i))
    (fun c c' hc => content_eq_of_weight
      (Nat.cast_injective (add_left_cancel (congrFun hc none))) fun i => congrFun hc (some i))
    (S := S) (fun o u hu => by
      cases o with
      | none => exact hE u hu
      | some i => exact hH i u hu) x.support x (fun c _ o => by
      cases o with
      | none => exact energy_loweredSpace (D.add_coxeter_ne_zero K) hΔ (hx c)
      | some i =>
        have := coroot_apply_loweredSpace D.isChevalley (a := D.value K w)
          (fun o => by rw [e_lie_f, h.h_apply]) (hx c) (some i)
        rwa [e_lie_f] at this) (show x.sum (fun _ y => y) ∈ S from hxu.symm ▸ hu)
  refine ⟨x, fun c => ⟨hx c, ?_⟩, hxu⟩
  by_cases hc : c ∈ x.support
  · exact hS c hc
  · rw [Finsupp.notMem_support_iff.1 hc]
    exact zero_mem _

/-- An integrable module is simple. -/
theorem IsIntegrable.eq_bot_or_top (h : D.IsIntegrable ρ w v) {S : Submodule ℂ M}
    (hS : ∀ x, ∀ u ∈ S, ρ.toLieHom x u ∈ S) : S = ⊥ ∨ S = ⊤ := by
  refine or_iff_not_imp_left.2 fun hS0 => h.gen S ?_ hS
  have key : ∀ (n : ℕ) (c : Option ι → ℕ), ∑ o, c o = n → ∀ u ∈ S,
      u ∈ loweredSpace ρ.toLieHom D.f v c → u ≠ 0 → v ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc u huS hu hu0
      by_cases he : ∀ o, ρ.toLieHom (D.e o) u = 0
      · obtain rfl := h.content_eq_zero hu0 he hu
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (loweredSpace_zero_le hu)
        exact (S.smul_mem_iff (left_ne_zero_of_smul hu0)).1 huS
      · push Not at he
        obtain ⟨o, ho⟩ := he
        obtain ⟨c', rfl, hc'⟩ := exists_pow_raise_mem D.isChevalley h.e_apply
          (a := D.value K w) (fun o => by rw [e_lie_f, h.h_apply]) hu o 1 (by rwa [pow_one])
        rw [pow_one] at hc'
        refine ih _ ?_ c' rfl _ (hS _ _ huS) hc' ho
        rw [← hc]
        simp [sum_add_distrib]
  obtain ⟨u, huS, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  obtain ⟨x, hx, hxu⟩ := h.exists_finsupp (hρ := isSmoothModule_of_cyclic h.pos h.gen)
    (fun _ hu => energy_mem hS hu) (fun i => hS _) huS
  obtain ⟨c, hc⟩ : x.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hu0 (by simpa using hxu.symm)
  exact key _ c rfl _ (hx c).2 (hx c).1 (Finsupp.mem_support_iff.1 hc)

/-- The highest weight vectors of an integrable module are the multiples of its generator. -/
theorem IsIntegrable.mem_span (h : D.IsIntegrable ρ w v) (he : ∀ o, ρ.toLieHom (D.e o) u = 0) :
    u ∈ Submodule.span ℂ {v} := by
  let S : Submodule ℂ M := ⨅ o, LinearMap.ker (ρ.toLieHom (D.e o))
  have hS : ∀ u, u ∈ S ↔ ∀ o, ρ.toLieHom (D.e o) u = 0 := fun u => by simp [S]
  have hρ := isSmoothModule_of_cyclic h.pos h.gen
  have hE : ∀ u ∈ S, energy ρ hρ u ∈ S := fun u hu => by
    rw [hS] at hu ⊢
    intro o
    cases o with
    | none =>
      have := energy_mono (hρ := hρ) (D.add_coxeter_ne_zero K) 1 D.F u
      rw [show ρ.toLieHom (D.mono 1 D.F) u = 0 from hu none, map_zero, smul_zero, sub_zero] at this
      exact this.symm
    | some i =>
      have := energy_mono (hρ := hρ) (D.add_coxeter_ne_zero K) 0 (D.gen.e i) u
      rw [show ρ.toLieHom (D.mono 0 (D.gen.e i)) u = 0 from hu (some i), map_zero, smul_zero,
        sub_zero] at this
      exact this.symm
  have hH : ∀ i, ∀ u ∈ S, ρ.toLieHom (D.h (some i)) u ∈ S := fun i u hu => by
    rw [hS] at hu ⊢
    intro o
    rw [rep_apply_apply, hu, map_zero, zero_add, ← lie_skew, h_lie_e, map_neg, map_zsmul,
      LinearMap.neg_apply, LinearMap.smul_apply, hu, smul_zero, neg_zero]
  obtain ⟨x, hx, rfl⟩ := h.exists_finsupp hE hH ((hS u).2 he)
  refine sum_mem fun c _ => ?_
  by_cases hc : x c = 0
  · rw [hc]; exact zero_mem _
  · have := hx c
    rw [h.content_eq_zero hc ((hS _).1 (hx c).2) (hx c).1] at this ⊢
    exact loweredSpace_zero_le this.1

end LieAlgebra.AffineDatum

end
