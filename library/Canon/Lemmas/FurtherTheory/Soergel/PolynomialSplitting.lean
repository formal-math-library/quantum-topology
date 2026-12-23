/-
A module with an operator that has divided powers of a translation is free over its polynomials.
-/
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Modules with a translation

An operator `a` on a module, with operators `Δ m` that behave like the divided powers of a
derivation whose value at `a` is one, makes the module the polynomials in `a` with coefficients in
the quotient by the image of `a`.

## Main definitions

* `FurtherTheory.IsTranslation a Δ`: the operators `Δ m` are such a family for `a`.
* `FurtherTheory.IsTranslation.expansion`: the expansion of a vector in the powers of `a`.

## Main results

* `FurtherTheory.IsTranslation.bijective_expansion`.
* `FurtherTheory.exists_tensorEquiv`: with an exterior variable as well, the module is the tensor
  product of the coefficients with the dual numbers' polynomials.
-/

open Polynomial DualNumber TensorProduct

noncomputable section

namespace FurtherTheory

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A family `Δ` of operators that behaves towards the operator `a` as the divided powers of a
derivation towards a variable of derivative one, and of which long products kill every vector. -/
structure IsTranslation (a : Module.End R V) (Δ : ℕ → Module.End R V) : Prop where
  zero : Δ 0 = 1
  succ_mul : ∀ m, Δ (m + 1) * a = a * Δ (m + 1) + Δ m
  finite : ∀ v, ∃ N : ℕ, ∀ l : List ℕ, N ≤ l.sum → (l.map Δ).prod v = 0

namespace IsTranslation

variable {a : Module.End R V} {Δ : ℕ → Module.End R V} (h : IsTranslation a Δ)

include h

theorem exists_apply_eq_zero (v : V) : ∃ N : ℕ, ∀ m, N ≤ m → Δ m v = 0 := by
  obtain ⟨N, hN⟩ := h.finite v
  exact ⟨N, fun m hm => by simpa using hN [m] (by simpa using hm)⟩

theorem succ_apply (m : ℕ) (v : V) : Δ (m + 1) (a v) = a (Δ (m + 1) v) + Δ m v :=
  LinearMap.congr_fun (h.succ_mul m) v

/-- The expansion of a vector in the powers of `a`, with coefficients modulo the image of `a`. -/
def expansion : V →ₗ[R] ℕ →₀ V ⧸ LinearMap.range a where
  toFun v := Finsupp.ofSupportFinite (fun m => (LinearMap.range a).mkQ (Δ m v)) <| by
    obtain ⟨N, hN⟩ := h.exists_apply_eq_zero v
    refine (Set.finite_lt_nat N).subset fun m hm => ?_
    by_contra hlt
    exact hm ((congrArg _ (hN m (not_lt.1 hlt))).trans (map_zero _))
  map_add' v w := by
    ext m
    simp [Finsupp.ofSupportFinite_coe]
  map_smul' c v := by
    ext m
    simp [Finsupp.ofSupportFinite_coe]

theorem expansion_apply (v : V) (m : ℕ) :
    h.expansion v m = (LinearMap.range a).mkQ (Δ m v) :=
  rfl

/-- The operator `a` raises the exponents by one. -/
theorem expansion_mul (v : V) :
    h.expansion (a v) = (h.expansion v).mapDomain Nat.succ := by
  ext m
  rw [expansion_apply]
  cases m with
  | zero =>
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), h.zero, Module.End.one_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩
  | succ m =>
    rw [Finsupp.mapDomain_apply Nat.succ_injective, h.succ_apply, map_add, expansion_apply,
      add_eq_right]
    exact (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self a _)

theorem expansion_pow (v : V) (m : ℕ) :
    h.expansion ((a ^ m) v) = (h.expansion v).mapDomain (· + m) := by
  induction m with
  | zero => exact Finsupp.mapDomain_id.symm
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, h.expansion_mul, ih, ← Finsupp.mapDomain_comp]
    rfl

/-- The expansion determines the vector. -/
theorem injective_expansion : Function.Injective h.expansion := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hpow : ∀ N : ℕ, ∃ w, (a ^ N) w = v ∧ h.expansion w = 0 := by
    intro N
    induction N with
    | zero => exact ⟨v, rfl, hv⟩
    | succ N ih =>
      obtain ⟨w, hw, h0⟩ := ih
      have hw0 : (LinearMap.range a).mkQ w = 0 := by
        simpa [h.expansion_apply, h.zero] using DFunLike.congr_fun h0 0
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 hw0
      refine ⟨u, by rw [pow_succ, Module.End.mul_apply, hu, hw], ?_⟩
      refine Finsupp.mapDomain_injective Nat.succ_injective ?_
      rw [← h.expansion_mul, hu, h0, Finsupp.mapDomain_zero]
  obtain ⟨N, hN⟩ := h.exists_apply_eq_zero v
  obtain ⟨w, hw, -⟩ := hpow N
  by_contra hne
  have hw0 : w ≠ 0 := fun h0 => hne (by rw [← hw, h0, map_zero])
  have hex : ∃ d : ℕ, ∀ m, d ≤ m → Δ m w = 0 := h.exists_apply_eq_zero w
  classical
  have hd := Nat.find_spec hex
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 => hw0 (by
    simpa [h.zero] using hd 0 h0.le)
  have hdw : Δ d w ≠ 0 := fun h0 => Nat.find_min hex (m := d) (by omega) fun m hm => by
    rcases hm.eq_or_lt with rfl | hm
    · exact h0
    · exact hd m (by omega)
  have key : ∀ j : ℕ, Δ (d + j) ((a ^ j) w) = Δ d w ∧
      ∀ m, d + j < m → Δ m ((a ^ j) w) = 0 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, fun m hm => hd m (by omega)⟩
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine ⟨?_, fun m hm => ?_⟩
      · rw [← add_assoc, h.succ_apply, ih.2 _ (Nat.lt_succ_self _), map_zero, zero_add, ih.1]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
        rw [Nat.succ_eq_add_one, h.succ_apply, ih.2 _ (by omega), ih.2 _ (by omega), map_zero,
          add_zero]
  exact hdw (by rw [← (key N).1, hw, hN _ (Nat.le_add_left N d)])

/-- Every polynomial is the expansion of a vector. -/
theorem surjective_expansion : Function.Surjective h.expansion := by
  have key : ∀ (N : ℕ) (v : V), (∀ l : List ℕ, N ≤ l.sum → (l.map Δ).prod v = 0) → ∀ m,
      Finsupp.single m ((LinearMap.range a).mkQ v) ∈ LinearMap.range h.expansion := by
    intro N
    induction N with
    | zero =>
      intro v hv m
      rw [show v = 0 by simpa using hv [] le_rfl, map_zero, Finsupp.single_zero]
      exact zero_mem _
    | succ N ih =>
      intro v hv m
      have hx : h.expansion ((a ^ m) v) = Finsupp.single m ((LinearMap.range a).mkQ v) +
          ∑ i ∈ Finset.range N, Finsupp.single (i + 1 + m)
            ((LinearMap.range a).mkQ (Δ (i + 1) v)) := by
        have hsum : h.expansion v = ∑ i ∈ Finset.range (N + 1), Finsupp.single i
            ((LinearMap.range a).mkQ (Δ i v)) := by
          ext i
          rw [Finsupp.finsetSum_apply, h.expansion_apply]
          by_cases hi : i < N + 1
          · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun j _ hj =>
              Finsupp.single_eq_of_ne (Ne.symm hj), Finsupp.single_eq_same]
          · have h0 : Δ i v = 0 := by simpa using hv [i] (by simpa using not_lt.1 hi)
            rw [h0, map_zero]
            refine (Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne fun hij => hi ?_).symm
            rw [hij]
            exact Finset.mem_range.1 hj
        rw [h.expansion_pow, hsum, Finsupp.mapDomain_finsetSum, Finset.sum_range_succ', add_comm]
        simp [Finsupp.mapDomain_single, h.zero]
      rw [← sub_eq_iff_eq_add] at hx
      rw [← hx]
      refine sub_mem ⟨_, rfl⟩ (sum_mem fun i _ => ih _ (fun l hl => ?_) _)
      have := hv (l ++ [i + 1]) (by simp; omega)
      simpa using this
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 fun f _ => ?_)
  induction f using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem (hf trivial) (hg trivial)
  | single m w =>
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
    obtain ⟨N, hN⟩ := h.finite v
    exact key N v hN m

/-- **The module is the polynomials in `a` over the quotient by the image of `a`.** -/
theorem bijective_expansion : Function.Bijective h.expansion :=
  ⟨h.injective_expansion, h.surjective_expansion⟩

end IsTranslation

variable {k H W : Type*} [CommRing k] [AddCommGroup H] [Module k H] [AddCommGroup W] [Module k W]

/-- **Free modules over the polynomials in `x` with an exterior variable `θ`.** -/
theorem exists_tensorEquiv {x θ : Module.End k H} (e : H ≃ₗ[k] (ℕ →₀ W) × (ℕ →₀ W))
    (hx : ∀ z, e (x z) = ((e z).1.mapDomain Nat.succ, (e z).2.mapDomain Nat.succ))
    (hθ : ∀ z, e (θ z) = (0, (e z).1)) :
    ∃ E : k[ε][X] ⊗[k] W ≃ₗ[k] H, (∀ p w, E ((X * p) ⊗ₜ w) = x (E (p ⊗ₜ w))) ∧
      (∀ p w, E ((C ε * p) ⊗ₜ w) = θ (E (p ⊗ₜ w))) ∧
      ∀ (m : ℕ) w, E ((X ^ m : k[ε][X]) ⊗ₜ w) = e.symm (Finsupp.single m w, 0) := by
  have hθθ : θ * θ = 0 := LinearMap.ext fun z => e.injective (by
    rw [Module.End.mul_apply, hθ, hθ, LinearMap.zero_apply, map_zero]
    rfl)
  have hxθ : Commute θ x := LinearMap.ext fun z => e.injective (by
    rw [Module.End.mul_apply, Module.End.mul_apply, hθ, hx, hx, hθ, Finsupp.mapDomain_zero])
  let φ₀ : k[ε] →ₐ[k] Module.End k H := DualNumber.lift ⟨(Algebra.ofId k _, θ), hθθ,
    fun a => (Algebra.commutes a θ).symm⟩
  have hφ₀ : ∀ a, Commute (φ₀ a) x := fun a => by
    rw [DualNumber.lift_apply_apply]
    exact Commute.add_left (Algebra.commutes _ x) (Commute.mul_left (Algebra.commutes _ x) hxθ)
  let φ : k[ε][X] →ₐ[k] Module.End k H := Polynomial.eval₂AlgHom φ₀ x hφ₀
  have hφX : φ X = x := Polynomial.eval₂_X _ _
  have hφε : φ (C ε) = θ := (Polynomial.eval₂_C _ _).trans (DualNumber.lift_apply_eps _)
  let s : W →ₗ[k] H := e.symm.toLinearMap ∘ₗ LinearMap.inl k _ _ ∘ₗ Finsupp.lsingle 0
  let F : k[ε][X] ⊗[k] W →ₗ[k] H := TensorProduct.lift
    ((LinearMap.lcomp k H s) ∘ₗ φ.toLinearMap)
  have hF : ∀ p w, F (p ⊗ₜ w) = φ p (s w) := fun p w => rfl
  have hFX : ∀ (m : ℕ) w, F ((X ^ m : k[ε][X]) ⊗ₜ w) = e.symm (Finsupp.single m w, 0) := by
    intro m w
    rw [hF, map_pow, hφX]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      refine e.injective ?_
      rw [hx, e.apply_symm_apply, e.apply_symm_apply, Finsupp.mapDomain_single,
        Finsupp.mapDomain_zero]
  have hFε : ∀ (m : ℕ) w, F ((C ε * X ^ m : k[ε][X]) ⊗ₜ w) = e.symm (0, Finsupp.single m w) := by
    intro m w
    rw [hF, map_mul, hφε, Module.End.mul_apply, ← hF, hFX]
    exact e.injective (by rw [hθ, e.apply_symm_apply, e.apply_symm_apply])
  let G : H →ₗ[k] k[ε][X] ⊗[k] W := (LinearMap.coprod
    (Finsupp.lsum k fun m => TensorProduct.mk k k[ε][X] W (X ^ m))
    (Finsupp.lsum k fun m => TensorProduct.mk k k[ε][X] W (C ε * X ^ m))) ∘ₗ e.toLinearMap
  have hG₁ : ∀ m w, G (e.symm (Finsupp.single m w, 0)) = (X ^ m : k[ε][X]) ⊗ₜ w := by
    intro m w
    simp [G]
  have hG₂ : ∀ m w, G (e.symm (0, Finsupp.single m w)) = (C ε * X ^ m : k[ε][X]) ⊗ₜ w := by
    intro m w
    simp [G]
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, fun p w => ?_, fun p w => ?_, hFX⟩
  · refine LinearMap.ext fun z => ?_
    obtain ⟨fg, rfl⟩ := e.symm.surjective z
    refine LinearMap.congr_fun (f := (F ∘ₗ G) ∘ₗ e.symm.toLinearMap) (g := e.symm.toLinearMap)
      (LinearMap.prod_ext (Finsupp.lhom_ext fun m w => ?_) (Finsupp.lhom_ext fun m w => ?_)) fg
    · exact (congrArg F (hG₁ m w)).trans (hFX m w)
    · exact (congrArg F (hG₂ m w)).trans (hFε m w)
  · refine TensorProduct.ext' fun p w => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_tmul, map_add, map_add, hp, hq]
    | monomial m c =>
      have hc : (monomial m c : k[ε][X]) = c.fst • X ^ m + c.snd • (C ε * X ^ m) := by
        have h : c = c.fst • (1 : k[ε]) + c.snd • (ε : k[ε]) := by ext <;> simp
        conv_lhs => rw [h]
        rw [← C_mul_X_pow_eq_monomial, C_add, ← smul_C, ← smul_C, C_1, add_mul, smul_mul_assoc,
          smul_mul_assoc, one_mul]
      rw [hc, add_tmul, ← smul_tmul', ← smul_tmul', map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, hFX, hFε, hG₁, hG₂]
  · change F _ = x (F _)
    rw [hF, hF, map_mul, hφX, Module.End.mul_apply]
  · change F _ = θ (F _)
    rw [hF, hF, map_mul, hφε, Module.End.mul_apply]
end FurtherTheory
