/-
The second Frobenius–Schur indicator of a simple module over a semisimple Hopf algebra.
-/
import Canon.Hopf.Irreducible
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Representation
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant forms and the second Frobenius–Schur indicator

Let `H` be a Hopf algebra over an algebraically closed field `k`, let `Λ` be a right integral
with `ε Λ = 1` and symmetric coproduct, as for semisimple `H` in characteristic zero
(`Canon.Lemmas.Hopf.InvolutorySemisimple`), and let `ρ` be an irreducible representation of
`H` on `V`. The operator `P = (ρ ⊗ ρ) (Δ Λ)` of `V ⊗ V` is the projection onto the invariants,
it commutes with the flip when `Δ Λ` is symmetric, and `tr (flip ∘ P) = χ (∑ Λ₁ Λ₂)`.
A linear form on `V ⊗ V` is invariant exactly when it is fixed by `P`; as a map `V → V*` it is
then an intertwiner, so by Schur's lemma the invariant forms are at most a line. So the trace is
`0` when there is none, and otherwise the sign by which the flip acts on that line.

## Main results

* `Hopf.trace_mul'_comul_cases`: the value of `χ (∑ Λ₁ Λ₂)` and the forms that go with it.
* `Hopf.trace_mul'_comul_eq_zero_iff`, `Hopf.trace_mul'_comul_eq_one_iff`,
  `Hopf.trace_mul'_comul_mem_and_eq_neg_one_iff`: the Frobenius–Schur theorem of Linchenko and
  Montgomery.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

namespace Hopf

section FlipTrace

variable {k H V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
  [Module.Free k V] [Module.Finite k V]

/-- `tr (flip ∘ (f ⊗ g)) = tr (f ∘ g)`. -/
theorem trace_comm_comp_map (f g : Module.End k V) :
    LinearMap.trace k (V ⊗[k] V)
        ((TensorProduct.comm k V V).toLinearMap ∘ₗ TensorProduct.map f g) =
      LinearMap.trace k V (f * g) := by
  classical
  let b := Module.Free.chooseBasis k V
  rw [LinearMap.trace_eq_matrix_trace k (b.tensorProduct b),
    LinearMap.trace_eq_matrix_trace k b, LinearMap.toMatrix_mul, Matrix.trace, Matrix.trace,
    Fintype.sum_prod_type]
  simp only [Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply,
    Module.Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]

/-- `tr (flip ∘ (ρ ⊗ ρ) (Δ a)) = χ (∑ a₁ a₂)`. -/
theorem trace_comm_comp_tensorRep [Ring H] [Bialgebra k H]
    (ρ : H →ₐ[k] Module.End k V) (a : H) :
    LinearMap.trace k (V ⊗[k] V) ((TensorProduct.comm k V V).toLinearMap ∘ₗ tensorRep ρ ρ a) =
      LinearMap.trace k V (ρ (LinearMap.mul' k H (comul a))) := by
  rw [tensorRep_eq_sum]
  conv_rhs => rw [← (ℛ k a).eq]
  rw [← Module.End.mul_eq_comp, Finset.mul_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_eq_comp, trace_comm_comp_map, LinearMap.mul'_apply, map_mul ρ]

end FlipTrace

section Schur

variable {k H V : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V] [Module k V]
  {ρ : H →ₐ[k] Module.End k V}

/-- An irreducible representation of a finite-dimensional algebra is finite-dimensional. -/
theorem IsIrreducibleRep.finiteDimensional [FiniteDimensional k H] (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional k V := by
  obtain ⟨_, hρ⟩ := hρ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : H →ₗ[k] V := LinearMap.applyₗ v ∘ₗ ρ.toLinearMap
  rcases hρ (LinearMap.range f) (fun a w ⟨h, hw⟩ => ⟨a * h, by subst hw; simp [f]⟩) with h | h
  · exact absurd ((Submodule.mem_bot k).1 (h ▸ ⟨1, by simp [f]⟩ : v ∈ (⊥ : Submodule k V))) hv
  · exact FiniteDimensional.of_surjective f (LinearMap.range_eq_top.1 h)

/-- A non-zero intertwiner out of an irreducible representation is injective. -/
theorem IsIrreducibleRep.ker_eq_bot {W : Type*} [AddCommGroup W] [Module k W]
    {σ : H →ₐ[k] Module.End k W} (hρ : IsIrreducibleRep ρ) {f : V →ₗ[k] W}
    (hf : IsRepHom ρ σ f) (h0 : f ≠ 0) : LinearMap.ker f = ⊥ := by
  rcases hρ.2 (LinearMap.ker f) (fun a w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hf.apply, hw, map_zero]) with h | h
  · exact h
  · exact absurd (LinearMap.ker_eq_top.1 h) h0

/-- **Schur's lemma**: an endomorphism of an irreducible finite-dimensional representation over
an algebraically closed field is a scalar. -/
theorem IsIrreducibleRep.exists_eq_smul [IsAlgClosed k] [FiniteDimensional k V]
    (hρ : IsIrreducibleRep ρ) {f : Module.End k V} (hf : IsRepHom ρ ρ f) :
    ∃ c : k, f = c • LinearMap.id := by
  have := hρ.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  by_contra hne
  have hg : IsRepHom ρ ρ (f - c • LinearMap.id) := fun a => by
    ext v
    simp [hf.apply a v]
  have hinj := hρ.ker_eq_bot hg (sub_ne_zero.2 hne)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine hv.2 (LinearMap.ker_eq_bot'.1 hinj v ?_)
  simp [hv.apply_eq_smul]

end Schur

section Forms

variable {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  {ρ : H →ₐ[k] Module.End k V} {β : V →ₗ[k] V →ₗ[k] k}

/-- A map `V → V*` that intertwines `ρ` with its dual is an invariant form:
`∑ β(h₁ v, h₂ w) = ε h β(v, w)`. -/
theorem lift_comp_tensorRep_of_isRepHom (hβ : IsRepHom ρ (dualRep ρ) β) (h : H) :
    TensorProduct.lift β ∘ₗ tensorRep ρ ρ h = counit (R := k) h • TensorProduct.lift β := by
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, tensorRep_eq_sum, LinearMap.sum_apply, map_sum]
  simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, hβ.apply, dualRep_apply_apply,
    LinearMap.smul_apply, smul_eq_mul]
  simp only [← Module.End.mul_apply, ← map_mul]
  rw [← map_sum, ← LinearMap.sum_apply, ← map_sum, sum_antipode_mul_eq_smul]
  simp

/-- An invariant form, read as a map `V → V*`, intertwines `ρ` with its dual:
`β(h v, w) = β(v, S h w)`. -/
theorem isRepHom_of_lift_comp_tensorRep
    (hβ : ∀ h : H,
      TensorProduct.lift β ∘ₗ tensorRep ρ ρ h = counit (R := k) h • TensorProduct.lift β) :
    IsRepHom ρ (dualRep ρ) β := by
  intro h
  ext v w
  have hd : ∀ a b : H, ∑ i ∈ (ℛ k a).index,
      β (ρ ((ℛ k a).left i) v) (ρ ((ℛ k a).right i) (ρ b w)) =
        counit (R := k) a * β v (ρ b w) := by
    intro a b
    have := LinearMap.congr_fun (hβ a) (v ⊗ₜ ρ b w)
    simpa [tensorRep_eq_sum] using this
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k] k :=
    TensorProduct.lift (LinearMap.mk₂ k
      (fun a (t : H ⊗[k] H) => β (ρ a v)
        (ρ (LinearMap.mul' k H ((antipode k).lTensor H t)) w))
      (by simp) (by simp) (by simp) (by simp))
  have hF : ∀ a b c : H, F (a ⊗ₜ (b ⊗ₜ c)) = β (ρ a v) (ρ b (ρ (antipode k c) w)) := by
    simp [F]
  calc
    β (ρ h v) w
      = ∑ i ∈ (ℛ k h).index, F ((ℛ k h).left i ⊗ₜ comul ((ℛ k h).right i)) := by
        have e : ∀ i, F ((ℛ k h).left i ⊗ₜ comul ((ℛ k h).right i)) =
            counit (R := k) ((ℛ k h).right i) * β (ρ ((ℛ k h).left i) v) w := fun i => by
          simp [F, mul_antipode_lTensor_comul_apply, Algebra.algebraMap_eq_smul_one]
        simp only [e]
        have hh : h = ∑ i ∈ (ℛ k h).index,
            counit (R := k) ((ℛ k h).right i) • (ℛ k h).left i := by
          have e := congrArg (TensorProduct.rid k H) (sum_tmul_counit_eq (ℛ k h))
          simp only [map_sum, TensorProduct.rid_tmul, one_smul] at e
          exact e.symm
        conv_lhs => rw [hh]
        simp
    _ = F ((comul (R := k)).lTensor H (comul h)) := by
        conv_rhs => rw [← (ℛ k h).eq]
        simp
    _ = F (TensorProduct.assoc k H H H ((comul (R := k)).rTensor H (comul h))) := by
        rw [coassoc_apply]
    _ = ∑ i ∈ (ℛ k h).index, ∑ j ∈ (ℛ k ((ℛ k h).left i)).index,
          β (ρ ((ℛ k ((ℛ k h).left i)).left j) v)
            (ρ ((ℛ k ((ℛ k h).left i)).right j) (ρ (antipode k ((ℛ k h).right i)) w)) := by
        conv_lhs => rw [← (ℛ k h).eq]
        rw [map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.rTensor_tmul]
        conv_lhs => rw [← (ℛ k ((ℛ k h).left i)).eq]
        simp [TensorProduct.sum_tmul, hF]
    _ = ∑ i ∈ (ℛ k h).index, counit (R := k) ((ℛ k h).left i) *
          β v (ρ (antipode k ((ℛ k h).right i)) w) :=
        Finset.sum_congr rfl fun i _ => hd _ _
    _ = β v (ρ (antipode k h) w) := by
        conv_rhs => rw [← sum_counit_smul (ℛ k h)]
        simp

/-- A non-zero invariant form on an irreducible finite-dimensional representation is
nondegenerate and, read as a map `V → V*`, is bijective. -/
theorem IsIrreducibleRep.bijective_of_isRepHom [FiniteDimensional k V] (hρ : IsIrreducibleRep ρ)
    (hβ : IsRepHom ρ (dualRep ρ) β) (h0 : β ≠ 0) : Function.Bijective β := by
  have hinj : Function.Injective β := LinearMap.ker_eq_bot.1 (hρ.ker_eq_bot hβ h0)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := k) (V := V)).symm).1 hinj⟩

/-- A bilinear form whose map `V → V*` is bijective is nondegenerate. -/
theorem nondegenerate_of_bijective {β : LinearMap.BilinForm k V} (hβ : Function.Bijective β) :
    β.Nondegenerate := by
  refine ⟨fun v hv => hβ.1 (by ext w; simp [hv w]), fun w hw => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff k w).1 fun φ => ?_
  obtain ⟨v, rfl⟩ := hβ.2 φ
  exact hw v

end Forms

section Main

variable {k H V : Type*} [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V] {ρ : H →ₐ[k] Module.End k V}

/-- Two invariant forms on an irreducible representation over an algebraically closed field are
proportional, once the first is not zero. -/
theorem IsIrreducibleRep.exists_form_eq_smul (hρ : IsIrreducibleRep ρ)
    {β γ : V →ₗ[k] V →ₗ[k] k} (hβ : IsRepHom ρ (dualRep ρ) β) (h0 : β ≠ 0)
    (hγ : IsRepHom ρ (dualRep ρ) γ) : ∃ c : k, γ = c • β := by
  let e := LinearEquiv.ofBijective β (hρ.bijective_of_isRepHom hβ h0)
  have he : IsRepHom ρ (dualRep ρ) e.toLinearMap := hβ
  obtain ⟨c, hc⟩ := hρ.exists_eq_smul (he.symm.comp hγ)
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  have h := congrArg e (LinearMap.congr_fun hc v)
  simpa [e] using h

/-- **The second Frobenius–Schur indicator.** Let `Λ` be a right integral of counit `1`
with symmetric coproduct and `ρ` an irreducible representation over an algebraically closed
field. Either every invariant form on `V` is zero and `χ (∑ Λ₁ Λ₂) = 0`, or there is a non-zero
invariant form `β` with `β(w, v) = c β(v, w)`, where `c` is the sign `χ (∑ Λ₁ Λ₂)`, and every
invariant form is a multiple of `β`. Invariant forms are here the intertwiners `V → V*`. -/
theorem trace_mul'_comul_cases (hρ : IsIrreducibleRep ρ) {Λ : H} (hr : IsRightIntegral k Λ)
    (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k H H (comul Λ) = comul Λ) :
    (LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = 0 ∧
        ∀ γ : V →ₗ[k] V →ₗ[k] k, IsRepHom ρ (dualRep ρ) γ → γ = 0) ∨
      ∃ (c : k) (β : V →ₗ[k] V →ₗ[k] k), (c = 1 ∨ c = -1) ∧
        LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = c ∧ β ≠ 0 ∧
        IsRepHom ρ (dualRep ρ) β ∧ (∀ v w, β w v = c * β v w) ∧
        ∀ γ : V →ₗ[k] V →ₗ[k] k, IsRepHom ρ (dualRep ρ) γ → ∃ a : k, γ = a • β := by
  set P : Module.End k (V ⊗[k] V) := tensorRep ρ ρ Λ with hP
  set τ := (TensorProduct.comm k V V).toLinearMap with hτ
  rw [← trace_comm_comp_tensorRep, ← hP, ← hτ]
  let c₂ : (V ⊗[k] V →ₗ[k] k) → (V →ₗ[k] V →ₗ[k] k) := fun ℓ =>
    (TensorProduct.mk k V V).compr₂ ℓ
  have hc₂ : ∀ ℓ, TensorProduct.lift (c₂ ℓ) = ℓ := fun ℓ => TensorProduct.ext' fun v w => rfl
  have hfix : ∀ ℓ : V ⊗[k] V →ₗ[k] k, ∀ h, (ℓ ∘ₗ P) ∘ₗ tensorRep ρ ρ h =
      counit (R := k) h • (ℓ ∘ₗ P) := fun ℓ h => by
    rw [LinearMap.comp_assoc, hP, ← Module.End.mul_eq_comp, ← map_mul, hr h, map_smul,
      LinearMap.comp_smul]
  have hinv : ∀ ℓ : V ⊗[k] V →ₗ[k] k, IsRepHom ρ (dualRep ρ) (c₂ (ℓ ∘ₗ P)) := fun ℓ =>
    isRepHom_of_lift_comp_tensorRep fun h => by rw [hc₂]; exact hfix ℓ h
  have hPfix : ∀ γ : V →ₗ[k] V →ₗ[k] k, IsRepHom ρ (dualRep ρ) γ →
      TensorProduct.lift γ ∘ₗ P = TensorProduct.lift γ := fun γ hγ => by
    rw [hP, lift_comp_tensorRep_of_isRepHom hγ, h1, one_smul]
  by_cases hP0 : P = 0
  · refine Or.inl ⟨by simp [hP0], fun γ hγ => ?_⟩
    have := hPfix γ hγ
    rw [hP0, LinearMap.comp_zero] at this
    ext v w
    simpa using (LinearMap.congr_fun this (v ⊗ₜ w)).symm
  · obtain ⟨φ, hφ⟩ : ∃ φ : V ⊗[k] V →ₗ[k] k, φ ∘ₗ P ≠ 0 := by
      by_contra! h
      exact hP0 (LinearMap.ext fun x => (Module.forall_dual_apply_eq_zero_iff k (P x)).1
        fun φ => by simpa using LinearMap.congr_fun (h φ) x)
    set β := c₂ (φ ∘ₗ P) with hβ
    set ℓ := TensorProduct.lift β with hℓ
    have hℓ' : ℓ = φ ∘ₗ P := hc₂ _
    have hβ0 : β ≠ 0 := fun h => hφ (by rw [← hℓ', hℓ, h]; ext; simp)
    have hβi : IsRepHom ρ (dualRep ρ) β := hinv φ
    have hmul : ∀ ψ : V ⊗[k] V →ₗ[k] k, ∃ a : k, ψ ∘ₗ P = a • ℓ := fun ψ => by
      obtain ⟨a, ha⟩ := hρ.exists_form_eq_smul hβi hβ0 (hinv ψ)
      refine ⟨a, ?_⟩
      rw [← hc₂ (ψ ∘ₗ P), ha]
      exact TensorProduct.ext' fun v w => by simp [hℓ]
    have hcomm : τ ∘ₗ P = P ∘ₗ τ := by
      rw [hP, tensorRep_apply]
      conv_rhs => rw [← hc]
      generalize comul (R := k) Λ = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        exact TensorProduct.ext' fun v w => (by simp [hτ, Module.endTensorEndAlgHom_apply])
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    obtain ⟨c, hcτ⟩ : ∃ c : k, ℓ ∘ₗ τ = c • ℓ := by
      obtain ⟨a, ha⟩ := hmul (φ ∘ₗ τ)
      exact ⟨a, by rw [← ha, hℓ', LinearMap.comp_assoc, ← hcomm, LinearMap.comp_assoc]⟩
    have hflip : ∀ v w, β w v = c * β v w := fun v w => by
      simpa [hℓ, hτ] using LinearMap.congr_fun hcτ (v ⊗ₜ w)
    obtain ⟨x, hx⟩ : ∃ x, ℓ x = 1 := by
      have hℓ0 : ℓ ≠ 0 := hℓ' ▸ hφ
      obtain ⟨y, hy⟩ : ∃ y, ℓ y ≠ 0 := by
        by_contra! h
        exact hℓ0 (LinearMap.ext h)
      exact ⟨(ℓ y)⁻¹ • y, by simp [hy]⟩
    have hsign : c = 1 ∨ c = -1 := by
      have h2 := LinearMap.congr_fun hcτ (τ x)
      have hττ : τ (τ x) = x := by simp [hτ]
      have h3 := LinearMap.congr_fun hcτ x
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, hττ, hx] at h2 h3
      rw [h3] at h2
      exact mul_self_eq_one_iff.1 (by linear_combination -h2)
    have hrank : P = dualTensorHom k _ _ (ℓ ⊗ₜ[k] P x) := LinearMap.ext fun y => by
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun ψ => ?_)
      obtain ⟨a, ha⟩ := hmul ψ
      have hy : ψ (P y) = a * ℓ y := LinearMap.congr_fun ha y
      have hax : ψ (P x) = a := by simpa [hx] using LinearMap.congr_fun ha x
      simp [hy, hax, mul_comm]
    refine Or.inr ⟨c, β, hsign, ?_, hβ0, hβi, hflip,
      fun γ hγ => hρ.exists_form_eq_smul hβi hβ0 hγ⟩
    have hτP : τ ∘ₗ P = dualTensorHom k _ _ (ℓ ⊗ₜ[k] τ (P x)) := LinearMap.ext fun y => by
      conv_lhs => rw [LinearMap.comp_apply, hrank]
      simp
    have hPx : ℓ (P x) = 1 := by
      have := LinearMap.congr_fun (hPfix β hβi) x
      simpa [← hℓ, hx] using this
    rw [hτP, LinearMap.trace_eq_contract_apply, contractLeft_apply]
    have := LinearMap.congr_fun hcτ (P x)
    simpa [hPx] using this

/-- A pointwise invariant form is an intertwiner `V → V*`, and conversely. -/
theorem isRepHom_dualRep_iff_invariant {k H V : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup V] [Module k V] {ρ : H →ₐ[k] Module.End k V} {β : V →ₗ[k] V →ₗ[k] k} :
    IsRepHom ρ (dualRep ρ) β ↔ ∀ (h : H) (v w : V),
      TensorProduct.lift β (tensorRep ρ ρ h (v ⊗ₜ[k] w)) = counit (R := k) h * β v w := by
  refine ⟨fun hβ h v w => ?_, fun hβ => isRepHom_of_lift_comp_tensorRep fun h =>
    TensorProduct.ext' fun v w => by simpa using hβ h v w⟩
  simpa using LinearMap.congr_fun (lift_comp_tensorRep_of_isRepHom hβ h) (v ⊗ₜ w)

/-- The indicator `χ (∑ Λ₁ Λ₂)` of an irreducible representation vanishes exactly when the
representation is not isomorphic to its dual. -/
theorem trace_mul'_comul_eq_zero_iff (hρ : IsIrreducibleRep ρ) {Λ : H}
    (hr : IsRightIntegral k Λ) (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k H H (comul Λ) = comul Λ) :
    LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = 0 ↔
      ¬ ∃ e : V ≃ₗ[k] Module.Dual k V, IsRepHom ρ (dualRep ρ) e.toLinearMap := by
  rcases trace_mul'_comul_cases hρ hr h1 hc with ⟨h0, hno⟩ | ⟨c, β, hc1, hval, hβ0, hβ, -, -⟩
  · refine iff_of_true h0 fun ⟨e, he⟩ => ?_
    have := hρ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (e.map_eq_zero_iff.1 (LinearMap.congr_fun (hno _ he) v))
  · refine iff_of_false ?_ (not_not.2
      ⟨LinearEquiv.ofBijective β (hρ.bijective_of_isRepHom hβ hβ0), hβ⟩)
    rw [hval]
    rcases hc1 with rfl | rfl <;> simp

/-- For `s` a sign, the indicator `χ (∑ Λ₁ Λ₂)` of an irreducible representation is `s` exactly
when some nondegenerate invariant form satisfies `β(w, v) = s β(v, w)`. -/
theorem trace_mul'_comul_eq_iff (hρ : IsIrreducibleRep ρ) {Λ : H}
    (hr : IsRightIntegral k Λ) (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k H H (comul Λ) = comul Λ) {s : k} (hs : s ≠ 0) :
    LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = s ↔
      ∃ β : LinearMap.BilinForm k V, β ≠ 0 ∧ IsRepHom ρ (dualRep ρ) β ∧ β.Nondegenerate ∧
        ∀ v w, β w v = s * β v w := by
  rcases trace_mul'_comul_cases hρ hr h1 hc with
    ⟨h0, hno⟩ | ⟨c, β, -, hval, hβ0, hβ, hflip, hall⟩
  · rw [h0]
    exact iff_of_false (Ne.symm hs) fun ⟨γ, hγ0, hγ, _⟩ => hγ0 (hno γ hγ)
  · rw [hval]
    constructor
    · rintro rfl
      exact ⟨β, hβ0, hβ, nondegenerate_of_bijective (hρ.bijective_of_isRepHom hβ hβ0), hflip⟩
    · rintro ⟨γ, hγ0, hγ, -, hγflip⟩
      obtain ⟨a, rfl⟩ := hall γ hγ
      obtain ⟨v, w, hvw⟩ : ∃ v w, (a • β) v w ≠ 0 := by
        by_contra! h
        exact hγ0 (LinearMap.ext₂ h)
      have h := hγflip v w
      simp only [LinearMap.smul_apply, smul_eq_mul] at h hvw
      rw [hflip v w] at h
      exact mul_right_cancel₀ hvw (by linear_combination h)

/-- The indicator `χ (∑ Λ₁ Λ₂)` of an irreducible representation is `1` exactly when there is a
nondegenerate symmetric invariant form. -/
theorem trace_mul'_comul_eq_one_iff (hρ : IsIrreducibleRep ρ) {Λ : H}
    (hr : IsRightIntegral k Λ) (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k H H (comul Λ) = comul Λ) :
    LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = 1 ↔
      ∃ β : LinearMap.BilinForm k V, β.Nondegenerate ∧ (∀ v w, β v w = β w v) ∧
        ∀ (h : H) (v w : V),
          TensorProduct.lift β (tensorRep ρ ρ h (v ⊗ₜ[k] w)) = counit (R := k) h * β v w := by
  rw [trace_mul'_comul_eq_iff hρ hr h1 hc one_ne_zero]
  refine ⟨fun ⟨β, _, hβ, hn, hs⟩ => ⟨β, hn, fun v w => by rw [hs, one_mul],
    isRepHom_dualRep_iff_invariant.1 hβ⟩, fun ⟨β, hn, hs, hβ⟩ => ⟨β, ?_,
    isRepHom_dualRep_iff_invariant.2 hβ, hn, fun v w => by rw [hs, one_mul]⟩⟩
  rintro rfl
  have := hρ.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (hn.1 v fun w => rfl)

/-- The indicator `χ (∑ Λ₁ Λ₂)` of an irreducible representation is `0`, `1` or `-1`, and it is
`-1` exactly when there is a non-zero nondegenerate skew-symmetric invariant form. -/
theorem trace_mul'_comul_mem_and_eq_neg_one_iff (hρ : IsIrreducibleRep ρ) {Λ : H}
    (hr : IsRightIntegral k Λ) (h1 : counit (R := k) Λ = 1)
    (hc : TensorProduct.comm k H H (comul Λ) = comul Λ) :
    (LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = 0 ∨
        LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = 1 ∨
        LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = -1) ∧
      (LinearMap.trace k V (ρ (LinearMap.mul' k H (comul Λ))) = -1 ↔
        ∃ β : LinearMap.BilinForm k V, β ≠ 0 ∧
          (∀ (h : H) (v w : V),
            TensorProduct.lift β (tensorRep ρ ρ h (v ⊗ₜ[k] w)) = counit (R := k) h * β v w) ∧
          β.Nondegenerate ∧ ∀ v w, β w v = -β v w) := by
  constructor
  · rcases trace_mul'_comul_cases hρ hr h1 hc with ⟨h0, -⟩ | ⟨c, β, hc1, hval, -⟩
    · exact Or.inl h0
    · rw [hval]
      exact Or.inr hc1
  · rw [trace_mul'_comul_eq_iff hρ hr h1 hc (neg_ne_zero.2 one_ne_zero)]
    refine exists_congr fun β => ?_
    rw [isRepHom_dualRep_iff_invariant]
    simp only [neg_mul, one_mul]

end Main

end Hopf
