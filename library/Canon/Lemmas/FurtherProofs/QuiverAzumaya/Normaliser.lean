/-
What normalises the quantum moment ideal is invariant under the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentNormalise

/-!
# The normaliser of the quantum moment ideal

The invariants of the small quantum group normalise the left ideal `I_q`.  Conversely let
`I_q r ⊆ I_q`.  The entries of `Λ^±_v(r)` have the same property, so the moment map equation gives
`Λ^+_v(r) = Λ^-_v(r)` modulo `I_q`.  One of these matrices is upper and the other lower triangular,
so `E_p` and `F_p` kill `r` and `K_(2 ε_a)` fixes it; `K_(ε_a)` fixes it as well, its order being
odd.

* `FurtherProofs.QuiverAzumaya.mul_detLambdaHom_mem`: the entries of `Λ^±_v(r)` normalise `I_q`.
* `FurtherProofs.QuiverAzumaya.mem_smallInvariants_of_mul_mem`: the invariance.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver QuantumGroup QuantumGroup.QuiverFrobenius ReductiveDatum

namespace FurtherProofs.QuiverAzumaya

variable {q : ℂˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ} {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}

/-- At an `ℓ`-th root of unity the elements `K_(ℓ μ)` act trivially. -/
theorem act_K_nsmul (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ) {ℓ : ℕ}
    (hq : q ^ ℓ = 1) (v : Q.I₀) (μ : (Fin (d v) → ℤ) →+ ℤ)
    (f : DetLocalizedQuantumQuiverAlgebra q Q d) :
    (ρ.atVertex v).act (RestrictedUq.K (gl (d v)).latticeDatum ℂ q (ℓ • μ)) f = f := by
  have h : comatrixHom (n := Unit) (ρ.atVertex v)
      (fun _ _ => RestrictedUq.K (gl (d v)).latticeDatum ℂ q (ℓ • μ))
      (fun _ _ => by simp [RestrictedUq.comul_K]) (fun _ _ => by simp [RestrictedUq.counit_K]) =
      Matrix.scalarAlgHom Unit ℂ :=
    DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => Matrix.ext fun a b => by
      have e : q ^ (vertexWeight v (Q.doubledSource x) (ℓ • μ) i -
          vertexWeight v (Q.doubledTarget x) (ℓ • μ) j) = 1 := by
        have hw : ∀ r (i : Fin (d r)), vertexWeight v r (ℓ • μ) i = ℓ * vertexWeight v r μ i :=
          fun r i => by unfold vertexWeight; split_ifs <;> simp
        rw [hw, hw, ← mul_sub, _root_.zpow_mul, _root_.zpow_natCast, hq, _root_.one_zpow]
      refine (hρ.act_K v x i j _).trans ?_
      rw [e]
      simp [Matrix.scalarAlgHom]
  exact congrFun (congrFun (DFunLike.congr_fun h f) ()) ()

variable [Fintype Q.I₁] {ξ : Q.I₀ → ℂˣ} {r : DetLocalizedQuantumQuiverAlgebra q Q d}

/-- **The entries of `Λ^σ_v(r)` normalise the moment ideal if `r` does.** -/
theorem mul_detLambdaHom_mem
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (hr : ∀ b ∈ reductionIdeal q ξ, b * r ∈ reductionIdeal q ξ) (v : Q.I₀) (σ : Bool)
    (i j : Fin (d v)) {b : DetLocalizedQuantumQuiverAlgebra q Q d} (hb : b ∈ reductionIdeal q ξ) :
    b * detLambdaHom q Q d v σ r i j ∈ reductionIdeal q ξ := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, side σ j < side σ i + n :=
    ⟨(side σ j - side σ i).toNat + 1, by omega⟩
  induction n generalizing i b with
  | zero =>
    rw [blockTriangular_detLambdaHom v σ σ (.inl rfl) r (by simpa using hn), mul_zero]
    exact zero_mem _
  | succ n ih =>
    set b' := (ρ.atVertex v).act (RestrictedUq.K _ ℂ q (-signedCoweight σ i)) b with hb'
    have hb'' : b' ∈ reductionIdeal q ξ := act_mem_momentIdeal hρ v _ hb _
    have hii : detLambdaHom q Q d v σ b' i i = b := by
      rw [detLambdaHom_apply_self hρ, hb', ← Module.End.mul_apply, ← map_mul,
        RestrictedUq.K_mul_K, add_neg_cancel, RestrictedUq.K_zero, map_one, Module.End.one_apply]
    have h := detLambdaHom_mem_momentIdeal v σ _ (hr b' hb'') i j
    rw [map_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hii] at h
    refine (Submodule.add_mem_iff_left _ (sum_mem fun m hm => ?_)).1 h
    rcases lt_trichotomy (side σ m) (side σ i) with h' | h' | h'
    · rw [blockTriangular_detLambdaHom v σ σ (.inl rfl) b' h', zero_mul]
      exact Submodule.zero_mem _
    · exact absurd (side_injective σ h') (Finset.ne_of_mem_erase hm)
    · exact ih m (detLambdaHom_mem_momentIdeal v σ _ hb'' i m) (by push_cast at hn; omega)

set_option backward.isDefEq.respectTransparency false in
/-- Modulo the moment ideal both block homomorphisms agree on its normaliser. -/
theorem detLambdaHom_sub_detLambdaHom_mem
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (hr : ∀ b ∈ reductionIdeal q ξ, b * r ∈ reductionIdeal q ξ) (v : Q.I₀) (i j : Fin (d v)) :
    detLambdaHom q Q d v true r i j - detLambdaHom q Q d v false r i j ∈ reductionIdeal q ξ := by
  have hp := sum_mem (t := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
    mul_detLambdaHom_mem hρ hr v true m j (Submodule.subset_span ⟨v, i, m, rfl⟩)
  have hn := sum_mem (t := Finset.univ) fun m (_ : m ∈ Finset.univ) =>
    Submodule.smul_mem (reductionIdeal q ξ) (detLambdaHom q Q d v false r i m)
      (Submodule.subset_span ⟨v, m, j, rfl⟩)
  have e := congrFun (congrFun (momentMap_mul_detLambdaHom (q := q) v r) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  simp only [smul_eq_mul, mul_sub, sub_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_ite, smul_zero, mul_ite, ite_mul, mul_zero, zero_mul, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hp hn
  have h := Submodule.smul_of_tower_mem _ ((ξ v)⁻¹ : ℂˣ).val (sub_mem hn hp)
  rw [e] at h
  convert h using 1
  rw [sub_sub_sub_cancel_left, ← smul_sub, smul_smul, Units.inv_mul, one_smul]

/-- **What normalises the moment ideal is an invariant of the small quantum group.** -/
theorem mem_smallInvariants_of_mul_mem {ℓ : ℕ} (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
    (hr : ∀ b ∈ reductionIdeal q ξ, b * r ∈ reductionIdeal q ξ) :
    r ∈ QuantumGlModuleAlgebra.smallInvariantLifts q ξ := by
  let ρ := DetLocalizedQuantumQuiverAlgebra.action Q d q
  have hρ := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action Q d q
  have hq2 : (q : ℂ) - ↑q⁻¹ ≠ 0 := fun h => by
    have h2 : ℓ ∣ 2 := hq.dvd_of_pow_eq_one 2 (by
      rw [sq]
      nth_rewrite 2 [sub_eq_zero.1 h]
      exact Units.mul_inv q)
    have := Nat.le_of_dvd two_pos h2
    interval_cases ℓ
    exact absurd hℓ (by decide)
  intro v
  have hsmul : ∀ {c : ℂ} {z : DetLocalizedQuantumQuiverAlgebra q Q d}, c ≠ 0 →
      c • z ∈ reductionIdeal q ξ → z ∈ reductionIdeal q ξ := fun {c z} hc h => by
    simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_of_tower_mem _ c⁻¹ h
  have hK : ∀ μ x z, (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ * x) z ∈ reductionIdeal q ξ →
      (ρ.atVertex v).act x z ∈ reductionIdeal q ξ := fun μ x z h => by
    have := act_mem_momentIdeal hρ v _ h (RestrictedUq.K _ ℂ q (-μ))
    rwa [← Module.End.mul_apply, ← map_mul, ← mul_assoc, RestrictedUq.K_mul_K, neg_add_cancel,
      RestrictedUq.K_zero, one_mul] at this
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · let S : AddSubgroup ((Fin (d v) → ℤ) →+ ℤ) :=
      { carrier := {μ | (ρ.atVertex v).act (RestrictedUq.K _ ℂ q μ) r - r ∈ reductionIdeal q ξ}
        zero_mem' := by simp [RestrictedUq.K_zero]
        add_mem' := fun {μ ν} hμ hν => by
          have h := add_mem (act_mem_momentIdeal hρ v _ hν (RestrictedUq.K _ ℂ q μ)) hμ
          rwa [map_sub, sub_add_sub_cancel, ← Module.End.mul_apply, ← map_mul,
            RestrictedUq.K_mul_K] at h
        neg_mem' := fun {μ} hμ => by
          have h := neg_mem (act_mem_momentIdeal hρ v _ hμ (RestrictedUq.K _ ℂ q (-μ)))
          rwa [map_sub, neg_sub, ← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_K,
            neg_add_cancel, RestrictedUq.K_zero, map_one, Module.End.one_apply] at h }
    have hS : ∀ a, signedCoweight true a ∈ S := fun a => by
      have h := act_mem_momentIdeal hρ v _ (detLambdaHom_sub_detLambdaHom_mem hρ hr v a a)
        (RestrictedUq.K _ ℂ q (signedCoweight true a))
      rw [detLambdaHom_apply_self hρ, detLambdaHom_apply_self hρ, map_sub, ← Module.End.mul_apply,
        ← map_mul, ← Module.End.mul_apply, ← map_mul, RestrictedUq.K_mul_K, RestrictedUq.K_mul_K,
        show signedCoweight true a + signedCoweight false a = 0 by simp [signedCoweight],
        RestrictedUq.K_zero, map_one, Module.End.one_apply] at h
      have hℓS : ℓ • signedCoweight true a ∈ S := by
        show _ ∈ reductionIdeal q ξ
        rw [act_K_nsmul hρ (Units.ext (by simpa using hq.pow_eq_one)), sub_self]
        exact Submodule.zero_mem _
      obtain ⟨m, rfl⟩ := hℓ
      have h' := sub_mem hℓS (S.nsmul_mem (show signedCoweight true a + signedCoweight true a ∈ S
        from h) m)
      convert h' using 1
      rw [← two_nsmul, ← mul_nsmul', mul_comm m 2, add_nsmul, one_nsmul, add_sub_cancel_left]
    have hμ : μ = ∑ a, μ (Pi.single a 1) • signedCoweight true a := by
      refine AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int ?_
      simp [signedCoweight_single]
    rw [hμ]
    exact S.sum_mem fun a _ => S.zsmul_mem (hS a) _
  · have h := detLambdaHom_sub_detLambdaHom_mem hρ hr v (lowIdx p) (highIdx p)
    rw [blockTriangular_detLambdaHom v true true (.inl rfl) r (by simp [side, lowIdx, highIdx]),
      detLambdaHom_false_succ hρ, zero_sub] at h
    exact hK _ _ _ (hsmul (neg_ne_zero.2 (mul_ne_zero hq2 q.ne_zero)) (neg_mem_iff.1 h))
  · have h := detLambdaHom_sub_detLambdaHom_mem hρ hr v (highIdx p) (lowIdx p)
    rw [blockTriangular_detLambdaHom v false false (.inl rfl) r (by simp [side, lowIdx, highIdx]),
      detLambdaHom_true_succ hρ, sub_zero] at h
    exact hK _ _ _ (hsmul hq2 h)

end FurtherProofs.QuiverAzumaya

end
