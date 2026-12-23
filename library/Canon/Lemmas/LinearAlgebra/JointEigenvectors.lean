/-
Joint eigenvectors of commuting endomorphisms.
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.LinearCombination

/-!
# Joint eigenvectors

* `Module.End.exists_forall_apply_eq_smul_of_commute`: commuting endomorphisms over an
  algebraically closed field have a joint eigenvector in every non-zero stable subspace.
* `Module.End.linearIndependent_of_forall_apply_eq_smul`: non-zero joint eigenvectors with
  different systems of eigenvalues are linearly independent.
-/

namespace Module.End

variable {k W T : Type*} [Field k] [AddCommGroup W] [Module k W]

/-- Commuting endomorphisms have a joint eigenvector in every non-zero stable subspace. -/
theorem exists_forall_apply_eq_smul_of_commute [IsAlgClosed k] [FiniteDimensional k W]
    (F : T → Module.End k W) (hF : ∀ s t, Commute (F s) (F t)) (Y : Submodule k W) (hY : Y ≠ ⊥)
    (hst : ∀ t, ∀ v ∈ Y, F t v ∈ Y) :
    ∃ v ∈ Y, v ≠ 0 ∧ ∀ t, ∃ c : k, F t v = c • v := by
  induction hd : finrank k Y using Nat.strong_induction_on generalizing Y with
  | _ d ih =>
    subst hd
    by_cases hall : ∀ t, ∃ c : k, ∀ v ∈ Y, F t v = c • v
    · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
      exact ⟨v, hv, hv0, fun t => (hall t).imp fun c hc => hc v hv⟩
    · push Not at hall
      obtain ⟨t, ht⟩ := hall
      have : Nontrivial Y := Submodule.nontrivial_iff_ne_bot.2 hY
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((F t).restrict (hst t))
      obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
      let Z := Y ⊓ (F t).eigenspace c
      have hwZ : (w : W) ∈ Z :=
        ⟨w.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hw.apply_eq_smul)⟩
      have hZ : Z ≠ ⊥ := fun h => hw.2 (Subtype.ext ((Submodule.eq_bot_iff Z).1 h _ hwZ))
      have hlt : finrank k Z < finrank k Y := by
        refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)
        obtain ⟨v, hv, hne⟩ := ht c
        exact hne (Module.End.mem_eigenspace_iff.1 (h.symm.le hv : v ∈ Z).2)
      obtain ⟨v, hv, hv0, hev⟩ := ih _ hlt Z hZ (fun s v hv => ⟨hst s v hv.1,
        Module.End.mem_eigenspace_iff.2 (by
          rw [← mul_apply, ← (hF s t).eq, mul_apply, Module.End.mem_eigenspace_iff.1 hv.2,
            map_smul])⟩) rfl
      exact ⟨v, hv.1, hv0, hev⟩

/-- Non-zero joint eigenvectors with different systems of eigenvalues are linearly
independent. -/
theorem linearIndependent_of_forall_apply_eq_smul {R : Type*} (F : T → Module.End k W)
    (χ : R → T → k) (hχ : Function.Injective χ) (v : R → W)
    (hv : ∀ r t, F t (v r) = χ r t • v r) (hv0 : ∀ r, v r ≠ 0) : LinearIndependent k v := by
  classical
  rw [linearIndependent_iff']
  intro s c hs
  induction s using Finset.induction generalizing c with
  | empty => simp
  | insert r s hr ih =>
    have hrest : ∀ u ∈ s, c u = 0 := by
      intro u hu
      obtain ⟨t, ht⟩ : ∃ t, χ u t ≠ χ r t := by
        by_contra hne
        push Not at hne
        exact hr (hχ (funext hne) ▸ hu)
      have h1 := congrArg (F t) hs
      simp only [map_sum, map_smul, map_zero, hv] at h1
      have h2 : ∑ i ∈ insert r s, (c i * (χ i t - χ r t)) • v i = 0 := by
        have : ∀ i, (c i * (χ i t - χ r t)) • v i = c i • χ i t • v i - χ r t • c i • v i :=
          fun i => by module
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.smul_sum, h1,
          hs, smul_zero, sub_zero]
      rw [Finset.sum_insert hr, sub_self, mul_zero, zero_smul, zero_add] at h2
      exact (mul_eq_zero.1 (ih _ h2 u hu)).resolve_right (sub_ne_zero.2 ht)
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [Finset.sum_insert hr, Finset.sum_eq_zero fun i hi => by rw [hrest i hi, zero_smul],
        add_zero] at hs
      exact (smul_eq_zero.1 hs).resolve_right (hv0 _)
    · exact hrest u hu

end Module.End
