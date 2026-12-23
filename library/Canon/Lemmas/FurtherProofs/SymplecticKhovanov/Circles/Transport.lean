/-
Circles of isomorphic spaces with dots.
-/
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Same

/-!
# Transport of circles

## Main result

* `SeidelSmith.DottedSpace.HasCircles.of_isSame`: an isomorphism that moves the points and changes
  signs on some circles carries a basis of labellings to another one.
-/

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F]

/-- **Circles of isomorphic spaces.**  The isomorphism moves the point `p` to `g p`, and the sign of
the dot of `p` changes by a sign of its circle. -/
theorem HasCircles.of_isSame {V W : DottedSpace F} {m m' : ℕ} {C C' : Type*} [Fintype C]
    [DecidableEq C] [Fintype C'] [DecidableEq C'] {r : Fin m → C} {r' : Fin m' → C'} {g : ℕ → ℕ}
    {ε : ℕ → F} (h : V.IsSame (W.relabel g ε) 0) (hW : W.HasCircles r')
    (hg : ∀ p < m, g p < m') (hr : Function.Surjective r)
    (hr' : ∀ c, ∃ p : Fin m, r' ⟨g p, hg p p.2⟩ = c)
    (hrr : ∀ p q, r p = r q ↔ r' ⟨g p, hg p p.2⟩ = r' ⟨g q, hg q q.2⟩) {s : C → F}
    (hs : ∀ c, s c = 1 ∨ s c = -1) (hε : ∀ p : Fin m, ε p = (-1) ^ (p + g p) * s (r p)) :
    V.HasCircles r := by
  obtain ⟨σ, hσ⟩ : ∃ σ : C ≃ C', ∀ p : Fin m, r' ⟨g p, hg p p.2⟩ = σ (r p) := by
    choose q hq using hr
    refine ⟨.ofBijective (fun c => r' ⟨g (q c), hg _ (q c).2⟩) ⟨fun c d h => ?_, fun c => ?_⟩,
      fun p => ((hrr _ _).1 (hq (r p))).symm⟩
    · rw [← hq c, ← hq d, hrr]
      exact h
    · obtain ⟨p, rfl⟩ := hr' c
      exact ⟨r p, (hrr _ _).1 (hq (r p))⟩
  obtain ⟨e, he, he'⟩ : ∃ e : W.carrier ≃ₗ[F] V.carrier, (∀ k, ∀ x ∈ W.part k, e x ∈ V.part k) ∧
      ∀ p x, V.dot p (e x) = ε p • e (W.dot (g p) x) := by
    obtain ⟨e, he, he'⟩ := h.symm
    exact ⟨e, fun k x hx => by rw [← add_zero k, ← neg_zero]; exact he k x hx, fun p x =>
      (he' p x).symm.trans (map_smul e (ε p) (W.dot (g p) x))⟩
  obtain ⟨z, hz, hz'⟩ := hW
  have hu : ∀ l : C → Bool, IsUnit (∏ c, if l c then s c else 1) := fun l =>
    .mk0 _ (Finset.prod_ne_zero_iff.2 fun c _ => by
      split_ifs
      · rcases hs c with h | h <;> simp [h]
      · exact one_ne_zero)
  have hb : ∀ l, (((z.reindex (σ.symm.arrowCongr (.refl Bool))).map e).isUnitSMul hu) l =
      (∏ c, if l c then s c else 1) • e (z (l ∘ σ.symm)) := fun l => by
    rw [Module.Basis.isUnitSMul_apply, Module.Basis.map_apply, Module.Basis.reindex_apply]
    rfl
  refine ⟨((z.reindex (σ.symm.arrowCongr (.refl Bool))).map e).isUnitSMul hu, fun l => ?_,
    fun p l => ?_⟩
  · rw [hb]
    refine Submodule.smul_mem _ _ ?_
    convert he _ _ (hz (l ∘ σ.symm)) using 2
    simpa using (σ.sum_comp fun c => if l (σ.symm c) then (1 : ℤ) else -1)
  · have h1 := hz' ⟨g p, hg p p.2⟩ (l ∘ σ.symm)
    simp only [hσ, Function.comp_apply, σ.symm_apply_apply] at h1
    rw [hb, map_smul, he', h1]
    split_ifs with h2
    · simp
    · have h3 : (Function.update (l ∘ σ.symm) (σ (r p)) true) =
          Function.update l (r p) true ∘ σ.symm := by
        simp [Function.update_comp_equiv]
      have h4 : (∏ c, if Function.update l (r p) true c then s c else 1) =
          s (r p) * ∏ c, if l c then s c else 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (r p)),
          ← Finset.mul_prod_erase _ (fun c => if l c then s c else 1) (Finset.mem_univ (r p))]
        simp only [Function.update_self, h2, if_true, Bool.false_eq_true, if_false, one_mul]
        congr 1
        exact Finset.prod_congr rfl fun c hc => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
      have h5 : ((-1 : F) ^ g p) * (-1) ^ g p = 1 := by simp [← mul_pow]
      rw [hb, h3, h4, hε, map_smul, smul_smul, smul_smul, smul_smul, pow_add]
      congr 1
      linear_combination ((∏ c, if l c then s c else 1) * (-1) ^ p.val * s (r p)) * h5

end DottedSpace

end SeidelSmith
