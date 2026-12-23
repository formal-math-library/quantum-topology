import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SmoothingSystem

/-!
# Arcs run backwards

The arcs of a diagram of a marked surface, all run backwards, form a diagram.

## Main statements

* `Published.Links.IntegerLamination.isTransverseMulticurve_reverse`
-/

open Set
open scoped Manifold ContDiff

namespace Published.Links.IntegerLamination

open Canon.MarkedSurface

variable {M : Canon.MarkedSurface} {n : ℕ} {c : Fin n → ℝ → M.carrier}

/-- Arcs which form a diagram form one when they are run backwards. -/
theorem isTransverseMulticurve_reverse (h : IsTransverseMulticurve M (fun _ : Fin n ↦ true) c) :
    IsTransverseMulticurve M (fun _ : Fin n ↦ true) fun i t ↦ c i (1 - t) := by
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hI' : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨sub_pos.2 ht.2, sub_lt_self _ ht.1⟩
  have hv : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin M true (fun u ↦ c i (1 - u)) t =
      (-1 : ℝ) • curveVelocityWithin M true (c i) (1 - t) := fun i t ht ↦
    curveVelocityWithin_comp_domain (A := true) (g := fun u ↦ 1 - u)
      ((h.contMDiffOn i _ (hI t ht)).mdifferentiableWithinAt (by simp))
      ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt ht hI
  have he : ∀ b, 1 - endParam b = endParam !b := fun b ↦ by cases b <;> simp [endParam]
  have hev : ∀ i b, endVelocity M (fun u ↦ c i (1 - u)) b = endVelocity M (c i) !b := fun i b ↦ by
    rw [endVelocity, endVelocity, hv i _ (endParam_mem_paramDomain b), he, smul_smul]
    cases b <;> simp
  refine ⟨fun i h ↦ absurd h (by simp), fun i ↦ (h.contMDiffOn i).comp
    ((contDiff_const.sub contDiff_id).contMDiff.contMDiffOn) hI, fun i t ht ↦ ?_, fun i _ b ↦ ?_,
    fun i t ht ↦ h.2.2.2.2.1 i _ (hI' t ht), fun i j s hs t ht e hne ↦ ?_,
    fun i j k r hr s hs t ht hrs hst ↦ ?_, fun i j _ _ a b e hne r hr ↦ ?_⟩
  · rw [hv i t ht]
    exact smul_ne_zero (by norm_num) (h.2.2.1 i _ (hI t ht))
  · rw [hev]
    beta_reduce
    rw [he]
    exact h.2.2.2.1 i rfl !b
  · have h2 := h.2.2.2.2.2.1 i j _ (hI' s hs) _ (hI' t ht) e fun ⟨hij, k, hk⟩ ↦
      hne ⟨hij, -k, by push_cast; linarith⟩
    rw [hv i s (Ioo_subset_Icc_self hs), hv j t (Ioo_subset_Icc_self ht)]
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    have h3 := LinearIndependent.pair_iff.1 h2 (-a) (-b) (by simpa [smul_smul] using hab)
    exact ⟨neg_eq_zero.1 h3.1, neg_eq_zero.1 h3.2⟩
  · have key : ∀ {x y : ℝ}, (∃ m : ℤ, 1 - y = 1 - x + m) → ∃ m : ℤ, y = x + m := fun ⟨m, hm⟩ ↦
      ⟨-m, by push_cast; linarith⟩
    exact (h.2.2.2.2.2.2.1 i j k _ (hI' r hr) _ (hI' s hs) _ (hI' t ht) hrs hst).imp
      (And.imp_right key) (Or.imp (And.imp_right key) (And.imp_right key))
  · rw [hev, hev]
    beta_reduce at e
    rw [he, he] at e
    exact h.2.2.2.2.2.2.2 i j rfl rfl _ _ e (fun h' ↦ hne ⟨h'.1, by simpa using h'.2⟩) r hr

end Published.Links.IntegerLamination
