import Canon.Other.Proofs.Lemmas.Analysis.PlaneSmale

/-!
# Inverse families of increasing functions of the line

A smooth family of increasing bijections of the line, with positive derivative, has a smooth
inverse family.  This gives the inverses of shears of the plane that depend on parameters.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology Manifold

namespace HandleCalculus

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth family of bijections of the line with positive derivatives has a smooth inverse
family. -/
theorem exists_inverse_increasingFamily {φ : P → ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ fun q : P × ℝ => φ q.1 q.2) (hpos : ∀ p x, 0 < deriv (φ p) x)
    (hsurj : ∀ p, Surjective (φ p)) :
    ∃ ψ : P → ℝ → ℝ, ContDiff ℝ ∞ (fun q : P × ℝ => ψ q.1 q.2) ∧
      (∀ p x, ψ p (φ p x) = x) ∧ ∀ p x, φ p (ψ p x) = x := by
  set G : P × ℝ → P × ℝ := fun q => (q.1, φ q.1 q.2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk hφ
  have hGb : Bijective G := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      simp only [hG, Prod.mk.injEq] at h
      obtain ⟨rfl, h₂⟩ := h
      rw [(strictMono_of_deriv_pos (hpos a₁)).injective h₂]
    · obtain ⟨x, hx⟩ := hsurj y.1 y.2
      exact ⟨(y.1, x), Prod.ext rfl hx⟩
  have hGd : ∀ q, Bijective (fderiv ℝ G q) := by
    intro q
    have hdq := (hφ.differentiable (by simp) q).hasFDerivAt
    have hGq : HasFDerivAt G ((ContinuousLinearMap.fst ℝ P ℝ).prod
        (fderiv ℝ (fun x : P × ℝ => φ x.1 x.2) q)) q := hasFDerivAt_fst.prodMk hdq
    have hsl : fderiv ℝ (fun x : P × ℝ => φ x.1 x.2) q (0, 1) = deriv (φ q.1) q.2 := by
      have hline : HasDerivAt (fun x : ℝ => (q.1, x)) ((0 : P), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hdq.comp_hasDerivAt q.2 hline).deriv.symm
    have hinj : Injective (fderiv ℝ G q) := by
      rw [hGq.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero,
        Prod.snd_zero] at h₁ h₂
      rw [show v = v.2 • ((0 : P), (1 : ℝ)) from Prod.ext (by simp [h₁]) (by simp),
        map_smul, hsl, smul_eq_mul, mul_eq_zero] at h₂
      exact Prod.ext h₁ (h₂.resolve_right (hpos q.1 q.2).ne')
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ G q).toLinearMap) hinj⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) ∞ G := fun q =>
    Canon.isLocalDiffeomorphAt_of_injOn isOpen_univ hGs.contMDiff.contMDiffOn hGb.1.injOn
      (fun r _ => by rw [mfderiv_eq_fderiv]; exact hGd r) (mem_univ q)
  set D := hloc.diffeomorphOfBijective hGb
  refine ⟨fun p x => (D.symm (p, x)).2, (contMDiff_iff_contDiff.1 D.symm.contMDiff).snd,
    fun p x => ?_, fun p x => ?_⟩
  · exact congrArg Prod.snd (D.symm_apply_apply (p, x))
  · have h : G (D.symm (p, x)) = (p, x) := D.apply_symm_apply (p, x)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    change φ (D.symm (p, x)).1 (D.symm (p, x)).2 = x at h₂
    rwa [show (D.symm (p, x)).1 = p from h₁] at h₂

end HandleCalculus
