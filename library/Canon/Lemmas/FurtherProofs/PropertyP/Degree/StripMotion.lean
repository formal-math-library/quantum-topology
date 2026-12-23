/-
The translations and rotations of a manifold which is covered by the plane times a closed surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.KernelForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripField

/-!
# Translations and rotations of a covered product

The translations of the plane move a manifold which is covered by the product of the plane and a
closed surface.  They are holomorphic for the complex structure which the normal of the surface
gives.

## Main result

* `FurtherProofs.PropertyP.IsStripCover.exists_isPlaneMotion`: the motions and the projection.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The derivative of a translation of the plane. -/
theorem hasMFDerivAt_add_left (c : ℂ) (z : ℂ × R) :
    HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun z : ℂ × R => (z.1 + c, z.2)) z
      (.id ℝ (ℂ × ℂ)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w + c) z.1 (.id ℝ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) z.1).add_const c).hasMFDerivAt
  exact (h1.comp z (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (x := z))).prodMk
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (x := z))

theorem frameDeriv_planeFrame_exp (i : Fin 2) (w : ℂ) :
    frameDeriv planeFrame i (fun w => Complex.exp (2 * Real.pi * w)) w =
      2 * Real.pi * Complex.exp (2 * Real.pi * w) * (![1, Complex.I] : Fin 2 → ℂ) i := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.exp (2 * Real.pi * w))
      (Complex.exp (2 * Real.pi * w) * (2 * Real.pi * 1)) w :=
    ((hasDerivAt_id w).const_mul (2 * Real.pi : ℂ)).cexp
  refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L ((![1, Complex.I] : Fin 2 → ℂ) i))
    (h1.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.mfderiv).trans ?_
  simp
  ring

variable {G : Type*} [Group G] [MulAction G M]
  [MulAction G R] {a : G} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {P : ℂ × R → M}
  (h : IsStripCover a (stableFrame planeFrame n u) e τ P)

include h

/-- **The motions**, with the projection to the line and the circle, and the complex structure. -/
theorem IsStripCover.exists_isPlaneMotion [IsManifold I ∞ M] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
    [CompactSpace R] (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (ha : a * a = 1) :
    ∃ (v : Fin 4 → M → ℂ) (ρ : M → ℂ) (μ : ℂ → M → M), IsPlaneMotion G e v ρ μ ∧
      (∀ c z, μ c (P z) = P (z.1 + c, z.2)) ∧ (∀ z, ρ (P z) = Complex.exp (2 * Real.pi * z.1)) ∧
      ∀ s : M → ℍ[ℝ], (∀ z, s (P z) = normalField n z.2) →
        ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x := by
  set μ : ℂ → M → M := fun c => h.descend fun z => P (z.1 + c, z.2)
  set ρ : M → ℂ := h.descend fun z => Complex.exp (2 * Real.pi * z.1)
  have hμ : ∀ c z, μ c (P z) = P (z.1 + c, z.2) := fun c =>
    h.descend_apply_of_forall fun w p => by
      rw [add_right_comm]
      exact h.add_I _ p
  have hρ0 : ∀ (w : ℂ) (p : R), Complex.exp (2 * Real.pi * (w + Complex.I)) =
      Complex.exp (2 * Real.pi * w) := fun w p => by
    rw [mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hρ : ∀ z, ρ (P z) = Complex.exp (2 * Real.pi * z.1) := h.descend_apply_of_forall hρ0
  have hPs : ∀ x, ∃ z, P z = x := fun x => (h.exists_eq x).imp fun z hz => hz.2
  have hexp : ContDiff ℝ ∞ fun w : ℂ => Complex.exp (2 * Real.pi * w) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hρs : ContMDiff I 𝓘(ℝ, ℂ) ∞ ρ := h.contMDiff_descend
    (hexp.comp_contMDiff contMDiff_fst) fun w p _ _ => hρ0 w p
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hμs : ContMDiff (𝓘(ℝ, ℂ).prod I) I ∞ fun p : ℂ × M => μ p.1 p.2 := by
    rintro ⟨c, x⟩
    obtain ⟨z, rfl⟩ := hPs x
    have h1 := h.isLocalDiffeomorph z
    have h2 : ContMDiffAt (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : ℂ × M => h1.localInverse p.2) (c, P z) :=
      h1.localInverse_contMDiffAt.comp (c, P z) contMDiffAt_snd
    have h3 : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ) ∞
        (fun p : ℂ × M => (h1.localInverse p.2).1 + p.1) (c, P z) :=
      (contMDiffAt_fst.comp _ h2).add contMDiffAt_fst
    refine ((h.isLocalDiffeomorph.contMDiff _).comp (c, P z) (h3.prodMk
      (contMDiffAt_snd.comp _ h2))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (c, P z)).eventually
      h1.localInverse_eventuallyEq_right] with p hp
    exact (congrArg (μ p.1) hp.symm).trans (hμ _ _)
  have hμd : ∀ c, MDifferentiable I I (μ c) := fun c =>
    (hμs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hP := h.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
  have hv : ∀ i z, placeRate e ρ i (P z) =
      (Fin.cons 1 fun k => n k z.2 * Complex.I : Fin 4 → ℂ) i := fun i z => by
    have h2 := frameDeriv_eq_of_mfderiv (hP z) (h.mfderiv_eq z i)
      (hρs.mdifferentiable (by simp) _)
    simp only [hρ] at h2
    have h3 : (2 * Real.pi * Complex.exp (2 * Real.pi * z.1) : ℂ) ≠ 0 :=
      mul_ne_zero hπ (Complex.exp_ne_zero _)
    rw [placeRate, ← h2, frameDeriv_stableFrame_comp_fst (hexp.contMDiff.mdifferentiable
      (by simp) _), hρ, frameDeriv_planeFrame_exp, frameDeriv_planeFrame_exp, div_eq_iff h3]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · simp
      ring
  have hv0 : ∀ c z, inner ℝ c (placeRate e ρ 0 (P z)) = c.re := fun c z => by
    rw [hv, Fin.cons_zero, Complex.inner]
    simp
  have hvs : ∀ c z (k : Fin 3), inner ℝ c (placeRate e ρ k.succ (P z)) = c.im * n k z.2 :=
    fun c z k => by
      rw [hv, Fin.cons_succ, Complex.inner]
      simp
      ring
  refine ⟨placeRate e ρ, ρ, μ, ⟨hμs, ?_, ?_, ?_, ?_, ?_, ?_, fun i x => ?_, hρs, ?_, ?_, ?_⟩, hμ,
    hρ, fun s hs x => ?_⟩
  · intro x
    obtain ⟨z, rfl⟩ := hPs x
    rw [hμ, add_zero]
  · intro c d x
    obtain ⟨z, rfl⟩ := hPs x
    rw [hμ, hμ, hμ, add_assoc, add_comm c]
  · intro x
    obtain ⟨z, rfl⟩ := hPs x
    rw [hμ, two_mul, ← add_assoc, ← h.add_I z.1 z.2, ← h.add_I (z.1 + Complex.I), smul_smul, ha,
      one_smul]
  · intro g c x
    obtain ⟨z, rfl⟩ := hPs x
    rw [← h.smul g z.1 z.2, hμ, hμ, ← h.smul]
  · intro c x i
    obtain ⟨z, rfl⟩ := hPs x
    have h1 := (hP _).hasMFDerivAt.comp z (hasMFDerivAt_add_left c z)
    have h2 := (hμd c (P z)).hasMFDerivAt.comp z (hP z).hasMFDerivAt
    have h3 := hasMFDerivAt_unique h2 (h1.congr_of_eventuallyEq (.of_forall (hμ c)))
    have h4 := congrArg (fun L : ℂ × ℂ →L[ℝ] E => L (stableFrame planeFrame n u i z)) h3
    have h5 : stableFrame planeFrame n u i z =
      (stableFrame planeFrame n u i (z.1 + c, z.2) : ℂ × ℂ) := Fin.cases rfl (fun k => rfl) i
    rw [hμ, ← h.mfderiv_eq z i, ← h.mfderiv_eq (z.1 + c, z.2)]
    exact h4.trans (congrArg (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I P (z.1 + c, z.2)) h5)
  · intro c x
    obtain ⟨z, rfl⟩ := hPs x
    have h2 : ∑ i, inner ℝ c (placeRate e ρ i (P z)) • stableFrame planeFrame n u i z =
        ((c, 0) : ℂ × ℂ) := by
      have h5 : ∑ k, c.im * n k z.2 * n k z.2 = c.im := by
        simp only [mul_assoc, ← Finset.mul_sum, hn.sum_mul_self, mul_one]
      have h6 : ∑ k, (c.im * n k z.2) • u k z.2 = 0 := by
        simp only [mul_smul, ← Finset.smul_sum, hn.sum_smul, smul_zero]
      rw [sum_smul_stableFrame]
      simp only [hvs, hv0, h5]
      refine Prod.ext ?_ h6
      refine Eq.trans ?_ (Complex.re_add_im c)
      exact congrArg₂ (· + ·) ((Complex.real_smul).trans (mul_one _)) Complex.real_smul
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (fun r : ℝ => (z.1 + r * c, z.2)) 0
        (ContinuousLinearMap.toSpanSingleton ℝ ((c, 0) : ℂ × ℂ)) := by
      have h4 : HasDerivAt (fun r : ℝ => z.1 + r * c) c 0 := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_add z.1
      have h5 : ∀ L : ℝ →L[ℝ] ℂ × ℂ, L 1 = (c, 0) → L = .toSpanSingleton ℝ (c, 0) := fun L hL => by
        ext <;> simp [hL]
      exact (h4.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const z.2 0)).congr_mfderiv
        (h5 _ (Prod.ext (one_smul ℝ c) rfl))
    have h4 := (hP _).hasMFDerivAt.comp 0 h3
    have h5 : ∀ (D : ℂ × ℂ →L[ℝ] E) (v : ℂ × ℂ) (w : E), D v = w →
        D.comp (.toSpanSingleton ℝ v) = .toSpanSingleton ℝ w := by
      rintro D v _ rfl
      ext
      simp
    have h6 : ((z.1 + ((0 : ℝ) : ℂ) * c, z.2) : ℂ × R) = z := by simp
    have h7 : ∀ z', z' = z → (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I P z' ((c, 0) : ℂ × ℂ) : E) =
        ∑ i, inner ℝ c (placeRate e ρ i (P z)) • e i (P z') := by
      rintro _ rfl
      rw [← h2]
      refine (map_sum (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) I P _) _ _).trans ?_
      exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (h.mfderiv_eq _ i))
    rw [show (fun r : ℝ => μ (r * c) (P z)) = fun r : ℝ => P (z.1 + r * c, z.2) from
      funext fun r => hμ _ _]
    exact h4.congr_mfderiv (h5 _ _ _ (h7 _ h6))
  · obtain ⟨z, rfl⟩ := hPs x
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph z) ?_
    simp only [hv]
    refine Fin.cases ?_ (fun k => ?_) i
    · exact contMDiffAt_const
    · exact ((Complex.ofRealCLM.contDiff.mul contDiff_const).comp_contMDiff
        ((hn.contMDiff_normal k).comp contMDiff_snd)).contMDiffAt
  · intro x
    obtain ⟨z, rfl⟩ := hPs x
    rw [hρ]
    exact Complex.exp_ne_zero _
  · intro c x
    obtain ⟨z, rfl⟩ := hPs x
    rw [hμ, hρ, hρ, mul_add, Complex.exp_add, mul_comm]
  · have h1 : {x | ρ x = 1} = P '' ({0} ×ˢ univ) := by
      ext x
      obtain ⟨z, hz, rfl⟩ := h.exists_eq x
      rw [mem_ofPred_eq, hρ]
      constructor
      · intro h1
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
        have h2 : z.1 = k * Complex.I := mul_left_cancel₀ hπ (hk.trans (by ring))
        have h3 : k = 0 := by
          rw [h2, Complex.mul_I_im, Complex.intCast_re] at hz
          have h4 : |k| < 1 := by exact_mod_cast hz.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
          exact Int.abs_lt_one_iff.1 h4
        exact ⟨z, ⟨by simp [h2, h3], mem_univ _⟩, rfl⟩
      · rintro ⟨z', ⟨hz', -⟩, h1⟩
        rw [← hρ, ← h1, hρ, show z'.1 = 0 from hz']
        simp
    rw [h1]
    exact (isCompact_singleton.prod isCompact_univ).image h.isLocalDiffeomorph.contMDiff.continuous
  · obtain ⟨z, rfl⟩ := hPs x
    have h1 : ∀ c, moveVector (placeRate e ρ) c (P z) =
        ⟨c.re, c.im * n 0 z.2, c.im * n 1 z.2, c.im * n 2 z.2⟩ := fun c =>
      QuaternionAlgebra.ext (hv0 c z) (hvs c z 0) (hvs c z 1) (hvs c z 2)
    have h2 : moveVector (placeRate e ρ) 1 (P z) = 1 := by
      rw [h1]
      ext <;> simp
    rw [h2, mul_one, hs, h1]
    ext <;> simp [normalField]

end FurtherProofs.PropertyP
