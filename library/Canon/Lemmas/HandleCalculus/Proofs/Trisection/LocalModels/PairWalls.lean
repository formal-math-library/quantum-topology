/-
Walls built symmetrically from two functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Builder
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Straight

/-!
# Pair walls

Two functions `F`, `H` and a slope `b` give the straight walls `F + b H`, `F - b H`, `2 b H`.  They
are regular as soon as their levels are regular on the faces and `F`, `H` are independent on their
common zeros.  Regularity of a wall triple may be checked in charts in which it is a positive
multiple of a regular triple.

## Main definitions and results

* `HandleCalculus.Trisect.pairWalls b F H`: the walls.
* `HandleCalculus.Trisect.isRegular_pairWalls`: their regularity.
* `HandleCalculus.Trisect.WallTriple.isRegular_of_forall_exists_chart`: regularity from charts.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} {b : ℝ} {F H : M → ℝ}

/-- The walls `F + b H`, `F - b H`, `2 b H`. -/
def pairWalls (b : ℝ) (F H : M → ℝ) : WallTriple M where
  left x := F x + b * H x
  right x := F x - b * H x
  top x := 2 * b * H x

theorem pairWalls_top_eq (x : M) :
    (pairWalls b F H).top x = (pairWalls b F H).left x - (pairWalls b F H).right x := by
  simp only [pairWalls]; ring

theorem surface_pairWalls (hb : b ≠ 0) : (pairWalls b F H).surface = {x | F x = 0 ∧ H x = 0} := by
  ext x
  simp only [WallTriple.surface, pairWalls, mem_ofPred_eq]
  refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => by simp [h₁, h₂]⟩
  have hH : H x = 0 := (mul_eq_zero.1 (by linarith : 2 * b * H x = 0)).resolve_left (by simpa)
  exact ⟨by rw [hH] at h₁; simpa using h₁, hH⟩

variable [TopologicalSpace M]

theorem isStraight_pairWalls : (pairWalls b F H).IsStraight :=
  Eventually.of_forall fun x => by simp only [pairWalls]; ring

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
theorem contMDiff_pairWalls (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F) (hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pairWalls b F H).left ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pairWalls b F H).right ∧
      ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (pairWalls b F H).top :=
  ⟨hF.add (contMDiff_const.mul hH), hF.sub (contMDiff_const.mul hH),
    contMDiff_const.mul hH⟩

omit [IsManifold (𝓡 4) ∞ M] in
theorem differential_pairWalls (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    (hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H) (x : M) :
    let A := differential (𝓡 4) 𝓘(ℝ, ℝ) F x
    let B := differential (𝓡 4) 𝓘(ℝ, ℝ) H x
    differential (𝓡 4) 𝓘(ℝ, ℝ) (pairWalls b F H).left x = A + b • B ∧
      differential (𝓡 4) 𝓘(ℝ, ℝ) (pairWalls b F H).right x = A - b • B ∧
      differential (𝓡 4) 𝓘(ℝ, ℝ) (pairWalls b F H).top x = (2 * b) • B := by
  have h0 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun _ : M => (0 : ℝ) := contMDiff_const
  refine ⟨?_, ?_, ?_⟩
  · exact differential_add_const_mul hF hH b x
  · refine Eq.trans ?_ ((differential_add_const_mul hF hH (-b) x).trans (by module))
    congr 1
    funext y
    simp only [pairWalls]
    ring
  · refine Eq.trans ?_ ((differential_add_const_mul h0 hH (2 * b) x).trans ?_)
    · congr 1
      funext y
      simp [pairWalls]
    · rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun _ : M => (0 : ℝ)) x = 0 from mfderiv_const,
        zero_add]

/-- Pair walls are regular if their levels are regular on the faces and the two functions are
independent on their common zeros. -/
theorem isRegular_pairWalls (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    (hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H) (hb : 0 < b)
    (hleft : ∀ x, F x + b * H x = 0 → 0 ≤ H x →
      differential (𝓡 4) 𝓘(ℝ, ℝ) F x + b • differential (𝓡 4) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hright : ∀ x, F x - b * H x = 0 → H x ≤ 0 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) F x - b • differential (𝓡 4) 𝓘(ℝ, ℝ) H x ≠ 0)
    (htop : ∀ x, H x = 0 → 0 ≤ F x → differential (𝓡 4) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hsurface : ∀ x, F x = 0 → H x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) F x, differential (𝓡 4) 𝓘(ℝ, ℝ) H x]) :
    (pairWalls b F H).IsRegular := by
  obtain ⟨h₁, h₂, h₃⟩ := contMDiff_pairWalls (b := b) hF hH
  have hd := differential_pairWalls (b := b) hF hH
  have e := pairWalls_top_eq (b := b) (F := F) (H := H)
  have hsurf : ∀ x, (pairWalls b F H).left x = 0 → (pairWalls b F H).right x = 0 →
      F x = 0 ∧ H x = 0 := fun x h h' => (surface_pairWalls hb.ne').le ⟨h, h'⟩
  refine ⟨h₁, h₂, h₃, fun x hx hx' => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_,
    fun x hx hx' => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_,
    fun x hx hx' => ?_, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · simp only [pairWalls] at hx hx'
    exact (hd x).1.trans_ne (hleft x hx (by nlinarith))
  · simp only [pairWalls] at hx hx'
    exact (hd x).2.1.trans_ne (hright x hx (by nlinarith))
  · simp only [pairWalls] at hx hx'
    have hH0 : H x = 0 := (mul_eq_zero.1 hx).resolve_left (by positivity)
    refine (hd x).2.2.trans_ne (smul_ne_zero (by positivity) (htop x hH0 ?_))
    simpa [hH0] using hx'
  · rw [e, hx]; linarith
  · rw [e, hx]; linarith
  · exact Eventually.of_forall fun y hy => by rw [e, hy, zero_sub]
  · rw [e]; linarith
  · rw [e]; linarith
  · obtain ⟨hF0, hH0⟩ := hsurf x hx hx'
    rw [(hd x).1, (hd x).2.1, LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 (hsurface x hF0 hH0) (s + t) (b * (s - t))
      (by rw [← hst]; module)
    have := (mul_eq_zero.1 e₂).resolve_left hb.ne'
    constructor <;> linarith
  · obtain ⟨hF0, hH0⟩ := hsurf x hx hx'
    rw [(hd x).2.1, (hd x).2.2, LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 (hsurface x hF0 hH0) s (b * (2 * t - s))
      (by rw [← hst]; module)
    have := (mul_eq_zero.1 e₂).resolve_left hb.ne'
    constructor <;> linarith

/-- Walls which near each point are, in a chart, positive multiples of regular walls are
regular. -/
theorem WallTriple.isRegular_of_forall_exists_chart {W : WallTriple M}
    (hl : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.left) (hr : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.right)
    (ht : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ W.top)
    (h : ∀ p, ∃ (σ : EuclideanSpace ℝ (Fin 4) → M) (x : EuclideanSpace ℝ (Fin 4))
      (W₀ : WallTriple (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4) → ℝ),
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ σ x ∧ σ x = p ∧ W₀.IsRegular ∧ 0 < c x ∧
      ContDiffAt ℝ ∞ c x ∧ ∀ᶠ z in 𝓝 x, W.left (σ z) = c z * W₀.left z ∧
        W.right (σ z) = c z * W₀.right z ∧ W.top (σ z) = c z * W₀.top z) :
    W.IsRegular := by
  have key : ∀ p, ∃ (σ : EuclideanSpace ℝ (Fin 4) → M) (x : EuclideanSpace ℝ (Fin 4))
      (W₀ : WallTriple (EuclideanSpace ℝ (Fin 4))) (k : ℝ)
      (A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)), σ x = p ∧ W₀.IsRegular ∧
        0 < k ∧ Filter.map σ (𝓝 x) = 𝓝 p ∧
        (∀ᶠ z in 𝓝 x, ∃ r > 0, W.left (σ z) = r * W₀.left z ∧ W.right (σ z) = r * W₀.right z ∧
          W.top (σ z) = r * W₀.top z) ∧
        ∀ (f : M → ℝ) (f₀ : EuclideanSpace ℝ (Fin 4) → ℝ), f₀ x = 0 →
          (f = W.left ∧ f₀ = W₀.left ∨ f = W.right ∧ f₀ = W₀.right ∨
            f = W.top ∧ f₀ = W₀.top) →
          (differential (𝓡 4) 𝓘(ℝ, ℝ) f p).comp (A : _ →L[ℝ] _) =
            k • differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ x := fun p => by
    obtain ⟨σ, x, W₀, c, hσ, rfl, hW₀, hc, hcd, he⟩ := h p
    refine ⟨σ, x, W₀, c x, hσ.mfderivToContinuousLinearEquiv (by simp), rfl, hW₀, hc, ?_, ?_,
      fun f f₀ hf₀ hff => ?_⟩
    · obtain ⟨Φ, hx, hΦ⟩ := hσ
      rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)), hΦ hx]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx
    · filter_upwards [he, hcd.continuousAt.eventually (eventually_gt_nhds hc)] with z hz hz'
      exact ⟨c z, hz', hz⟩
    have hev : f ∘ σ =ᶠ[𝓝 x] fun z => c z * f₀ z := by
      rcases hff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [he.mono fun z hz => hz.1, he.mono fun z hz => hz.2.1, he.mono fun z hz => hz.2.2]
    have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f₀ := by
      rcases hff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hl, hW₀.contMDiff_left⟩, ⟨hr, hW₀.contMDiff_right⟩, ⟨ht, hW₀.contMDiff_top⟩]
    have h₁ : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ σ) x =
        (differential (𝓡 4) 𝓘(ℝ, ℝ) f (σ x)).comp (mfderiv (𝓡 4) (𝓡 4) σ x) :=
      mfderiv_comp x ((hsm.1 _).mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp))
    have h₂ : HasFDerivAt (fun z => c z * f₀ z) (c x • fderiv ℝ f₀ x) x :=
      ((hcd.differentiableAt (by simp)).hasFDerivAt.mul
        (hsm.2.contDiff.differentiable (by simp) x).hasFDerivAt).congr_fderiv (by simp [hf₀])
    rw [hev.mfderiv_eq, h₂.hasMFDerivAt.mfderiv] at h₁
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) f₀ x = fderiv ℝ f₀ x from mfderiv_eq_fderiv]
    exact h₁.symm
  refine ⟨hl, hr, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro p hp hp'
  all_goals obtain ⟨σ, x, W₀, k, A, rfl, hW₀, hk, hmap, he, hd⟩ := key p
  all_goals obtain ⟨r, hr', e₁, e₂, e₃⟩ := he.self_of_nhds
  all_goals simp only [e₁, e₂, e₃, mul_eq_zero, hr'.ne', false_or] at hp hp'
  · intro hne
    refine hW₀.left_ne_zero x hp (nonpos_of_mul_nonpos_right hp' hr') ?_
    have := hd _ _ hp (.inl ⟨rfl, rfl⟩)
    rw [hne, ContinuousLinearMap.zero_comp] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hk.ne'
  · intro hne
    refine hW₀.right_ne_zero x hp (nonpos_of_mul_nonpos_right hp' hr') ?_
    have := hd _ _ hp (.inr (.inl ⟨rfl, rfl⟩))
    rw [hne, ContinuousLinearMap.zero_comp] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hk.ne'
  · intro hne
    refine hW₀.top_ne_zero x hp (nonneg_of_mul_nonneg_right hp' hr') ?_
    have := hd _ _ hp (.inr (.inr ⟨rfl, rfl⟩))
    rw [hne, ContinuousLinearMap.zero_comp] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hk.ne'
  · rw [e₃]
    exact mul_pos hr' (hW₀.top_pos_of_neg x hp ((pos_iff_neg_of_mul_neg hp').1 hr'))
  · rw [e₃]
    exact mul_neg_of_pos_of_neg hr'
      (hW₀.top_neg_of_pos x hp (pos_of_mul_pos_right hp' hr'.le))
  · rw [← hmap, eventually_map]
    filter_upwards [he, hW₀.top_eq_near x hp hp'] with z ⟨s, hs, f₁, f₂, f₃⟩ hz h0
    rw [f₁, mul_eq_zero] at h0
    rw [f₃, f₂, hz (h0.resolve_left hs.ne'), mul_neg]
  · rw [e₃]
    exact mul_nonpos_of_nonneg_of_nonpos hr'.le
      (hW₀.top_nonpos x (nonpos_of_mul_nonpos_right hp hr') (nonneg_of_mul_nonneg_right hp' hr'))
  · rw [e₃]
    exact mul_pos hr'
      (hW₀.top_pos x (pos_of_mul_pos_right hp hr'.le) (nonpos_of_mul_nonpos_right hp' hr'))
  all_goals rw [LinearIndependent.pair_iff]; intro s t hst
  all_goals have hst' := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ =>
    L.comp (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] _)) hst
  all_goals simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.zero_comp] at hst'
  · rw [hd _ _ hp (.inl ⟨rfl, rfl⟩), hd _ _ hp' (.inr (.inl ⟨rfl, rfl⟩)), smul_smul, smul_smul]
      at hst'
    obtain ⟨a₁, a₂⟩ := LinearIndependent.pair_iff.1 (hW₀.indep_left_right x hp hp') _ _ hst'
    exact ⟨(mul_eq_zero.1 a₁).resolve_right hk.ne', (mul_eq_zero.1 a₂).resolve_right hk.ne'⟩
  · have ht0 : W₀.top x = 0 := (hW₀.top_eq_zero_iff hp).2 hp'
    rw [hd _ _ hp' (.inr (.inl ⟨rfl, rfl⟩)), hd _ _ ht0 (.inr (.inr ⟨rfl, rfl⟩)), smul_smul,
      smul_smul] at hst'
    obtain ⟨a₁, a₂⟩ := LinearIndependent.pair_iff.1 (hW₀.indep_right_top x hp hp') _ _ hst'
    exact ⟨(mul_eq_zero.1 a₁).resolve_right hk.ne', (mul_eq_zero.1 a₂).resolve_right hk.ne'⟩

end HandleCalculus.Trisect

end
