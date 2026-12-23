/-
Thin solid tori near closed curves on manifolds which need not be compact.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.FrameShift

/-!
# Thin tori

Finitely many closed curves in a 3-manifold with a frame are shifted along the frame by one small
periodic vector so that no velocity vanishes, as the shifts which fail are images of four parameters
in a space of dimension six.  A vector which is nowhere parallel to the velocities gives normal
fields and thus thin immersed solid tori, which coincide where the curves do.  Their loops tend to
the curves with their velocities.  The manifold need not be compact.

## Main results

* `FurtherProofs.InstantonKnot.exists_thin_tori`: immersed solid tori as small shifts.
* `FurtherProofs.InstantonKnot.IsTorusSequence`, `exists_isTorusSequence`: tori which tend to
  closed curves.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Some small combination of the sine and the cosine has at no time the derivative which one of
finitely many functions of time and place prescribes. -/
theorem exists_shift_deriv_ne {l : ℕ} {W : Fin l → ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hW : ∀ j, ContDiffOn ℝ 1 (W j) (univ ×ˢ ball 0 ρ)) :
    ∃ w : ℝ → Fin 3 → ℝ, ContDiff ℝ ∞ w ∧ Function.Periodic w (2 * Real.pi) ∧
      (∀ τ, ‖w τ‖ < ρ ∧ ‖deriv w τ‖ < ρ) ∧ ∀ j τ, deriv w τ ≠ W j (τ, w τ) := by
  set Ψ : Fin l → ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun j p =>
    (Real.sin p.1 • p.2 + Real.cos p.1 • W j p, Real.cos p.1 • p.2 - Real.sin p.1 • W j p)
  have hΨ : ∀ j, ContDiffOn ℝ 1 (Ψ j) (univ ×ˢ ball 0 ρ) := fun j => by
    have := hW j
    fun_prop
  have hdense : Dense (⋃ j, Ψ j '' (univ ×ˢ ball 0 ρ))ᶜ := dense_compl_of_dimH_lt_finrank <| by
    rw [dimH_iUnion]
    refine (iSup_le fun j => ((hΨ j).dimH_image_le (convex_univ.prod (convex_ball _ _))
      subset_rfl).trans ((dimH_mono (subset_univ _)).trans_eq
        (Real.dimH_univ_eq_finrank (ℝ × (Fin 3 → ℝ))))).trans_lt (Nat.cast_lt.2 ?_)
    simp [Module.finrank_prod]
  obtain ⟨⟨a, b⟩, hab, habd⟩ := hdense.exists_dist_lt 0 (half_pos hρ)
  rw [dist_zero_left, Prod.norm_def, max_lt_iff] at habd
  dsimp only at habd
  have hw : ∀ s c : ℝ, |s| ≤ 1 → |c| ≤ 1 → ‖s • a + c • b‖ < ρ := fun s c hs hc => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_of_le_one_left (norm_nonneg a) hs, mul_le_of_le_one_left (norm_nonneg b) hc]
  have hd : ∀ τ, deriv (fun r => Real.sin r • a + Real.cos r • b) τ =
      Real.cos τ • a + -Real.sin τ • b := fun τ =>
    (((Real.hasDerivAt_sin τ).smul_const a).add ((Real.hasDerivAt_cos τ).smul_const b)).deriv
  have hwρ := fun τ => hw _ _ (Real.abs_sin_le_one τ) (Real.abs_cos_le_one τ)
  refine ⟨fun τ => Real.sin τ • a + Real.cos τ • b, by fun_prop, fun τ => by simp,
    fun τ => ⟨hwρ τ, ?_⟩, fun j τ h => hab (mem_iUnion.2 ⟨j, (τ, _),
      ⟨mem_univ _, mem_ball_zero_iff.2 (hwρ τ)⟩, ?_⟩)⟩
  · rw [hd]
    exact hw _ _ (Real.abs_cos_le_one τ) (by simpa using Real.abs_sin_le_one τ)
  · have h1 := Real.sin_sq_add_cos_sq τ
    simp only [Ψ, ← h, hd]
    refine Prod.ext ?_ ?_ <;> funext i <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    · linear_combination a i * h1
    · linear_combination b i * h1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- **Thin immersed solid tori near closed curves**: the curves are shifted by vectors which are
small together with their derivatives in the time.  The tori coincide where the shifts do. -/
theorem exists_thin_tori {G : Fin l → ℝ × (Fin 3 → ℝ) → M}
    (hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 3) ∞ (G j))
    (hGp : ∀ j p, G j (p + (2 * Real.pi, 0)) = G j p)
    (hG1 : ∀ j τ v, frameSpeed e (G j) (τ, 0) (0, v) = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j) ∧ (∀ p, v j (p + (2 * Real.pi, 0)) = v j p) ∧
        ∀ τ y, ‖y‖ ≤ 1 → ‖v j (τ, y)‖ ≤ ε ∧ ‖deriv (fun r => v j (r, y)) τ‖ ≤ ε ∧
          Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
            (fun p => G j (p.1, v j p)) (τ, y))) ∧
      ∀ j j' τ y, (∀ᶠ r in 𝓝 τ, ∀ u, G j (r, u) = G j' (r, u)) → v j (τ, y) = v j' (τ, y) := by
  set L : Fin l → ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun j p =>
    (frameSpeedMap e (G j) p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))
  have hL : ∀ j, ContDiff ℝ ∞ (L j) := fun j =>
    (contDiff_frameSpeedMap e (hG j)).clm_comp contDiff_const
  have hFp : ∀ j p, frameSpeedMap e (G j) (p + (2 * Real.pi, 0)) = frameSpeedMap e (G j) p :=
    fun j p => ContinuousLinearMap.ext fun v => frameSpeed_add_period e (hG j) (hGp j) p v
  obtain ⟨ρ, hρ, hρL⟩ := exists_strip_subset (S := {p | ∀ j, IsUnit (L j p)})
    (by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun j => Units.isOpen.preimage (hL j).continuous)
    Real.two_pi_pos (fun τ x => by
      have h := fun j => hFp j (τ, x)
      simp only [Prod.mk_add_mk, add_zero] at h
      simp only [L, mem_ofPred_eq, h]) (fun τ j => by
      have h : L j (τ, 0) = 1 := ContinuousLinearMap.ext fun v => hG1 j τ v
      rw [h]
      exact isUnit_one)
  -- the derivative of the shift which would annul the speed
  set W : Fin l → ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ := fun j p =>
    -(Ring.inverse (L j p) (frameSpeed e (G j) p (1, 0)))
  have hW : ∀ j (p : ℝ × (Fin 3 → ℝ)), ‖p.2‖ ≤ ρ → ContDiffAt ℝ ∞ (W j) p := fun j p hp => by
    obtain ⟨U, hU⟩ := hρL p.1 p.2 hp j
    have h1 : ContDiffAt ℝ ∞ Ring.inverse (L j p) := hU ▸ contDiffAt_ringInverse ℝ U
    exact ((h1.comp p (hL j).contDiffAt).clm_apply
      (contDiff_frameSpeed e (hG j) (1, 0)).contDiffAt).neg
  obtain ⟨w, hw, hwp, hwb, hne⟩ := exists_shift_deriv_ne (W := W) (lt_min hρ (half_pos hε))
    fun j p hp => ((hW j p ((mem_ball_zero_iff.1 hp.2).le.trans (min_le_left _ _))).of_le
      (by simp)).contDiffWithinAt
  have hwρ : ∀ τ, ‖w τ‖ ≤ ρ := fun τ => (hwb τ).1.le.trans (min_le_left _ _)
  set g : Fin l → ℝ → Fin 3 → ℝ := fun j τ => deriv w τ - W j (τ, w τ)
  have hg : ∀ j, ContDiff ℝ ∞ (g j) := fun j => (hw.iterate_deriv 1).sub
    (contDiff_iff_contDiffAt.2 fun τ => ContDiffAt.comp (g := W j) (f := fun r => (r, w r)) τ
      (hW j (τ, w τ) (hwρ τ)) (contDiff_id.prodMk hw).contDiffAt)
  have hgp : ∀ j, Function.Periodic (g j) (2 * Real.pi) := fun j τ => by
    have h1 : deriv w (τ + 2 * Real.pi) = deriv w τ := by
      rw [← deriv_comp_add_const, show (fun r => w (r + 2 * Real.pi)) = w from funext hwp]
    have h2 := hFp j (τ, w τ)
    simp only [Prod.mk_add_mk, add_zero] at h2
    simp only [g, W, L, h1, hwp τ, ← frameSpeedMap_apply, h2]
  obtain ⟨c, hc⟩ : ∃ c, ∀ j, c ∉ range fun p : ℝ × ℝ => p.2 • g j p.1 := by
    have hdense : Dense (⋃ j, range fun p : ℝ × ℝ => p.2 • g j p.1)ᶜ :=
      dense_compl_of_dimH_lt_finrank <| by
        rw [dimH_iUnion]
        refine (iSup_le fun j => (contDiff_snd.smul (((hg j).of_le
          (by simp)).comp contDiff_fst)).dimH_range_le).trans_lt (Nat.cast_lt.2 ?_)
        simp [Module.finrank_prod]
    obtain ⟨c, hc⟩ := hdense.nonempty
    exact ⟨c, fun j h => hc (mem_iUnion.2 ⟨j, h⟩)⟩
  choose N₁ N₂ hν hN₁ hN₂ hp₁ hp₂ hN using fun j =>
    exists_normal_fields (hg j) (hgp j) (fun τ => sub_ne_zero.2 (hne j τ)) (hc j)
  set ν : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ := fun j => normalField (g j) c
  have hνs : ∀ j, ContDiff ℝ ∞ (ν j) := fun j => by
    rw [show ν j = fun p => p.2 0 • N₁ j p.1 + p.2 1 • N₂ j p.1 from funext (hν j)]
    have := hN₁ j
    have := hN₂ j
    fun_prop
  have hνp : ∀ j p, ν j (p + (2 * Real.pi, 0)) = ν j p := fun j p => by
    simp [ν, normalField, hgp j p.1]
  -- the tori of radius one
  set f : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × (Fin 3 → ℝ) := fun j p => (p.1, w p.1 + ν j p)
  have hf : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    contDiff_fst.prodMk ((hw.comp contDiff_fst).add (hνs j))
  have hf0 : ∀ j τ (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)), fderiv ℝ (f j) (τ, 0) (s, z) =
      (s, s • deriv w τ + ν j (τ, z)) := fun j τ s z => by
    have h1 : HasDerivAt (fun r : ℝ => τ + r * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add τ
    have h2 : HasDerivAt (fun r : ℝ => r • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have h3 : HasDerivAt (fun r : ℝ => w (τ + r * s)) (s • deriv w τ) 0 :=
      HasDerivAt.scomp_of_eq 0 (hw.differentiable (by simp) τ).hasDerivAt h1 (by simp)
    have h4 : HasDerivAt (fun r : ℝ => ν j (τ + r * s, z))
        (fderiv ℝ (ν j) (τ, z) (s, 0)) 0 :=
      ((hνs j).differentiable (by simp) (τ, z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (h1.prodMk (hasDerivAt_const _ z)) (by simp)
    have h5 := h1.prodMk (h3.add ((hasDerivAt_id (0 : ℝ)).smul h4))
    have h6 : (fun r : ℝ => f j (τ + r * s, r • z)) = fun r : ℝ =>
        (τ + r * s, w (τ + r * s) + r • ν j (τ + r * s, z)) :=
      funext fun r => by simp [f, ν, normalField, smul_smul]
    refine (((hf j).differentiable (by simp) (τ, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (h1.prodMk h2) (by simp)).unique (h6 ▸ h5) |>.trans ?_
    simp
  set Q : Fin l → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun j => G j ∘ f j
  have hQ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (Q j) := fun j =>
    (hG j).comp (hf j).contMDiff
  have hQp : ∀ j p, Q j (p + (2 * Real.pi, 0)) = Q j p := fun j p => by
    refine (congrArg (G j) ?_).trans (hGp j (f j p))
    simp only [f, hνp, Prod.fst_add, Prod.mk_add_mk, add_zero, hwp p.1]
  have hQ0 : ∀ j τ, Function.Injective (frameSpeedMap e (Q j) (τ, 0)) := fun j τ => by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨s, z⟩ := z
    have h1 := frameSpeed_comp e (Φ := G j) (f := f j) (t := (τ, 0))
      ((hG j _).mdifferentiableAt (by simp)) ((hf j).differentiable (by simp) _) (s, z)
    have hp : f j (τ, 0) = (τ, w τ) := by simp [f, ν, normalField]
    have hu := hρL τ (w τ) (hwρ τ) j
    have h2 : frameSpeed e (G j) (τ, w τ) (1, 0) = -(L j (τ, w τ) (W j (τ, w τ))) := by
      simp only [W, map_neg, neg_neg]
      rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ hu, one_apply_eq_self]
    have h3 : L j (τ, w τ) (s • g j τ + (z 0 • N₁ j τ + z 1 • N₂ j τ)) = 0 := by
      refine Eq.trans ?_ (h1.symm.trans hz)
      rw [hf0, hp, ← hν j (τ, z), show ((s, s • deriv w τ + ν j (τ, z)) : ℝ × (Fin 3 → ℝ)) =
        s • ((1 : ℝ), (0 : Fin 3 → ℝ)) + ((0 : ℝ), s • deriv w τ + ν j (τ, z)) by simp,
        frameSpeed_add, frameSpeed_smul, h2]
      have h4 : frameSpeed e (G j) (τ, w τ) (0, s • deriv w τ + ν j (τ, z)) =
        L j (τ, w τ) (s • deriv w τ + ν j (τ, z)) := rfl
      rw [h4]
      simp only [g, map_add, map_smul, map_sub, smul_sub]
      module
    obtain ⟨hs, hz0, hz1⟩ := hN j τ s (z 0) (z 1)
      ((injective_iff_map_eq_zero _).1 (ContinuousLinearMap.isUnit_iff_bijective.1 hu).1 _ h3)
    refine Prod.ext hs (PiLp.ext fun i => ?_)
    fin_cases i <;> simpa
  -- the tori are made thin
  have hνd : ∀ j τ y, HasDerivAt (fun r => ν j (r, y)) (fderiv ℝ (ν j) (τ, y) (1, 0)) τ :=
    fun j τ y => HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r => (r, y)) τ
      ((hνs j).differentiable (by simp) (τ, y)).hasFDerivAt
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ y)) rfl
  have hν0 : ∀ j τ, ν j (τ, 0) = 0 := fun j τ => by simp [ν, normalField]
  obtain ⟨δ, hδ, hδS⟩ := exists_strip_subset (S := {p | ∀ j, ‖ν j p‖ < ε / 2 ∧
      ‖fderiv ℝ (ν j) p (1, 0)‖ < ε / 2 ∧ Function.Injective (frameSpeedMap e (Q j) p)})
    (by
      simp only [ofPred_forall]
      refine isOpen_iInter_of_finite fun j => (isOpen_lt (hνs j).continuous.norm
        continuous_const).inter ((isOpen_lt (((hνs j).continuous_fderiv (by simp)).clm_apply
          continuous_const).norm continuous_const).inter
            (ContinuousLinearMap.isOpen_injective.preimage
              (contDiff_frameSpeedMap e (hQ j)).continuous)))
    Real.two_pi_pos (fun τ y => by
      have h1 := fun j => hνp j (τ, y)
      have h2 : ∀ j, fderiv ℝ (ν j) (τ + 2 * Real.pi, y) = fderiv ℝ (ν j) (τ, y) := fun j => by
        have h := fderiv_comp_add_right (𝕜 := ℝ) (f := ν j) (x := (τ, y)) (2 * Real.pi, 0)
        rw [show (fun p => ν j (p + (2 * Real.pi, 0))) = ν j from funext (hνp j)] at h
        simpa using h.symm
      have h3 : ∀ j, frameSpeedMap e (Q j) (τ + 2 * Real.pi, y) = frameSpeedMap e (Q j) (τ, y) :=
        fun j => ContinuousLinearMap.ext fun v => by
          simpa [frameSpeedMap_apply] using frameSpeed_add_period e (hQ j) (hQp j) (τ, y) v
      simp only [Prod.mk_add_mk, add_zero] at h1
      simp only [mem_ofPred_eq, h1, h2, h3]) (fun τ j => ⟨by simpa [hν0] using hε, by
        have h := (hνd j τ 0).deriv
        simp only [hν0, deriv_const] at h
        simpa [← h] using hε, hQ0 j τ⟩)
  have hball : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 → ‖δ • y‖ ≤ δ := fun y hy => by
    rw [norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_le_of_le_one_right hδ.le hy
  let S : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ ℝ _).prod (δ • ContinuousLinearMap.snd ℝ ℝ _)
  refine ⟨fun j p => w p.1 + ν j (S p), fun j => ⟨(hw.comp contDiff_fst).add ((hνs j).comp
    S.contDiff), fun p => ?_, fun τ y hy => ?_⟩, fun j j' τ y h => ?_⟩
  · have h := hνp j (S p)
    simp only [S, ContinuousLinearMap.prod_apply] at h ⊢
    simpa [hwp p.1] using h
  · obtain ⟨h1, h2, h3⟩ := hδS τ (δ • y) (hball y hy) j
    have hwε := fun τ => (hwb τ).imp (fun h => h.le.trans (min_le_right _ _))
      fun h => h.le.trans (min_le_right _ _)
    refine ⟨(norm_add_le _ _).trans ((add_le_add (hwε τ).1 h1.le).trans_eq (add_halves ε)), ?_, ?_⟩
    · have h4 := ((hw.differentiable (by simp) τ).hasDerivAt.add (hνd j τ (δ • y))).deriv
      exact (congrArg norm h4).trans_le ((norm_add_le _ _).trans
        ((add_le_add (hwε τ).2 h2.le).trans_eq (add_halves ε)))
    · refine injective_mfderiv_of_frameSpeed e fun z hz => ?_
      have h := frameSpeed_comp e (Φ := Q j) (f := S) (t := (τ, y))
        ((hQ j _).mdifferentiableAt (by simp)) S.differentiableAt z
      rw [S.fderiv] at h
      have hSz := (injective_iff_map_eq_zero _).1 h3 (S z) (h.symm.trans hz)
      simpa [S, Prod.ext_iff, hδ.ne'] using hSz
  · have h1 : ∀ p : ℝ × (Fin 3 → ℝ), p.1 = τ → frameSpeed e (G j) p = frameSpeed e (G j') p :=
      fun p hp => funext fun v => frameSpeed_congr e (by
        subst hp
        filter_upwards [(continuous_fst.tendsto p).eventually h] with q hq using hq q.2) v
    have h2 : frameSpeedMap e (G j) (τ, w τ) = frameSpeedMap e (G j') (τ, w τ) :=
      ContinuousLinearMap.ext fun v => congrFun (h1 _ rfl) v
    have h3 : g j τ = g j' τ := by simp only [g, W, L, h1 (τ, w τ) rfl, h2]
    simp only [ν, normalField, show (S (τ, y)).1 = τ from rfl, h3]

/-- Immersed solid tori `q n j`, with common base discs for each `n`, which tend to the curves `γ j`
with their velocities, uniformly in the point of the disc: the values of connections along the loops
tend to those along the curves and are bounded. -/
structure IsTorusSequence (γ : Fin l → ℝ → M)
    (q : ℕ → Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → M) : Prop where
  /-- The tori are smooth. -/
  contMDiff : ∀ n j, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q n j p.1 p.2
  /-- Their loops are closed. -/
  periodic : ∀ n j y, Function.Periodic (fun τ => q n j τ y) (2 * Real.pi)
  /-- They are immersed. -/
  immersion : ∀ n j τ y, ‖y‖ ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
    (𝓡 3) (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q n j p.1 p.2) (τ, y))
  /-- They coincide near the base disc. -/
  base : ∀ n, ∃ η > 0, ∀ j j' τ y, |τ| ≤ η → ‖y‖ ≤ 1 → q n j τ y = q n j' τ y
  /-- The velocities have one bound. -/
  speed : ∃ C, 0 ≤ C ∧ ∀ n j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
    ‖frameSpeed e (fun r => q n j r y) τ 1‖ ≤ C
  /-- The values of a connection on the velocities are bounded. -/
  bound : ∀ A : Form M, IsConnection A → ∃ B, ∀ n j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
    ‖alongCurve e A (fun r => q n j r y) τ‖ ≤ B
  /-- They tend to the values on the velocities of the curves. -/
  tendsto : ∀ A : Form M, IsConnection A → ∀ j τ (y : ℕ → EuclideanSpace ℝ (Fin 2)),
    (∀ n, ‖y n‖ ≤ 1) → Tendsto (fun n => alongCurve e A (fun r => q n j r (y n)) τ) atTop
      (𝓝 (alongCurve e A (γ j) τ))
  /-- The loops tend to the curves. -/
  mapsTo : ∀ j {K : Set ℝ} {O : Set M}, IsCompact K → IsOpen O → MapsTo (γ j) K O →
    ∀ᶠ n in atTop, ∀ y, ‖y‖ ≤ 1 → MapsTo (fun τ => q n j τ y) K O

/-- **Thin tori exist** round every finite family of closed curves which coincide near the time
zero. -/
theorem exists_isTorusSequence [T2Space M] [SigmaCompactSpace M] {γ : Fin l → ℝ → M}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ j))
    (hper : ∀ j, Function.Periodic (γ j) (2 * Real.pi))
    (hbase : ∃ η > 0, ∀ j j' τ, |τ| ≤ η → γ j τ = γ j' τ) : ∃ q, IsTorusSequence e γ q := by
  obtain ⟨E, hE, hE0, hE1⟩ := exists_frameShift_of_isCompact e
    (isCompact_iUnion fun j => isCompact_Icc.image (s := Icc 0 (2 * Real.pi)) (hγ j).continuous)
  set G : Fin l → ℝ × (Fin 3 → ℝ) → M := fun j p => E (γ j p.1, p.2)
  have hG : ∀ j, ContMDiff 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) (𝓡 3) ∞ (G j) := fun j =>
    hE.comp (((hγ j).comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff)
  have hGp : ∀ j p, G j (p + (2 * Real.pi, 0)) = G j p := fun j p => by simp [G, hper j p.1]
  have hG1 : ∀ j τ v, frameSpeed e (G j) (τ, 0) (0, v) = v := fun j τ v => by
    have h := frameSpeed_comp e (Φ := G j) (f := fun u => (τ, u)) (t := 0)
      ((hG j _).mdifferentiableAt (by simp)) (by fun_prop) v
    rw [(hasFDerivAt_prodMk_right τ (0 : Fin 3 → ℝ)).fderiv] at h
    refine h.symm.trans (hE1 (γ j τ) ?_ v)
    obtain ⟨σ, hσ, hτσ⟩ := (hper j).exists_mem_Ico₀ Real.two_pi_pos τ
    exact mem_iUnion.2 ⟨j, σ, ⟨hσ.1, hσ.2.le⟩, hτσ.symm⟩
  choose v hv hvb using fun n : ℕ => exists_thin_tori e hG hGp hG1
    (show (0 : ℝ) < 1 / (n + 1) by positivity)
  -- the velocities
  have hvel : ∀ n j τ y, frameSpeed e (fun r => G j (r, v n j (r, y))) τ 1 =
      frameSpeed e (G j) (τ, v n j (τ, y)) (1, deriv (fun r => v n j (r, y)) τ) := fun n j τ y =>
    frameSpeed_comp_curve e (Φ := G j) (f := fun r => (r, v n j (r, y)))
      ((hG j _).mdifferentiableAt (by simp)) ((hasDerivAt_id τ).prodMk
        (((hv n j).1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
          τ).hasDerivAt)
  have hF : ∀ j, Continuous fun z : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      frameSpeed e (G j) (z.1, z.2.1) (1, z.2.2) := fun j =>
    (continuous_frameSpeed e (hG j)).comp (f := fun z : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ((z.1, z.2.1), ((1 : ℝ), z.2.2))) (by fun_prop)
  have hA : ∀ A : Form M, IsConnection A → ∀ j,
      Continuous fun z : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) => ∑ a,
        frameSpeed e (G j) (z.1, z.2.1) (1, z.2.2) a • A a (G j (z.1, z.2.1)) := fun A hA j =>
    continuous_finsetSum _ fun a _ => ((continuous_apply a).comp (hF j)).smul
      ((hA a).1.continuous.comp ((hG j).continuous.comp (by fun_prop)))
  have hbound : ∀ {V : Type} [NormedAddCommGroup V]
      (f : Fin l → ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) → V), (∀ j, Continuous (f j)) →
      ∃ C, 0 ≤ C ∧ ∀ n j, ∀ τ ∈ Icc 0 (2 * Real.pi), ∀ y, ‖y‖ ≤ 1 →
        ‖f j (τ, v n j (τ, y), deriv (fun r => v n j (r, y)) τ)‖ ≤ C := fun f hf => by
    choose C hC using fun j => (isCompact_Icc.prod ((isCompact_closedBall 0 1).prod
      (isCompact_closedBall 0 1))).exists_bound_of_continuousOn (s := Icc 0 (2 * Real.pi) ×ˢ
        closedBall (0 : Fin 3 → ℝ) 1 ×ˢ closedBall (0 : Fin 3 → ℝ) 1) (hf j).continuousOn
    refine ⟨∑ j, |C j|, Finset.sum_nonneg fun j _ => abs_nonneg _, fun n j τ hτ y hy => ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨h2, h3, -⟩ := (hv n j).2.2 τ y hy
    exact ((hC j _ ⟨hτ, mem_closedBall_zero_iff.2 (h2.trans h1),
      mem_closedBall_zero_iff.2 (h3.trans h1)⟩).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  refine ⟨fun n j τ y => G j (τ, v n j (τ, y)), fun n j => (hG j).comp
    (contDiff_fst.prodMk (hv n j).1).contMDiff, fun n j y τ => ?_,
    fun n j τ y hy => ((hv n j).2.2 τ y hy).2.2, fun n => ?_, ?_, fun A hA' => ?_,
    fun A hA' j τ y hy => ?_, fun j K O hK hO hKO => ?_⟩
  · have h := (hv n j).2.1 (τ, y)
    simp only [Prod.mk_add_mk, add_zero] at h
    simpa [h] using hGp j (τ, v n j (τ, y))
  · obtain ⟨η, hη, h⟩ := hbase
    refine ⟨η / 2, half_pos hη, fun j j' τ y hτ _ => ?_⟩
    have hev : ∀ᶠ r in 𝓝 τ, ∀ u, G j (r, u) = G j' (r, u) := by
      filter_upwards [ball_mem_nhds τ (half_pos hη)] with r hr u
      rw [mem_ball, Real.dist_eq] at hr
      simp only [G, h j j' r (by linarith [abs_sub_abs_le_abs_sub r τ])]
    rw [hvb n j j' τ y hev]
    exact hev.self_of_nhds _
  · obtain ⟨C, hC0, hC⟩ := hbound _ hF
    exact ⟨C, hC0, fun n j τ hτ y hy => (congrArg norm (hvel n j τ y)).trans_le (hC n j τ hτ y hy)⟩
  · obtain ⟨C, -, hC⟩ := hbound _ (hA A hA')
    refine ⟨C, fun n j τ hτ y hy => ?_⟩
    rw [alongCurve_eq_frameSpeed, hvel]
    exact hC n j τ hτ y hy
  · have h0 := frameSpeed_comp_curve e (Φ := G j) (f := fun r => (r, (0 : Fin 3 → ℝ))) (τ := τ)
      ((hG j _).mdifferentiableAt (by simp)) ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ 0))
    rw [show G j ∘ (fun r => (r, (0 : Fin 3 → ℝ))) = γ j from funext fun r => hE0 _] at h0
    have hlim : Tendsto (fun n => (τ, v n j (τ, y n), deriv (fun r => v n j (r, y n)) τ)) atTop
        (𝓝 (τ, 0, 0)) :=
      tendsto_const_nhds.prodMk_nhds ((squeeze_zero_norm (fun n => ((hv n j).2.2 τ _ (hy n)).1)
        tendsto_one_div_add_atTop_nhds_zero_nat).prodMk_nhds (squeeze_zero_norm
          (fun n => ((hv n j).2.2 τ _ (hy n)).2.1) tendsto_one_div_add_atTop_nhds_zero_nat))
    have h1 := ((hA A hA' j).tendsto (τ, 0, 0)).comp hlim
    simp only [← h0, show G j (τ, 0) = γ j τ from hE0 _] at h1
    simp only [alongCurve_eq_frameSpeed, hvel]
    exact h1
  · obtain ⟨U, V, -, hV, hKU, h0, hUV⟩ := generalized_tube_lemma hK isCompact_singleton
      (hO.preimage (hG j).continuous) (s := K) (t := {0}) (by
        rintro ⟨τ, v⟩ ⟨hτ, rfl⟩
        exact (congrArg (· ∈ O) (hE0 (γ j τ))).mpr (hKO hτ))
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn y hy τ hτ
    exact hUV ⟨hKU hτ, hεV (mem_ball_zero_iff.2 (((hv n j).2.2 τ y hy).1.trans_lt hn))⟩

end FurtherProofs.InstantonKnot
