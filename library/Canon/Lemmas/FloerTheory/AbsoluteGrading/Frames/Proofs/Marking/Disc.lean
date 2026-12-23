/-
Fixing a given disc around the marked point.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Straighten
import Canon.Lemmas.Manifold.ComplexModel

/-!
# Fixing a given chart disc

Scaling a chart disc into a smaller one extends to the surface by the identity outside a larger
disc.  So a diffeomorphism of positive Jacobian that fixes a point becomes one that fixes a given
chart disc pointwise, after a diffeomorphism that changes no point of a set off the disc.

## Main results

* `FloerTheory.AbsoluteGrading.exists_chartScale`: the scaling.
* `FloerTheory.AbsoluteGrading.exists_fix_closedBall`: the correction.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Scaling a chart disc**: a diffeomorphism of positive Jacobian, the identity off the disc of
radius `R`, that is the scaling by `c ≤ 1` in the chart on the disc of radius `r < R`. -/
theorem exists_chartScale (z : S) {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (hc1 : c ≤ 1)
    (htgt : closedBall (chartAt ℂ z z) R ⊆ (chartAt ℂ z).target) :
    ∃ m : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x ∉ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) R, m x = x) ∧
      ∀ y : ℂ, ‖y‖ ≤ r → m ((chartAt ℂ z).symm (chartAt ℂ z z + y)) =
        (chartAt ℂ z).symm (chartAt ℂ z z + c * y) := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  have hR : 0 < R := hr.trans hrR
  obtain ⟨hρ0, hσ0, hρ, hσ, hρmem, hσρ, hρσ⟩ := squeeze_spec hR
  set w := chartAt ℂ z z
  have hball : ∀ y ∈ ball (0 : ℂ) R, w + y ∈ closedBall w R := fun y hy => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (mem_ball_zero_iff.1 hy).le
  obtain ⟨hinj, hloc, -⟩ := chartBall_spec (x := z) hR fun y hy => htgt (hball y hy)
  have hcmem : ∀ y ∈ ball (0 : ℂ) R, c • y ∈ ball (0 : ℂ) R := fun y hy => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le] at *
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y) hc1) hy
  -- the scaling in the coordinates of the squeezed plane
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => unsqueeze R (c • squeeze R v)
  have hfs : ContDiff ℝ ∞ f := contDiffOn_univ.1
    (hσ.comp (hρ.const_smul c).contDiffOn fun v _ => hcmem _ (hρmem v))
  set V := {v : EuclideanSpace ℝ (Fin 2) | c⁻¹ • squeeze R v ∈ ball (0 : ℂ) R}
  have hV : IsOpen V := isOpen_ball.preimage (hρ.continuous.const_smul c⁻¹)
  set k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v => unsqueeze R (c⁻¹ • squeeze R v)
  have hfV : ∀ v, f v ∈ V ∧ k (f v) = v := fun v => by
    simp only [V, k, f, mem_ofPred_eq, hρσ _ (hcmem _ (hρmem v)), inv_smul_smul₀ hc.ne']
    exact ⟨hρmem v, hσρ v⟩
  have hks : ContDiffOn ℝ ∞ k V := hσ.comp (hρ.const_smul c⁻¹).contDiffOn fun v hv => hv
  have hbij : ∀ v, Bijective (fderiv ℝ f v) := fun v => by
    have h := (((hks.contDiffAt (hV.mem_nhds (hfV v).1)).differentiableAt
      (by simp)).hasFDerivAt.comp v (hfs.differentiable (by simp) v).hasFDerivAt)
    rw [show k ∘ f = id from funext fun u => (hfV u).2] at h
    have hi : Injective (fderiv ℝ f v) := LeftInverse.injective (g := fderiv ℝ k (f v)) fun u =>
      DFunLike.congr_fun (h.unique (hasFDerivAt_id v)) u
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ f v).toLinearMap)).1 hi⟩
  have hdet : 0 < (fderiv ℝ f 0).det := by
    set A := fderiv ℝ (squeeze R) 0
    set B := fderiv ℝ (unsqueeze R) 0
    have hA : HasFDerivAt (squeeze R) A 0 := (hρ.differentiable (by simp) 0).hasFDerivAt
    have hB : HasFDerivAt (unsqueeze R) B 0 :=
      ((hσ.contDiffAt (ball_mem_nhds 0 hR)).differentiableAt (by simp)).hasFDerivAt
    have hBA : ∀ v, B (A v) = v := by
      have h := (show HasFDerivAt (unsqueeze R) B (squeeze R 0) by rwa [hρ0]).comp 0 hA
      rw [show unsqueeze R ∘ squeeze R = id from funext hσρ] at h
      exact fun v => DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
    have hd : HasFDerivAt f (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
      have h := (show HasFDerivAt (unsqueeze R) B (c • squeeze R 0) by
        rwa [hρ0, smul_zero]).comp 0 (hA.const_smul c)
      have e : c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) = B.comp (c • A) :=
        ContinuousLinearMap.ext fun v => by
          show c • v = B (c • A v)
          rw [B.map_smul, hBA]
      rw [e]
      exact h
    rw [hd.fderiv]
    show 0 < LinearMap.det (c • LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  -- a radius for the inner disc
  obtain ⟨ρ, hρb⟩ := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (hσ.continuousOn.mono (closedBall_subset_ball hrR))).isBounded.subset_closedBall 0
  obtain ⟨h, C, hC, hhC, hhf⟩ := exists_diffeomorph_eqOn_closedBall (f := f)
    (δ := max ρ 1) (U := univ) (by positivity) isOpen_univ (subset_univ _) hfs.contDiffOn
    (fun a _ b _ e => (hfV a).2.symm.trans ((congrArg k e).trans (hfV b).2))
    (fun v _ => hbij v) hdet
  obtain ⟨m, hmo, hmi, hmout⟩ := Manifold.exists_diffeomorph_extend_ball hloc hinj h hC hhC
  obtain ⟨oS, hoS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  refine ⟨m, fun x => FloerAnalysis.Surgery.det_mfderiv_pos_of_preserves hoS hoS (hmo oS x),
    fun x hx => hmout x fun h' => hx ?_, fun y hy => ?_⟩
  · obtain ⟨v, -, rfl⟩ := h'
    exact ⟨_, hball _ (hρmem v), rfl⟩
  have hyR : y ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hy.trans_lt hrR)
  have hv : unsqueeze R y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (max ρ 1) :=
    closedBall_subset_closedBall (le_max_left _ _)
      (hρb (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hy)))
  have := hmi (unsqueeze R y)
  rw [hhf _ hv] at this
  simp only [chartBall, f, hρσ y hyR, hρσ _ (hcmem y hyR)] at this
  rwa [Complex.real_smul] at this

/-- Positive determinants multiply. -/
private theorem det_comp_pos {T U : ℂ →L[ℝ] ℂ} (hT : 0 < T.det) (hU : 0 < U.det) :
    0 < (T.comp U).det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos hT hU

/-- A right inverse of a map of positive determinant has positive determinant. -/
private theorem det_pos_of_comp_eq_id {T U : ℂ →L[ℝ] ℂ} (h : T.comp U = ContinuousLinearMap.id ℝ ℂ)
    (hT : 0 < T.det) : 0 < U.det := by
  have h1 : T.det * U.det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp,
      ← ContinuousLinearMap.toLinearMap_comp, h]
    exact LinearMap.det_id
  exact pos_of_mul_pos_right (h1 ▸ one_pos) hT.le

/-- **Fixing a given disc**: a diffeomorphism of positive Jacobian that fixes `z` is followed by
one, the identity on the image of a set `A`, so that the composite fixes the chart disc of radius
`r` pointwise; a larger disc has to miss `A` and its image. -/
theorem exists_fix_closedBall (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hΦ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x : ℂ →L[ℝ] ℂ).det) {z : S} (hΦz : Φ z = z)
    {A : Set S} (hA : IsClosed (Φ '' A)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (htgt : closedBall (chartAt ℂ z z) R ⊆ (chartAt ℂ z).target)
    (hdisj : Disjoint (A ∪ Φ '' A) ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) R)) :
    ∃ Ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∈ A, Ψ x = Φ x) ∧
      Ψ z = z ∧
      ∀ x ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, Ψ x = x := by
  set κ := chartAt ℂ z
  set w := κ z
  have hzA : z ∉ Φ '' A := fun h => disjoint_left.1 hdisj (Or.inr h)
    ⟨w, mem_closedBall_self (hr.trans hrR).le, κ.left_inv (mem_chart_source ℂ z)⟩
  obtain ⟨k, hk, hkout, δ, hδ, hkfix⟩ := exists_straighten Φ z (hΦ z) hA.isOpen_compl
    (by rwa [hΦz])
  rw [hΦz] at hkfix
  set c := min (δ / r) 1
  obtain ⟨m, hm, hmout, hmsc⟩ := exists_chartScale z hr hrR (c := c)
    (lt_min (div_pos hδ hr) one_pos) (min_le_right _ _) htgt
  have hmfix : ∀ x ∈ A ∪ Φ '' A, m x = x := fun x hx =>
    hmout x fun h => disjoint_left.1 hdisj hx h
  have hcr : ∀ y : ℂ, ‖y‖ ≤ r → ‖(c : ℂ) * y‖ ≤ δ := fun y hy => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
    calc c * ‖y‖ ≤ (δ / r) * r := mul_le_mul (min_le_left _ _) hy (norm_nonneg _) (by positivity)
      _ = δ := div_mul_cancel₀ _ hr.ne'
  have hball : ∀ y : ℂ, ‖y‖ ≤ r →
      m.symm (k (Φ (m (κ.symm (w + y))))) = κ.symm (w + y) := fun y hy => by
    rw [hmsc y hy, hkfix _ (hcr y hy), ← hmsc y hy, m.symm_apply_apply]
  have hdet : ∀ {f g : S → S}, MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f →
      MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g →
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) →
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x : ℂ →L[ℝ] ℂ).det) →
      ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ f) x : ℂ →L[ℝ] ℂ).det := by
    intro f g hf hg hf' hg' x
    rw [mfderiv_comp x (hg _) (hf x)]
    exact det_comp_pos (hg' _) (hf' _)
  have hsymm : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) m.symm x : ℂ →L[ℝ] ℂ).det := fun x => by
    refine det_pos_of_comp_eq_id ((mfderiv_comp x (m.mdifferentiable (by simp) _)
      (m.symm.mdifferentiable (by simp) _)).symm.trans ?_) (hm _)
    rw [show ⇑m ∘ ⇑m.symm = id from funext m.apply_symm_apply, mfderiv_id]
    rfl
  have hd : ∀ f : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f := fun f =>
    f.mdifferentiable (by simp)
  refine ⟨((m.trans Φ).trans k).trans m.symm, ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hdet (f := ⇑((m.trans Φ).trans k)) (g := ⇑m.symm) (hd ((m.trans Φ).trans k)) (hd m.symm)
      (hdet (f := ⇑(m.trans Φ)) (g := ⇑k) (hd (m.trans Φ)) (hd k)
        (hdet (f := ⇑m) (g := ⇑Φ) (hd m) (hd Φ) hm hΦ) hk) hsymm
  · show m.symm (k (Φ (m x))) = Φ x
    rw [hmfix x (.inl hx), hkout _ fun h => h (mem_image_of_mem Φ hx)]
    exact m.toEquiv.symm_apply_eq.2 (hmfix _ (.inr (mem_image_of_mem Φ hx))).symm
  · show m.symm (k (Φ (m z))) = z
    simpa [w, κ.left_inv (mem_chart_source ℂ z)] using hball 0 (by simpa using hr.le)
  · rintro _ ⟨y, hy, rfl⟩
    show m.symm (k (Φ (m (κ.symm y)))) = κ.symm y
    simpa using hball (y - w) (by rwa [mem_closedBall, dist_eq_norm] at hy)

end FloerTheory.AbsoluteGrading
