/-
The chart in which a point above the level is blown up.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Chart
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Trading.BlowUp.Model
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.BallStretch

/-!
# The chart of a blow-up

The coordinates along a field at a point of a cut are scaled and compressed to a chart
`(z, w)` defined on all of `ℂ × ℂ`: near the origin the cut and the height are affine in the real
part of `w`, the field is a positive multiple of that direction, and the level lies at `re w = -1`.
The sign of the imaginary part of `w` is free.

## Main definitions

* `HandleCalculus.Wall.BlowUp.levelPoint`: the coordinates of a point of the level.
* `HandleCalculus.Wall.BlowUp.IsBlowUpChart`: the chart.

## Main results

* `HandleCalculus.Wall.BlowUp.exists_isBlowUpChart`: the chart exists.
-/

open Set Function Filter Topology Metric Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall.BlowUp

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The coordinates in space of the point `(z, w)` of the level, the height forgotten. -/
def levelPoint (η : ℝ) (q : C2) : E3 := !₂[q.1.re, q.1.im, η * q.2.im]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A chart on all of `ℂ × ℂ` in which, near the origin, the cut and the height are affine in the
real part of `w`, the field is vertical, and the level is parametrised by `Γ`. -/
structure IsBlowUpChart (X : M → E4) (f h : M → ℝ) (Γ : E3 → M) (x₀ : E3) (δ η : ℝ)
    (Ψ : C2 → M) : Prop where
  /-- It is a local diffeomorphism. -/
  localDiffeo : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ Ψ
  /-- It is injective. -/
  injective : Injective Ψ
  /-- The cut is affine. -/
  cut_eq : ∀ q : C2, ‖q‖ < 4 → h (Ψ q) = δ * (q.2.re + 1)
  /-- The height is affine. -/
  height_eq : ∀ q : C2, ‖q‖ < 4 → f (Ψ q) = f (Γ x₀) + δ * (q.2.re + 1)
  /-- The field is vertical. -/
  vertical : ∀ q : C2, ‖q‖ < 4 → ∃ ρ : ℝ, 0 < ρ ∧
    mfderiv 𝓘(ℝ, C2) (𝓡 4) Ψ q ((0 : ℂ), (1 : ℂ)) = ρ • X (Ψ q)
  /-- The level is the given one. -/
  level : ∀ q : C2, ‖q‖ < 4 → q.2.re = -1 → Ψ q = Γ (x₀ + δ • levelPoint η q)

/-- **The chart of a blow-up exists** in any neighbourhood of a point of the level at which the
height is the cut up to a constant. -/
theorem exists_isBlowUpChart {X : M → E4} {φ : ℝ → M → M} {f h : M → ℝ} {Γ : E3 → M}
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) {x₀ : E3}
    (hΓ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) (𝓡 4) ∞ Γ x) (hΓ0 : ∀ᶠ x in 𝓝 x₀, h (Γ x) = 0)
    (hΓd : Injective (mfderiv (𝓡 3) (𝓡 4) Γ x₀)) {U : Set M} (hU : U ∈ 𝓝 (Γ x₀))
    (hfh : ∀ x ∈ U, f x = f (Γ x₀) + h x) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ η : ℝ, (η = 1 ∨ η = -1) →
      ∃ Ψ : C2 → M, IsBlowUpChart X f h Γ x₀ δ η Ψ ∧ range Ψ ⊆ U := by
  obtain ⟨Θ, r, hr, hloc, hinj, hmaps, hfield, hlevel⟩ :=
    exists_flowChart hX hφ hh hΓ hΓ0 hΓd hU
  refine ⟨r / 18, by positivity, fun δ hδ η hη => ?_⟩
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hη1 : η ^ 2 = 1 := by rcases hη with rfl | rfl <;> norm_num
  -- coordinates as a point of Euclidean four-space
  let L : C2 ≃L[ℝ] E4 := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1.re, q.1.im, η * q.2.im, q.2.re]
      invFun := fun v => (⟨v 0, v 1⟩, ⟨v 3, η * v 2⟩)
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c q => by
        ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun q => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
          simp [← mul_assoc, ← sq, hη1]
      right_inv := fun v => by
        ext i; fin_cases i <;> simp [← mul_assoc, ← sq, hη1] }
  let C : C2 → E4 := fun q => (16 : ℝ) • ballShrink ((1 / 16 : ℝ) • L q)
  let A : E4 ≃L[ℝ] E3 × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (δ • !₂[v 0, v 1, v 2], δ * v 3)
      invFun := fun p => δ⁻¹ • !₂[p.1 0, p.1 1, p.1 2, p.2]
      map_add' := fun p q => by
        refine Prod.ext ?_ (by simp [mul_add])
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c q => by
        refine Prod.ext ?_ (by simp [mul_left_comm])
        ext i; fin_cases i <;> simp [mul_left_comm]
      left_inv := fun v => by
        ext i; fin_cases i <;> simp [hδ.1.ne']
      right_inv := fun p => by
        refine Prod.ext ?_ (by simp [hδ.1.ne'])
        ext i; fin_cases i <;> simp [hδ.1.ne'] }
  set B : C2 → E3 × ℝ := fun q => (x₀, δ) + A (C q)
  have hB : ∀ q, B q ∈ ball ((x₀, 0) : E3 × ℝ) r := fun q => by
    have h1 : ‖C q‖ ≤ 16 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      exact mul_le_of_le_one_right (by norm_num) (norm_ballShrink_lt _).le
    have hco : ∀ i, |C q i| ≤ 16 := fun i =>
      ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ i)).trans h1
    have h3 : ‖(!₂[C q 0, C q 1, C q 2] : E3)‖ ≤ 16 := by
      refine le_trans ?_ h1
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp only [Fin.sum_univ_three, Fin.sum_univ_four]
      simp
      nlinarith [sq_nonneg (C q 3)]
    have h18 : δ * 18 ≤ r := by linarith [hδ.2]
    rw [mem_ball, dist_eq_norm, show B q - (x₀, 0) =
      (δ • !₂[C q 0, C q 1, C q 2], δ + δ * C q 3) from
      Prod.ext (by simp [B, A]) (by simp [B, A]), Prod.norm_def, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
      nlinarith [hδ.1]
    · rw [Real.norm_eq_abs, abs_lt]
      obtain ⟨ha, hb⟩ := abs_le.1 (hco 3)
      constructor <;> nlinarith [hδ.1]
  have hCnear : ∀ q : C2, ‖q‖ < 4 → C q = L q := fun q hq => by
    have h1 : ‖q.1‖ < 4 := (norm_fst_le q).trans_lt hq
    have h2 : ‖q.2‖ < 4 := (norm_snd_le q).trans_lt hq
    have hL : ‖L q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [L, mul_pow, hη1]
      ring
    have hb : ‖(1 / 16 : ℝ) • L q‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      have : ‖L q‖ ≤ 8 := by nlinarith [norm_nonneg (L q), norm_nonneg q.1, norm_nonneg q.2]
      linarith
    show (16 : ℝ) • ballShrink _ = _
    rw [ballShrink_of_norm_le hb, smul_smul]
    norm_num
  have hBnear : ∀ q : C2, ‖q‖ < 4 →
      B q = (x₀ + δ • levelPoint η q, δ * (q.2.re + 1)) := fun q hq => by
    show (x₀, δ) + A (C q) = _
    rw [hCnear q hq]
    refine Prod.ext ?_ ?_
    · simp [A, L, levelPoint]
    · simp [A, L]; ring
  have hBl : IsLocalDiffeomorph 𝓘(ℝ, C2) 𝓘(ℝ, E3 × ℝ) ∞ B := fun q => by
    let s : E4 ≃L[ℝ] E4 := ContinuousLinearEquiv.smulLeft (Units.mk0 (16 : ℝ) (by norm_num))
    let L' : C2 ≃L[ℝ] E4 :=
      L.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 16 : ℝ) (by norm_num)))
    let A' : E4 ≃L[ℝ] E3 × ℝ := s.trans A
    have e : B = fun q => (x₀, δ) + A' (ballShrink (L' q)) := by
      funext q
      simp [B, C, A', L', s, ContinuousLinearEquiv.smulLeft]
    rw [e]
    have h1 := (isLocalDiffeomorph_ballShrink (n := 4) (L' q))
    have h2 : IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡 4) ∞ L' := L'.toDiffeomorph.isLocalDiffeomorph
    have h3 : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, E3 × ℝ) ∞ fun v => (x₀, δ) + A' v := fun v =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun v => (contDiff_const.add A'.contDiff).contMDiff v)
        (by rw [mfderiv_eq_fderiv, fderiv_const_add, A'.fderiv]; exact A'.bijective)
    exact ((h2 q).comp (𝓡 4) E4 h1).comp 𝓘(ℝ, E3 × ℝ) (E3 × ℝ) (h3 _)
  refine ⟨Θ ∘ B, ⟨fun q => (hBl q).comp (𝓡 4) M (hloc _ (hB q)), fun p q e => ?_,
    fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq ht => ?_⟩,
    range_subset_iff.2 fun q => hmaps (hB q)⟩
  · have e' : B p = B q := hinj (hB p) (hB q) e
    simp only [B, add_right_inj, EmbeddingLike.apply_eq_iff_eq, C] at e'
    refine L.injective (smul_right_injective E4 (show (1 / 16 : ℝ) ≠ 0 by norm_num) ?_)
    exact ballShrink_injective (smul_right_injective E4 (show (16 : ℝ) ≠ 0 by norm_num) e')
  · show h (Θ (B q)) = _
    rw [(hfield _ (hB q)).1, hBnear q hq]
  · show f (Θ (B q)) = _
    rw [hfh _ (hmaps (hB q)), (hfield _ (hB q)).1, hBnear q hq]
  · obtain ⟨ρ, hρ, hd⟩ := (hfield _ (hB q)).2
    refine ⟨δ * ρ, mul_pos hδ.1 hρ, ?_⟩
    have hev : ∀ᶠ p in 𝓝 q, ‖p‖ < 4 := continuous_norm.continuousAt.eventually (gt_mem_nhds hq)
    have hB1 : fderiv ℝ B q ((0 : ℂ), (1 : ℂ)) = δ • ((0 : E3), (1 : ℝ)) := by
      rw [EventuallyEq.fderiv_eq (hev.mono hBnear)]
      have hline : HasDerivAt (fun s : ℝ => q + s • ((0 : ℂ), (1 : ℂ))) ((0 : ℂ), (1 : ℂ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℂ), (1 : ℂ))).const_add q
      have hd : HasDerivAt (fun s : ℝ => ((x₀ + δ • levelPoint η q, δ * (q.2.re + s + 1)) : E3 × ℝ))
          (δ • ((0 : E3), (1 : ℝ))) 0 := by
        simpa [Prod.smul_mk] using (hasDerivAt_const (0 : ℝ) (x₀ + δ • levelPoint η q)).prodMk
          ((((hasDerivAt_id (0 : ℝ)).const_add q.2.re).add_const 1).const_mul δ)
      have hdiff : DifferentiableAt ℝ
          (fun p : C2 => ((x₀ + δ • levelPoint η p, δ * (p.2.re + 1)) : E3 × ℝ)) q :=
        ((hBl q).contMDiffAt.contDiffAt.congr_of_eventuallyEq
          (hev.mono fun p hp => (hBnear p hp).symm)).differentiableAt (by simp)
      refine ((hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_)
      exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s => by
        simp [levelPoint])
    rw [mfderiv_comp q ((hloc _ (hB q)).mdifferentiableAt (by simp))
      ((hBl q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    show (show E4 from mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ (B q)
      (show E3 × ℝ from fderiv ℝ B q ((0 : ℂ), (1 : ℂ)))) = _
    rw [hB1]
    refine ((mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ (B q)).map_smul δ _).trans ?_
    rw [hd]
    exact smul_smul δ ρ _
  · show Θ (B q) = _
    have e := hBnear q hq
    rw [ht, neg_add_cancel, mul_zero] at e
    rw [e]
    exact hlevel _ (e ▸ hB q)

end HandleCalculus.Wall.BlowUp

end
