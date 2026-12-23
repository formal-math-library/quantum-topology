/-
The direction of a ring in a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReflectedHalf

/-!
# The direction of the ring

On the covering of the ring there is a field without zeros, which rotates the ring.  If the time on
the neck of a half in the covering does not change along the ring, then the field is turned to the
direction of the time on the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isTimeField_of_ring`
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A function which does not change along the ring has no derivative in this direction. -/
private theorem mfderiv_eq_zero_of_circle {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] {β : X → ℂ × ℂ} {x : X}
    (hβ : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ β x) {t : X → ℝ}
    (ht : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ t)
    (h : ∀ y, ‖(β y).1‖ = ‖(β x).1‖ → (β y).2 = (β x).2 → t y = t x) {v : TangentSpace (𝓡 4) x}
    (hv : mfderiv (𝓡 4) 𝓘(ℝ, ℂ × ℂ) β x v = (Complex.I * (β x).1, (0 : ℂ))) :
    mfderiv (𝓡 4) 𝓘(ℝ) t x v = 0 := by
  obtain ⟨Φ, hx, hΦ⟩ := hβ
  let u : ℂ × ℂ → ℝ := t ∘ Φ.symm
  have hq : β x ∈ Φ.target := hΦ hx ▸ Φ.map_source hx
  have hu : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ) ∞ u (β x) :=
    (ht _).comp _ (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq))
  have h1 : t =ᶠ[𝓝 x] u ∘ β := by
    filter_upwards [Φ.open_source.mem_nhds hx] with y hy
    show t y = t (Φ.symm (β y))
    rw [hΦ hy]
    exact congrArg t (Φ.left_inv' hy).symm
  let γ : ℝ → ℂ × ℂ := fun s => (Complex.exp (s * Complex.I) * (β x).1, (β x).2)
  have hγ0 : γ 0 = β x := by simp [γ]
  have hγ : HasDerivAt γ (Complex.I * (β x).1, 0) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I
    have h3 := h2.cexp.mul_const (β x).1
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h3
    exact h3.prodMk (hasDerivAt_const _ _)
  have h4 : u ∘ γ =ᶠ[𝓝 0] fun _ => t x := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (hγ0.symm ▸ Φ.open_target.mem_nhds hq)] with s hs
    have h5 : β (Φ.symm (γ s)) = γ s := (hΦ (Φ.map_target hs)).trans (Φ.right_inv' hs)
    refine h _ ?_ ?_
    · rw [h5]
      simp [γ, Complex.norm_exp_ofReal_mul_I]
    · rw [h5]
  have h6 := (hγ0.symm ▸ hu.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h7 := h6.unique ((hasDerivAt_const 0 (t x)).congr_of_eventuallyEq h4)
  rw [hγ0] at h7
  have h8 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ × ℂ) β x :=
    ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hx)).congr_of_eventuallyEq
      (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx))).mdifferentiableAt (by simp)
  have h9 := mfderiv_comp_apply x (hu.mdifferentiableAt (by simp)) h8 v
  rw [hv, mfderiv_eq_fderiv] at h9
  exact (DFunLike.congr_fun h1.mfderiv_eq v).trans (h9.trans h7)

/-- **The direction of the ring** is turned to the direction of the time on the neck, if the time
on the neck does not change along the ring. -/
theorem TwistedHalf.exists_isTimeField_of_ring {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    (R : TwistedHalf f A c) {F : RingHole} {m : ℕ} {τ : R.toPiece → F.piece m}
    (hτ : Piece.IsPart τ) (h : ∀ x y, 0 < R.neckTime x →
      ‖(F.base m (τ y)).1‖ = ‖(F.base m (τ x)).1‖ → (F.base m (τ y)).2 = (F.base m (τ x)).2 →
        R.neckTime y = R.neckTime x) :
    ∃ p, R.IsTimeField p 1 := by
  let β : R.toPiece → ℂ × ℂ := fun x => F.base m (τ x)
  have hβ : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ β := fun x =>
    (hτ.isLocalDiffeomorph x).comp 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) (IsLabelling.isLocalDiffeomorph_base _)
  have hβs : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ β := hβ.contMDiff
  let D (x : R.toPiece) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i =>
    ![(frameDeriv R.toPiece.frame i β x).1.re, (frameDeriv R.toPiece.frame i β x).1.im,
      (frameDeriv R.toPiece.frame i β x).2.re, (frameDeriv R.toPiece.frame i β x).2.im]
  have hD (i x) : frameDeriv R.toPiece.frame i β x =
      ((⟨D x i 0, D x i 1⟩, ⟨D x i 2, D x i 3⟩) : ℂ × ℂ) := rfl
  have hD0 (x) : (D x).det ≠ 0 := by
    obtain ⟨B, hB, hB'⟩ := hτ.exists_matrix x
    rw [show D x = B from ?_]
    · exact hB.ne'
    have h1 (i) : frameDeriv R.toPiece.frame i β x =
        ((⟨B i 0, B i 1⟩, ⟨B i 2, B i 3⟩) : ℂ × ℂ) := by
      refine (mfderiv_comp_apply x ((RingHole.contMDiff_base (τ x)).mdifferentiableAt (by simp))
        ((hτ.contMDiff x).mdifferentiableAt (by simp)) (R.toPiece.frame i x)).trans ?_
      rw [hB', map_sum]
      simp only [map_smul, RingHole.mfderiv_base_frame]
      exact sum_smul_ringFrame (B i) (β x)
    ext i j
    have h2 := (hD i x).symm.trans (h1 i)
    simp only [Prod.ext_iff, Complex.ext_iff] at h2
    fin_cases j
    exacts [h2.1.1, h2.1.2, h2.2.1, h2.2.2]
  have hDs (i j) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => D x i j := by
    have h1 := contMDiff_frameDeriv (contMDiffOn_univ.1 (R.toPiece.isLocalFrameOn.contMDiffOn i))
      hβs
    have h2 := contDiff_fst.comp_contMDiff h1
    have h3 := contDiff_snd.comp_contMDiff h1
    fin_cases j
    exacts [Complex.reCLM.contDiff.comp_contMDiff h2, Complex.imCLM.contDiff.comp_contMDiff h2,
      Complex.reCLM.contDiff.comp_contMDiff h3, Complex.imCLM.contDiff.comp_contMDiff h3]
  have hβG (g : Fin 2 → ℤˣ) (x) : β (g • x) = β x :=
    (congrArg (F.base m) (hτ.map_smul g x)).trans (IsLabelling.base_smul g _)
  have hDG (g : Fin 2 → ℤˣ) (x) : D (g • x) = D x := by
    have h1 (i) : frameDeriv R.toPiece.frame i β (g • x) = frameDeriv R.toPiece.frame i β x := by
      have h2 := (R.toPiece.isTwist.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i
        (hβs.mdifferentiableAt (by simp))
      rw [show β ∘ (R.toPiece.isTwist.homeomorph g).toOpenPartialHomeomorph = β
        from funext (hβG g)] at h2
      exact h2.symm
    simp only [D, h1]
  let w (x : R.toPiece) : Fin 4 → ℝ := ![-(β x).1.im, (β x).1.re, 0, 0]
  let a (x : R.toPiece) : Fin 4 → ℝ := w x ᵥ* (D x)⁻¹
  have hws (i) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => w x i := by
    have h2 := contDiff_fst.comp_contMDiff hβs
    fin_cases i
    exacts [(Complex.imCLM.contDiff.comp_contMDiff h2).neg,
      Complex.reCLM.contDiff.comp_contMDiff h2, contMDiff_const, contMDiff_const]
  have ha (x) : ∑ k, a x k • frameDeriv R.toPiece.frame k β x = (Complex.I * (β x).1, 0) := by
    have h1 : a x ᵥ* D x = w x := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hD0 x).isUnit, Matrix.vecMul_one]
    have h2 (i) :
        a x 0 * D x 0 i + a x 1 * D x 1 i + a x 2 * D x 2 i + a x 3 * D x 3 i = w x i := by
      rw [← h1, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    simp only [hD, Fin.sum_univ_four]
    simp only [Prod.ext_iff, Complex.ext_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa [w] using h2 0
    · simpa [w] using h2 1
    · simpa [w] using h2 2
    · simpa [w] using h2 3
  have has (k) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => a x k := by
    simp only [a, Matrix.vecMul, dotProduct]
    exact ContMDiff.sum fun i _ => (hws i).mul fun x =>
      contMDiffAt_inv_apply (fun i j => hDs i j x) (hD0 x) i k
  have ha0 (x) : 0 < ∑ k, a x k ^ 2 := by
    refine (Finset.sum_nonneg fun k _ => sq_nonneg _).lt_of_ne' fun h1 => ?_
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (a x k)).1 h1
    have h3 := ha x
    rw [Finset.sum_eq_zero fun k hk => by rw [pow_eq_zero_iff two_ne_zero |>.1 (h2 k hk),
      zero_smul]] at h3
    exact mul_ne_zero Complex.I_ne_zero (IsLabelling.base_mem (τ x)).1.1
      (congrArg Prod.fst h3).symm
  have hat (x) (hx : 0 < R.neckTime x) :
      ∑ k, a x k * frameDeriv R.toPiece.frame k R.neckTime x = 0 := by
    have h1 := mfderiv_eq_zero_of_circle (hβ x) R.isNeckTimeFunction.contMDiff (h x · hx)
      (v := ∑ k, a x k • R.toPiece.frame k x) (by
        rw [map_sum]
        simp only [map_smul]
        exact ha x)
    rw [map_sum] at h1
    simp only [map_smul] at h1
    exact h1
  obtain ⟨p, hp, -⟩ := R.exists_isTimeField has (fun g x => by simp only [a, w, hDG, hβG]) ha0
    fun x hx => (hat x hx).ge
  exact ⟨p, hp⟩

end FurtherProofs.PropertyP
