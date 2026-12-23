/-
The orthogonal part of a rough field of endomorphisms is Lipschitz.
-/
import Canon.Lemmas.InstantonFloer.RoughFunctions
import Canon.Lemmas.InstantonFloer.SelfDualSmooth

/-!
# The orthogonal part of a rough field of endomorphisms

Let `G` be a smooth metric and `A` a field of endomorphisms with rough entries, of which those
between the first two and the last two vectors of the frame are small.  A self-dual endomorphism is
determined by one of its values.  On the first vector of the frame the orthogonal part of `A` is,
up to a positive factor, the second one plus small terms, so that the orthogonal part is Lipschitz.

## Main results

* `isBigO_sub_orthogonalPart`
-/

open Matrix Filter Asymptotics Topology

namespace SingularInstanton

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter X} {ρ : X → ℝ} {x₀ : X}
  {G A : X → Matrix (Fin 4) (Fin 4) ℝ}

/-- The 2-form of the self-dual part of a blockwise field of endomorphisms. -/
theorem isBlockwise_mul_selfDualEnd (hl : l ≤ 𝓝 x₀) (hρ : ρ =O[l] fun _ => (1 : ℝ))
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun x => G x i j) x₀) (hG0 : (G x₀).PosDef)
    (hGl : ∀ᶠ x in l, (G x).PosDef) (hGb : IsBlockwise l ρ G) (hA : IsBlockwise l ρ A) :
    IsBlockwise l ρ fun x => G x * selfDualEnd (G x) (A x) := by
  have h1 := (hGb.mul hA hρ).sub (hGb.mul hA hρ).transpose
  have h2 := h1.add (((hGb.mul (h1.dualMatrix hρ) hρ).mul hGb hρ).smul
    (isRough_of_contDiffAt hρ (((contDiffAt_det hG).sqrt hG0.det_pos.ne').inv
      (Real.sqrt_pos.2 hG0.det_pos).ne') hl))
  have e (i j : Fin 4) := hGl.mono fun x hx =>
    (congrFun (congrFun (mul_selfDualEnd hx (A x)) i) j).symm
  exact fun i j => ⟨(h2 i j).1.congr (e i j), fun h => ((h2 i j).2 h).congr (e i j)⟩

/-- **The orthogonal part of a blockwise field** of endomorphisms is Lipschitz if the 2-form of its
self-dual part has a lower bound on the first two vectors of the frame. -/
theorem isBigO_sub_orthogonalPart (hl : l ≤ 𝓝 x₀) (hρ : Tendsto ρ l (𝓝 0))
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun x => G x i j) x₀) (hG0 : (G x₀).PosDef)
    (hGl : ∀ᶠ x in l, (G x).PosDef) (hGb : IsBlockwise l ρ G) (hA : IsBlockwise l ρ A) {c σ : ℝ}
    (hc : 0 < c) (hσ : σ * σ = 1) (h : ∀ᶠ x in l, c ≤ σ * (G x * selfDualEnd (G x) (A x)) 1 0)
    (i j : Fin 4) : (fun p : X × X => orthogonalPart (G p.1) (A p.1) i j -
      orthogonalPart (G p.2) (A p.2) i j) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ := by
  have hρ' : ρ =O[l] fun _ => (1 : ℝ) := hρ.isBigO_one ℝ
  have hΨ := isBlockwise_mul_selfDualEnd hl hρ' hG hG0 hGl hGb hA
  set Ψ := fun x => G x * selfDualEnd (G x) (A x) with hΨe
  let m (x : X) : ℝ := σ * Ψ x 1 0
  have hm : IsRough l ρ fun x => (m x)⁻¹ :=
    ((isRough_const hρ' σ).mul (hΨ 1 0).1).inv hc (h.mono fun x hx => hx.trans (le_abs_self _))
  let Y (x : X) : Fin 4 → ℝ := ![0, σ, (m x)⁻¹ * Ψ x 2 0, (m x)⁻¹ * Ψ x 3 0]
  have h2 := hm.mul_isSmall ((hΨ 2 0).2 (by decide))
  have h3 := hm.mul_isSmall ((hΨ 3 0).2 (by decide))
  have hY (i : Fin 4) : (fun p : X × X => Y p.1 i - Y p.2 i) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ := by
    have h0 (c : ℝ) : (fun _ : X × X => c - c) =O[l ×ˢ l] fun p => ‖p.1 - p.2‖ := by
      simpa using isBigO_zero _ _
    fin_cases i
    exacts [h0 _, h0 _, h2.isBigO_sub, h3.isBigO_sub]
  let Y₀ : Fin 4 → ℝ := ![0, σ, 0, 0]
  have hYt : Tendsto (fun x => (x, Y x)) l (𝓝 (x₀, Y₀)) := by
    refine Tendsto.prodMk_nhds hl (tendsto_pi_nhds.2 fun i => ?_)
    fin_cases i
    exacts [tendsto_const_nhds, tendsto_const_nhds, h2.isBigO.trans_tendsto hρ,
      h3.isBigO.trans_tendsto hρ]
  have he : (Pi.single 0 1 : Fin 4 → ℝ) ≠ 0 := by simp
  have hinv {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M.PosDef) (y : Fin 4 → ℝ) :
      M *ᵥ (M⁻¹ *ᵥ y) = y := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hM.det_pos.ne'.isUnit, one_mulVec]
  let F (i j : Fin 4) (q : X × (Fin 4 → ℝ)) : ℝ :=
    orthogonalPart (G q.1) (vecMulVec ((G q.1)⁻¹ *ᵥ q.2) (G q.1 *ᵥ Pi.single 0 1)) i j
  have hF : ContDiffAt ℝ 1 (F i j) (x₀, Y₀) := by
    have h4 (i j : Fin 4) : ContDiffAt ℝ 1 (fun q : X × (Fin 4 → ℝ) => G q.1 i j) (x₀, Y₀) :=
      (hG i j).comp (x₀, Y₀) contDiffAt_fst
    have h5 (i : Fin 4) : ContDiffAt ℝ 1 (fun q : X × (Fin 4 → ℝ) => q.2 i) (x₀, Y₀) :=
      contDiffAt_pi.1 contDiffAt_snd i
    refine contDiffAt_orthogonalPart h4 (fun i j => ?_) hG0 (fun h6 => ?_) i j
    · simp only [vecMulVec_apply, mulVec, dotProduct]
      exact (ContDiffAt.sum fun k _ => (contDiffAt_inv_apply h4 hG0.det_pos.ne' i k).mul (h5 k)).mul
        (ContDiffAt.sum fun k _ => (h4 j k).mul contDiffAt_const)
    · have h7 := selfDualEnd_vecMulVec_mulVec hG0 (x := Pi.single 0 1) (v := (G x₀)⁻¹ *ᵥ Y₀)
        (by simp [hinv hG0, Y₀])
      rw [h6, zero_mulVec, eq_comm, smul_eq_zero] at h7
      have h8 := congrArg (G x₀ *ᵥ ·) (h7.resolve_left
        (by simpa using (hG0.dotProduct_mulVec_pos he).ne'))
      simp only [hinv hG0, mulVec_zero] at h8
      have h9 : σ = 0 := congrFun h8 1
      simp [h9] at hσ
  have hK : ∀ᶠ x in l, orthogonalPart (G x) (A x) i j = F i j (x, Y x) := by
    filter_upwards [hGl, h] with x hx hcx
    have hmx : 0 < m x := hc.trans_le hcx
    obtain ⟨r, hr, h4, h5⟩ := exists_selfDualEnd_eq_smul (A := A x) hx fun h0 => by
      simp [m, Ψ, h0] at hmx
    have h6 := isSelfDual_selfDualEnd hx (A x)
    have h7 : IsSelfDual (G x) (orthogonalPart (G x) (A x)) := by
      have := h6.smul r⁻¹
      rwa [h4, inv_smul_smul₀ hr.ne'] at this
    have h8 : Ψ x *ᵥ Pi.single 0 1 = m x • Y x := by
      have h9 : Ψ x 0 0 = 0 := by
        have := congrFun (congrFun h6.transpose_eq 0) 0
        rw [transpose_apply, Matrix.neg_apply] at this
        exact self_eq_neg.1 this
      ext k
      rw [mulVec_single_one]
      fin_cases k
      · simp [Y, h9]
      · simp only [Y, m]
        simp
        linear_combination (-Ψ x 1 0) * hσ
      · simp [Y, hmx.ne']
      · simp [Y, hmx.ne']
    have h9 : orthogonalPart (G x) (A x) *ᵥ Pi.single 0 1 = (m x / r) • ((G x)⁻¹ *ᵥ Y x) := by
      have h10 := congrArg ((G x)⁻¹ *ᵥ ·) h8
      simp only [Ψ, mulVec_smul, ← mulVec_mulVec _ (G x)] at h10
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hx.det_pos.ne'.isUnit, one_mulVec, h4,
        smul_mulVec] at h10
      rw [div_eq_inv_mul, mul_smul, ← h10, inv_smul_smul₀ hr.ne']
    simp only [F]
    rw [orthogonalPart_vecMulVec hx h5 h7 he (div_pos hmx hr) h9]
  have h4 : (fun p : X × X => F i j (p.1, Y p.1) - F i j (p.2, Y p.2)) =O[l ×ˢ l]
      fun p => ‖p.1 - p.2‖ := by
    refine ((hF.isBigO_sub hYt).comp_tendsto (tendsto_map.prodMap tendsto_map)).trans ?_
    exact ((isBigO_refl (fun p : X × X => p.1 - p.2) _).norm_right.prod_left
      (isBigO_pi.2 hY)).norm_left
  exact h4.congr' ((hK.prod_mk hK).mono fun p hp => (congrArg₂ (· - ·) hp.1 hp.2).symm) (.refl _ _)

end SingularInstanton
