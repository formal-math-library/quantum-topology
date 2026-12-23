/-
The data of closed stars.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Images
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedExchange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckStar

/-!
# The data of closed stars

A problem on the closed disc that is glued from a problem with one end and an operator turned about
is smooth at infinity, and its added unknowns and equations are near the origin.  Its sign changes
with the order of the two parts.

## Main results

* `KnotContact.EndProblem.IsClosedStar.mem_closedPotentials`,
  `KnotContact.EndProblem.IsClosedStar.reframed`: the term of order zero and the boundary condition.
* `KnotContact.EndProblem.IsPiece.neckStar`: the added unknowns and equations.
* `KnotContact.EndProblem.hasClosedSign_neckStar_iff`: the sign in the other order.
-/

open Set Filter Topology SingularInstanton FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {Z : EndProblem} {C' : EndOperator} {r : Vec} {R ρ ρ' lam Λ η : ℝ}
  {Θ : ℂ → Vec →L[ℂ] Vec} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
  {φ : ℂ → Vec}

/-- Linear functions of values, along a map of the plane. -/
private theorem exists_finsupp_comp {q : (ℂ → Vec) → ℝ} {f : ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hq : ∀ ξ, q ξ = f.sum fun z ℓ => ℓ (ξ z)) {g : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ f.support, g z ∈ S) : ∃ f' : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f'.support, z ∈ S) ∧
      ∀ ξ : ℂ → Vec, q (fun z => ξ (g z)) = f'.sum fun z ℓ => ℓ (ξ z) := by
  classical
  refine ⟨f.mapDomain g, fun z hz => ?_, fun ξ => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    exact hf w hw
  · rw [hq, Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]

/-- The border of a problem whose unknowns and equations come in two lists. -/
private theorem gaugedBorder_append {m m' n n' : ℕ} (ψ : Fin m → ℂ → Vec) (ψ' : Fin m' → ℂ → Vec)
    (q : Fin n → (ℂ → Vec) → ℝ) (q' : Fin n' → (ℂ → Vec) → ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) :
    EndProblem.gaugedBorder ⟨F, B, m + m', Fin.append ψ ψ', n + n', Fin.append q q'⟩ Φ =
      (EndProblem.gaugedBorder ⟨F, B, m, ψ, n, q⟩ Φ).append
        (EndProblem.gaugedBorder ⟨F, B, m', ψ', n', q'⟩ Φ) := by
  have h1 : (fun j z => (Φ z).inverse (Fin.append ψ ψ' j z)) =
      Fin.append (fun j z => (Φ z).inverse (ψ j z)) fun j z => (Φ z).inverse (ψ' j z) :=
    funext fun j => by cases j using Fin.addCases <;> simp
  have h2 : (fun (ξ : ℂ → Vec) i => Fin.append q q' i fun z => Φ z (ξ z)) =
      fun ξ => Fin.append (fun i => q i fun z => Φ z (ξ z)) fun i => q' i fun z => Φ z (ξ z) :=
    funext₂ fun ξ i => by cases i using Fin.addCases <;> simp
  have h3 : (0 : Matrix (Fin (n + n')) (Fin (m + m')) ℝ) = Matrix.of fun i j =>
      Fin.addCases (fun i₁ => Fin.addCases ((0 : Matrix (Fin n) (Fin m) ℝ) i₁) 0 j)
        (fun i₂ => Fin.addCases 0 ((0 : Matrix (Fin n') (Fin m') ℝ) i₂) j) i := by
    ext i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp
  simp only [EndProblem.gaugedBorder, h1, h2, h3]
  rfl

namespace EndProblem

/-- The term of order zero of a closed star is smooth at infinity. -/
theorem IsClosedStar.mem_closedPotentials (h : Z.IsClosedStar C' lam ρ' Λ η F B)
    (hC' : ContDiffOn ℝ ∞ C'.potential upperHalf) : B ∈ closedPotentials := by
  classical
  have key (z : ℂ) (hz : z ∈ upperHalf) (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
      C'.potential z = invertForm B z := by
    rw [invertForm, h.potential_far _ (invert_mem_upperHalf hz)]
    · exact (invertForm_invertForm C'.potential h0).symm
    · rw [norm_invert]
      exact (one_le_inv₀ (norm_pos_iff.2 h0)).2 h1.le
  refine ⟨h.contDiffOn_potential, fun z => if z = 0 then C'.potential z else invertForm B z,
    fun z hz => ?_, fun z hz h0 => if_neg h0⟩
  rcases eq_or_ne z 0 with rfl | h0
  · refine (hC' 0 hz).congr_of_eventuallyEq ?_ (if_pos rfl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw hw1
    split_ifs with hw0
    · rfl
    · exact (key w hw hw0 (mem_ball_zero_iff.1 hw1)).symm
  · refine (contDiffWithinAt_invertForm h.contDiffOn_potential hz h0).congr_of_eventuallyEq ?_
      (if_neg h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw using if_neg hw

/-- In the frame of an operator turned about the boundary condition of a closed star is real far
out. -/
theorem IsClosedStar.reframed (h : Z.IsClosedStar C' lam ρ' Λ η F B) (hΘ : C'.IsFarFrame ρ Θ)
    (hρ : 1 ≤ 2 * ρ) (hC' : ContDiffOn ℝ ∞ C'.potential upperHalf) :
    let E := (Z.neckStar C' φ lam F B).reframed Θ
    ContDiff ℝ ∞ E.frame ∧ (∀ s : ℝ, 2 * ρ ≤ |s| → ∀ v, E.frame s v = fun i => (v i : ℂ)) ∧
      E.potential ∈ closedPotentials := by
  have hreal (s : ℝ) : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  refine ⟨?_, fun s hs v => ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ => (Θ s).inverse := contDiffOn_univ.1
      ((contDiffOn_frame_inverse hΘ.contDiffOn hΘ.bijective).comp
        Complex.ofRealCLM.contDiff.contDiffOn fun s _ => hreal s)
    exact ((ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp h1).clm_comp
      h.contDiff_frame
  · change (Θ s).inverse (F s v) = _
    rw [h.frame_far s (hρ.trans hs), hΘ.frame_eq s hs]
    exact (isInvertible_of_bijective (hΘ.bijective s (hreal s))).inverse_apply_self _
  · obtain ⟨Ξ, hΞ, hΞb, hΞΘ⟩ := hΘ.exists_extension
    exact IsClosedFrame.gaugePotential_mem ⟨hΘ.contDiffOn, hΞ, hΘ.bijective, hΞb, hΞΘ⟩
      (h.mem_closedPotentials hC')

/-- The added unknowns and equations of a closed star are near the origin. -/
theorem IsPiece.neckStar {N : ℕ} {A M δ : ℝ} (h : Z.IsPiece N A M δ)
    (hi : ∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (hlam : 0 < lam)
    (hA : A * lam ≤ ρ) (hN : φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hN0 : ∀ z, ρ < ‖z‖ → φ z = 0)
    {f : Fin C'.index → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ j, ∀ z ∈ (f j).support, z ∈ upperHalf ∧ 1 ≤ ρ * ‖z‖)
    (hq : ∀ j ξ, C'.forms j ξ = (f j).sum fun z ℓ => ℓ (ξ z)) :
    let E := Z.neckStar C' φ lam F B
    (∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) ∧
      ∀ z, E.image j z ≠ 0 → z ∈ upperHalf ∧ ‖z‖ ≤ ρ) ∧
      ∀ j, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ upperHalf ∧ ‖z‖ ≤ ρ) ∧
        ∀ ξ, E.form j ξ = f.sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨-, -, X, g, a, b, -, -, -, -, hZi, hg, hgf, -, -⟩ := h
  have hscale {z : ℂ} (hz : z / lam ∈ upperHalf) : z ∈ upperHalf := by
    have h1 : (z / (lam : ℂ)).im = z.im / lam := Complex.div_ofReal_im z lam
    have h2 : 0 ≤ z.im / lam := h1 ▸ hz
    exact (mul_nonneg h2 hlam.le).trans_eq (div_mul_cancel₀ z.im hlam.ne')
  refine ⟨fun j => ?_, fun j => ?_⟩
  · cases j using Fin.addCases with
    | left j =>
      simp only [EndProblem.neckStar, Fin.append_left]
      exact ⟨hN, fun z hz => ⟨(not_imp_comm.1 (hN.1 z) hz).1,
        le_of_not_gt fun hρz => hz (hN0 z hρz)⟩⟩
    | right j =>
      simp only [EndProblem.neckStar, Fin.append_right]
      refine ⟨?_, fun z hz => ?_⟩
      · have h1 := (discTargetSpace (Fin.elim0 : Fin 0 → ℝ)).smul_mem lam⁻¹
          (affine_mem_discTargets (hi j) (inv_pos.2 hlam) 0)
        simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_inv, ← div_eq_inv_mul] at h1
        exact h1
      · have h1 := (smul_ne_zero_iff.1 hz).2
        have h2 : z / lam ∈ upperHalf := (not_imp_comm.1 ((hi j).1 _) h1).1
        refine ⟨hscale h2, le_of_not_gt fun hρz => h1 (hZi j _ h2 ?_)⟩
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam.le, le_div_iff₀ hlam]
        exact hA.trans hρz.le
  · cases j using Fin.addCases with
    | left j =>
      simp only [EndProblem.neckStar, Fin.append_left]
      refine exists_finsupp_comp (hq j) (S := {z | z ∈ upperHalf ∧ ‖z‖ ≤ ρ}) fun z hz =>
        ⟨invert_mem_upperHalf (hf j z hz).1, ?_⟩
      have h1 := (hf j z hz).2
      rw [norm_invert]
      rcases eq_or_ne z 0 with rfl | h0
      · rw [norm_zero, mul_zero] at h1
        exact absurd h1 (not_le.2 one_pos)
      · exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h0)).2 h1
    | right j =>
      simp only [EndProblem.neckStar, Fin.append_right]
      refine exists_finsupp_comp (hgf j) (S := {z | z ∈ upperHalf ∧ ‖z‖ ≤ ρ}) fun z hz => ⟨?_, ?_⟩
      · rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
        exact mul_nonneg hlam.le (hg j z hz).1
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.le, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hg j z hz).2 hlam.le).trans hA

/-- Two parts of the unknowns and equations on the closed disc, exchanged. -/
private theorem hasClosedSign_append_comm {f c : Border (ℂ → Vec) (ℂ → Vec)} {σ : ℤˣ}
    (h : KnotContact.HasClosedSign B (c.append f) σ) (hB : B ∈ closedPotentials) :
    KnotContact.HasClosedSign B (f.append c) ((-1) ^ (f.m * c.m + f.n * c.n) * σ : ℤˣ) := by
  have h1 : ClosedFrames (c.append f) B := by
    have h := (TransportSign.isFraming h σ.ne_zero).1
    rwa [segment_start] at h
  obtain ⟨h2, h3⟩ := relSign_append_comm (U0 := closedSectionSpace) (T0 := closedTargetSpace)
    (realises_closed hB).isLinearMap h1
  have h4 := h.of_relSign hB h1 h2
  have h5 : relSign (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) closedSections closedTargets
      (discForms (Fin.elim0 : Fin 0 → ℝ)) (f.append c) (c.append f) =
        (-1) ^ (f.m * c.m + f.n * c.n) := h3
  rw [h5] at h4
  exact_mod_cast h4

/-- **Another order** of the unknowns and equations of a closed star. -/
theorem hasClosedSign_neckStar_iff {σ : ℤˣ} (hB : B ∈ closedPotentials) :
    (Z.neckStar C' φ lam F B).HasClosedSign σ ↔ (Z.closedWith C' φ lam F B).HasClosedSign
      ((-1) ^ (Z.unknowns + Z.equations * C'.index) * σ) := by
  refine and_congr_right fun _ => forall₂_congr fun Φ hΦ => ?_
  set f := gaugedBorder ⟨F, B, Z.unknowns, fun j z => lam⁻¹ • Z.image j (z / lam),
    Z.equations, fun j ξ => Z.form j fun z => ξ (lam * z)⟩ Φ
  set c := gaugedBorder ⟨F, B, 1, fun _ : Fin 1 => φ,
    C'.index, fun j ξ => C'.forms j fun z => ξ (invert z)⟩ Φ
  have e1 : (Z.closedWith C' φ lam F B).gaugedBorder Φ = f.append c := gaugedBorder_append ..
  have e2 : (Z.neckStar C' φ lam F B).gaugedBorder Φ = c.append f := gaugedBorder_append ..
  have hf : f.m * c.m + f.n * c.n = Z.unknowns + Z.equations * C'.index :=
    congrArg (· + Z.equations * C'.index) (mul_one Z.unknowns)
  rw [e1, e2]
  refine ⟨fun h => hf ▸ hasClosedSign_append_comm h (hΦ.gaugePotential_mem hB), fun h => ?_⟩
  have h1 := hasClosedSign_append_comm h (hΦ.gaugePotential_mem hB)
  rwa [mul_comm c.m, mul_comm c.n, hf, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_mul] at h1

end EndProblem

end KnotContact

end
