/-
The angle of the covectors of a thin knot.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Arguments
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Closure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# The angle of the covectors of a thin knot

The covectors over a thin knot have angles in the planes across the circle.  Once about the knot the
angle goes back by one turn.  Once along the knot it grows by as many turns as the vertical field
makes against a Seifert normal field, and this is the exponent sum of the braid.

## Main results

* `KnotContact.Thin.isBlackboardClosure_upright`: a knot that follows the strands of a braid is its
  closure, with the vertical field as framing.
* `KnotContact.Thin.exists_covectorAngle`: the angle.
-/

open Braid Braid.ClosedBraid
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}

/-- A knot that follows strands homotopic to those of a word is the closure of its braid, with the
vertical field as framing. -/
theorem isBlackboardClosure_upright {m : ℕ} (h : ConfHomotopic ρ r z r' z')
    {w : List (Fin (n - 1) × Bool)} {e : Fin n ≃ Fin n} (hw : ReadsOn r' z' w e 0 (2 * Real.pi))
    (f : Fin m → Fin n) (hf : ∀ k, ∃! c, ρ.SameCycle (f c) k)
    (L : Knot.Link 𝓘(ℝ, Space) Space m) (hbr : IsBraided L)
    (hL : ∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod ρ (f c) * t),
      z (f c) (Function.minimalPeriod ρ (f c) * t)) (Function.minimalPeriod ρ (f c) * t)) :
    IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) (upright L hbr) := by
  -- the strands are renumbered by their slots
  have h₁ := h.relabel e
  have hw₁ := hw.relabel e
  rw [Equiv.symm_trans_self] at hw₁
  have hc₁ := h₁.isConfLoop_right
  have hρw : (e.symm.trans ρ).trans e = strandPerm w := by
    ext a
    have h1 := ReadsOn.monodromy_eq hc₁ hw₁ a
    have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
    rw [Equiv.refl_apply] at h1 h2
    rw [h1, h2]
  rw [hρw] at h₁ hc₁
  -- the loop that reads the word is homotopic to the loop of the closed braid of the word
  obtain ⟨Φ, hΦ, hΦs, h₂⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hw₁ (readsOn_strandPos w)
  have hall := (h₁.trans h₂).trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  have hf₁ : ∀ k : Fin n, ∃! c : Fin m, (strandPerm w).SameCycle (e (f c)) k := fun k => by
    obtain ⟨c, hc1, hc2⟩ := hf (e.symm k)
    rw [← hρw]
    exact ⟨c, (sameCycle_conj_iff e ρ _ _).2 hc1,
      fun c' hc' => hc2 c' ((sameCycle_conj_iff e ρ _ _).1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod (strandPerm w) (e (f c)) =
      Function.minimalPeriod ρ (f c) := fun c => by
    rw [← hρw]
    exact minimalPeriod_conj e ρ (f c)
  have hb := isClosedBraid_closedBraid w (fun c => e (f c)) hf₁
  refine (Braid.isBlackboardClosure_upright hb).of_isotopic
    (upright_isotopic_of_confHomotopic hall (fun c => e (f c)) hf₁ L _ hbr hb.isBraided
      (fun c t => ?_) fun c t => ?_).symm
  · rw [hL, hper, Equiv.symm_apply_apply]
  · rw [closedBraid_apply]

/-- The vectors across a knot that goes round the axis keep their orientation in the plane of the
direction away from the axis and that of the axis. -/
private theorem inner_mul_lt {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    (hbr : IsBraided K) {s θ R : ℝ} (hR : 0 < R) (h0 : K 0 s 0 = R * Real.cos θ)
    (h1 : K 0 s 1 = R * Real.sin θ) :
    ⟪cyl (1, 0) θ, N s⟫ * cross (unitTangent K s) (N s) 2 <
      ⟪cyl (1, 0) θ, cross (unitTangent K s) (N s)⟫ * N s 2 := by
  have h2 := hbr 0 s
  rw [h0, h1] at h2
  have h3 : 0 < Real.cos θ * unitTangent K s 1 - Real.sin θ * unitTangent K s 0 := by
    have h4 : 0 < ‖deriv (K 0) s‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (K.deriv_ne_zero 0 s))
    have h5 : 0 < Real.cos θ * deriv (K 0) s 1 - Real.sin θ * deriv (K 0) s 0 := by
      refine pos_of_mul_pos_right ?_ hR.le
      linarith
    have h6 := mul_pos h4 h5
    simp only [unitTangent, PiLp.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨-, hn, ht⟩ := (isUnitPair_unitTangent hN s).inner_self
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three] at hn ht
  simp [PiLp.inner_apply, Fin.sum_univ_three, cyl, cross, cross_apply]
  refine sub_pos.1 (lt_of_lt_of_eq h3 ?_)
  linear_combination (Real.sin θ * unitTangent K s 0 - Real.cos θ * unitTangent K s 1) * hn +
    (Real.cos θ * N s 1 - Real.sin θ * N s 0) * ht

/-- The vertical field turns against a Seifert normal field as often as the exponent sum tells. -/
private theorem exists_turn {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N)
    {hbr : IsBraided K} {σ : BraidGroup n} (hσ : IsBlackboardClosure σ (upright K hbr))
    (hsq : ∀ s, 0 < N s 2 ^ 2 + cross (unitTangent K s) (N s) 2 ^ 2) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ (∀ s (j : ℤ), φ (s + j * (2 * Real.pi)) =
      φ s + ((BraidGroup.exponentSum n σ).toAdd * j : ℤ) * (2 * Real.pi)) ∧
      ∀ s, ∃ R > 0, N s 2 = R * Real.cos (φ s) ∧
        cross (unitTangent K s) (N s) 2 = R * Real.sin (φ s) := by
  have hd : ContDiff ℝ ∞ (deriv (K 0)) := hN.framed.contDiff_deriv_toFun 0
  have hdp : Function.Periodic (deriv (K 0)) (2 * Real.pi) := hN.framed.periodic_deriv_toFun 0
  simp only [cross_unitTangent] at hsq ⊢
  obtain ⟨φ, k, hφ, hφp, hpol⟩ := Knot.Link.AngularForm.exists_polar_angle (x := fun s => N s 2)
    (y := fun s => Knot.normalQuarter (deriv (K 0) s) (N s) 2) (contDiff_euclidean.1 hN.contDiff 2)
    (contDiff_euclidean.1 (Knot.contDiff_normalQuarter hd hN.contDiff (K.deriv_ne_zero 0)) 2)
    (fun s => by simp only [hN.periodic s]) (fun s => by simp only [hN.periodic s, hdp s]) hsq
  have hiso : (upright K hbr).IsotopicB (hN.framed.twist fun _ => k) :=
    (hN.framed.isotopic_turn_of_inner_pos (upright K hbr) (fun _ _ => rfl) (fun _ => hφ)
      (fun _ => ⟨k, hφp⟩) fun i s => by
        obtain rfl := Subsingleton.elim 0 i
        have h1 : hN.framed.turnedField (fun _ => φ) 0 s = Real.cos (φ s) • N s +
            Real.sin (φ s) • Knot.normalQuarter (deriv (K 0) s) (N s) :=
          congrArg (fun v => Knot.normalRot (deriv (K 0) s) v (φ s))
            (Knot.normalPart_of_inner_eq_zero (hN.inner_deriv s))
        obtain ⟨h2, h3⟩ := hpol s
        have h4 := Real.sqrt_pos.2 (hsq s)
        set R := √(N s 2 ^ 2 + Knot.normalQuarter (deriv (K 0) s) (N s) 2 ^ 2)
        rw [h1, upright_framing, EuclideanSpace.inner_single_left, map_one, one_mul,
          PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, h2, h3, smul_eq_mul, smul_eq_mul]
        linear_combination h4 - R * Real.cos_sq_add_sin_sq (φ s)).trans
      (hN.framed.isotopic_turn_turn (fun _ => hφ) _ _ _ (fun _ => k) (fun _ => hφp)
        fun i t => by ring)
  obtain ⟨ε₁, hε₁, h1⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h2⟩ := hN.framed.exists_pos_forall_linkingIntegral_pushoff_twist fun _ => k
  obtain ⟨ε₃, hε₃, h3⟩ := hN.exists_linkingIntegral_eq_zero
  obtain ⟨ε₄, hε₄, h4⟩ := hσ.exists_pos_linkingIntegral_pushoff_eq_exponentSum
  obtain ⟨δ, hδ, hle⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₁ ∧ δ ≤ ε₂ ∧ δ ≤ ε₃ ∧ δ ≤ ε₄ :=
    ⟨min (min ε₁ ε₂) (min ε₃ ε₄), by positivity, by simp, by simp, by simp, by simp⟩
  have h5 := ((h4 δ hδ hle.2.2.2).symm.trans (h1 δ hδ hle.1 0)).trans
    ((h2 δ hδ hle.2.1 0).trans (congrArg (· + 4 * Real.pi * k) (h3 δ hδ hle.2.2.1)))
  rw [zero_add] at h5
  obtain rfl : k = (BraidGroup.exponentSum n σ).toAdd := by
    exact_mod_cast (mul_left_cancel₀ (by positivity) h5).symm
  refine ⟨φ, hφ.continuous, fun s j => ?_, fun s => ⟨_, Real.sqrt_pos.2 (hsq s), hpol s⟩⟩
  have h6 : Function.Periodic (fun s => φ s - (BraidGroup.exponentSum n σ).toAdd * s)
      (2 * Real.pi) := fun s => by linarith [hφp s]
  have h7 : φ (s + j * (2 * Real.pi)) -
      (BraidGroup.exponentSum n σ).toAdd * (s + j * (2 * Real.pi)) =
        φ s - (BraidGroup.exponentSum n σ).toAdd * s := h6.int_mul j s
  push_cast
  linarith

/-- **The angle of the covectors of a thin knot.**  Once about the knot it goes back by one turn;
once along the knot it grows by one turn for each letter of the braid, with signs. -/
theorem exists_covectorAngle (h : ConfHomotopic ρ r z r' z') {w : List (Fin (n - 1) × Bool)}
    {e : Fin n ≃ Fin n} (hw : ReadsOn r' z' w e 0 (2 * Real.pi)) (hρ : ∀ i j, ρ.SameCycle i j)
    {ε : ℝ} (hε : 0 < ε) {K : SpaceKnot} {i₀ : Fin n} (hK : ∀ a, K 0 a = point r z ε i₀ (n * a))
    {N : ℝ → Space} (hN : IsSeifertNormal K N) :
    ∃ Θ : (Fin 3 → ℝ) → ℝ, Continuous Θ ∧
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K N (v 0) (v 1)).2) ∧
      ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi *
        ((BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))).toAdd * A 0 - A 1) := by
  -- the knot with the vertical field is the closure of the braid
  have hc := confHomotopic_shrink h.symm.isConfLoop_right hε
  have hK' : ∀ (c : Fin 1) t, K c t = cyl (1 + ε * r i₀ (Function.minimalPeriod ρ i₀ * t),
      ε * z i₀ (Function.minimalPeriod ρ i₀ * t)) (Function.minimalPeriod ρ i₀ * t) := fun c t => by
    rw [Subsingleton.elim c 0, minimalPeriod_eq_of_forall_sameCycle hρ]
    exact hK t
  have hbr : IsBraided K := isBraided_of_confLoop hc.symm.isConfLoop_right (fun _ => i₀) K hK'
  have hcl := isBlackboardClosure_upright (hc.trans h) hw (fun _ : Fin 1 => i₀)
    (fun k => ⟨0, hρ i₀ k, fun _ _ => Subsingleton.elim _ _⟩) K hbr hK'
  -- the two normal fields in the planes across the circle
  set M : ℝ → Space := fun s => cross (unitTangent K s) (N s) with hM
  have hdp : Function.Periodic (deriv (K 0)) (2 * Real.pi) := hN.framed.periodic_deriv_toFun 0
  have hMp : Function.Periodic M (2 * Real.pi) := fun s => by
    simp only [hM, cross_unitTangent, hN.periodic s, hdp s]
  have hMc : Continuous M := by
    simp only [hM, cross_unitTangent]
    exact (Knot.contDiff_normalQuarter (m := ∞) (hN.framed.contDiff_deriv_toFun 0) hN.contDiff
      (K.deriv_ne_zero 0)).continuous
  have hNc := hN.contDiff.continuous
  have hdet : ∀ s, ⟪cyl (1, 0) (n * s), N s⟫ * M s 2 < ⟪cyl (1, 0) (n * s), M s⟫ * N s 2 :=
    fun s => by
      refine inner_mul_lt hN hbr (hc.symm.isConfLoop_right.pos i₀ (n * s)) ?_ ?_
      all_goals
        rw [hK]
        simp [point, cyl]
  obtain ⟨φ, hφ, hφp, hpol⟩ := exists_turn hN hcl fun s => by
    by_contra h0
    have h1 : N s 2 = 0 := by nlinarith [sq_nonneg (N s 2), sq_nonneg (M s 2)]
    have h2 : M s 2 = 0 := by nlinarith [sq_nonneg (N s 2), sq_nonneg (M s 2)]
    simpa [h1, h2] using hdet s
  generalize (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))).toAdd = k at hφp ⊢
  -- an explicit angle
  have hexp (x : ℝ) (j : ℤ) : Complex.exp ((x + j * (2 * Real.pi) : ℝ) * Complex.I) =
      Complex.exp (x * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨j, by push_cast; ring⟩
  have hcj (s : ℝ) (j : ℤ) : cyl (1, 0) (n * (s + j * (2 * Real.pi))) = cyl (1, 0) (n * s) := by
    rw [mul_add, ← mul_assoc]
    exact_mod_cast cyl_add_int_mul_two_pi (1, 0) (n * s) (n * j)
  have hcc : Continuous fun s : ℝ => cyl (1, 0) (n * s) :=
    (contDiff_cyl contDiff_const (contDiff_const.mul contDiff_id)).continuous
  set α : ℝ → ℂ := fun s => (⟪cyl (1, 0) (n * s), N s⟫ - M s 2 : ℝ) +
    (⟪cyl (1, 0) (n * s), M s⟫ + N s 2 : ℝ) * Complex.I with hα
  set β : ℝ → ℂ := fun s => (⟪cyl (1, 0) (n * s), N s⟫ + M s 2 : ℝ) +
    (N s 2 - ⟪cyl (1, 0) (n * s), M s⟫ : ℝ) * Complex.I with hβ
  have hαc : Continuous α := by fun_prop
  have hβc : Continuous β := by fun_prop
  have hlt : ∀ s, ‖β s‖ < ‖α s‖ := fun s => by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
    linarith [hdet s]
  have h0 : ∀ s, α s ≠ 0 := fun s => norm_pos_iff.1 ((norm_nonneg _).trans_lt (hlt s))
  have h1 : ∀ s (x : ℝ), 1 + β s / α s * Complex.exp (x * Complex.I) ∈ Complex.slitPlane :=
    fun s x => Complex.mem_slitPlane_of_norm_lt_one (by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div]
      exact (div_lt_one ((norm_nonneg _).trans_lt (hlt s))).2 (hlt s))
  have h2 : ∀ s, α s * Complex.exp ((-φ s : ℝ) * Complex.I) ∈ Complex.slitPlane := fun s => by
    refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
    obtain ⟨R, h5, h3, h4⟩ := hpol s
    have h6 := hdet s
    have h7 : R = Real.cos (φ s) * N s 2 + Real.sin (φ s) * M s 2 := by
      rw [h3]
      linear_combination -R * Real.cos_sq_add_sin_sq (φ s) - Real.sin (φ s) * h4
    have h8 : ⟪cyl (1, 0) (n * s), N s⟫ * Real.sin (φ s) <
        ⟪cyl (1, 0) (n * s), M s⟫ * Real.cos (φ s) := by
      rw [h3, h4] at h6
      exact lt_of_mul_lt_mul_left (by linarith) h5.le
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg]
    simp [hα]
    linarith
  refine ⟨fun v => φ (v 0) - v 1 + (Complex.log (α (v 0) * Complex.exp ((-φ (v 0) : ℝ) *
    Complex.I))).im + (Complex.log (1 + β (v 0) / α (v 0) * Complex.exp ((2 * v 1 : ℝ) *
    Complex.I))).im, ?_, fun v => ?_, fun v A => ?_⟩
  · refine ((by fun_prop : Continuous fun v : Fin 3 → ℝ => φ (v 0) - v 1).add
      (Complex.continuous_im.comp (.clog (by fun_prop) fun v => h2 _))).add
      (Complex.continuous_im.comp (.clog ?_ fun v => h1 _ _))
    exact continuous_const.add (((hβc.comp (continuous_apply 0)).div (hαc.comp (continuous_apply 0))
      fun v => h0 _).mul (by fun_prop))
  · obtain ⟨R, hR, h3⟩ := ((show HasArg (Complex.exp ((φ (v 0) - v 1 : ℝ) * Complex.I))
      (φ (v 0) - v 1) from ⟨1, one_pos, by simp⟩).mul
      (.arg (Complex.slitPlane_ne_zero (h2 (v 0))))).mul
      (.arg (Complex.slitPlane_ne_zero (h1 (v 0) (2 * v 1))))
    have e1 : Complex.exp ((φ (v 0) - v 1 : ℝ) * Complex.I) *
        Complex.exp ((-φ (v 0) : ℝ) * Complex.I) = Complex.exp ((-v 1 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : Complex.exp ((-v 1 : ℝ) * Complex.I) * Complex.exp ((2 * v 1 : ℝ) * Complex.I) =
        Complex.exp ((v 1 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [Complex.log_im]
    generalize φ (v 0) - v 1 + Complex.arg (α (v 0) * Complex.exp ((-φ (v 0) : ℝ) * Complex.I)) +
      Complex.arg (1 + β (v 0) / α (v 0) * Complex.exp ((2 * v 1 : ℝ) * Complex.I)) = t at h3 ⊢
    have h4 : α (v 0) * Complex.exp ((-v 1 : ℝ) * Complex.I) +
        β (v 0) * Complex.exp ((v 1 : ℝ) * Complex.I) = R * Complex.exp (t * Complex.I) := by
      rw [← h3, ← e2, ← e1]
      field_simp [h0 (v 0)]
    refine ⟨R / 2, half_pos hR, ?_, ?_⟩
    · have h5 := congrArg Complex.re h4
      simp only [hα, hβ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg] at h5
      have h6 : ⟪cyl (1, 0) (n * v 0), (torusPoint K N (v 0) (v 1)).2⟫ =
          Real.cos (v 1) * ⟪cyl (1, 0) (n * v 0), N (v 0)⟫ +
            Real.sin (v 1) * ⟪cyl (1, 0) (n * v 0), M (v 0)⟫ := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
        rfl
      linarith
    · have h5 := congrArg Complex.im h4
      simp only [hα, hβ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg, Real.sin_neg] at h5
      have h6 : (torusPoint K N (v 0) (v 1)).2 2 =
          Real.cos (v 1) * N (v 0) 2 + Real.sin (v 1) * M (v 0) 2 := rfl
      linarith
  · have e0 : (v + turns A) 0 = v 0 + A 0 * (2 * Real.pi) := by
      simp only [Pi.add_apply, turns]
      ring
    have e1 : (v + turns A) 1 = v 1 + A 1 * (2 * Real.pi) := by
      simp only [Pi.add_apply, turns]
      ring
    have e2 : ∀ j : ℤ, α (v 0 + j * (2 * Real.pi)) = α (v 0) := fun j => by
      simp only [hα, hcj, hN.periodic.int_mul j (v 0), hMp.int_mul j (v 0)]
    have e3 : ∀ j : ℤ, β (v 0 + j * (2 * Real.pi)) = β (v 0) := fun j => by
      simp only [hβ, hcj, hN.periodic.int_mul j (v 0), hMp.int_mul j (v 0)]
    have e4 : Complex.exp ((-(φ (v 0) + (k * A 0 : ℤ) * (2 * Real.pi)) : ℝ) * Complex.I) =
        Complex.exp ((-φ (v 0) : ℝ) * Complex.I) := by
      rw [← hexp (-φ (v 0)) (-(k * A 0))]
      congr 2
      push_cast
      ring
    have e5 : Complex.exp ((2 * (v 1 + A 1 * (2 * Real.pi)) : ℝ) * Complex.I) =
        Complex.exp ((2 * v 1 : ℝ) * Complex.I) := by
      rw [← hexp (2 * v 1) (2 * A 1)]
      congr 2
      push_cast
      ring
    simp only [e0, e1, e2, e3, hφp, e4, e5]
    push_cast
    ring

end KnotContact.Thin

end
