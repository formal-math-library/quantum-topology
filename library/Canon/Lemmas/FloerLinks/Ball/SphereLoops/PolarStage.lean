/-
The stage that pushes an arc through the pole into the fixed great circle of the turns.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PlanarStages

/-!
# The polar stage

An arc whose last coordinate and height run along a half circle is pushed into the great circle
that the turns fix, while a point leaves the pole to the opposite side of the arc.  The arc is
then at rest and the turned point runs round its point at the pole.

## Main results

* `FloerLinks.SphereLoops.IsPlanarArc.exists_polarStage`: the family.
-/

open scoped Manifold ContDiff Topology Real
open Knot Metric Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {i : Fin n} {a b : ℝ} {K : Link (𝓡 3) S₃ n} {ξ : ℝ → ℝ} {s δ : ℝ} {γ : ℝ → ℝ}

/-- **The polar stage.** -/
theorem IsPlanarArc.exists_polarStage (h : IsPlanarArc K i a b ξ s)
    (g : IsFallenAngle K i a b s δ γ) :
    ∃ V : ℝ × ℝ → Link (𝓡 3) S₃ n, Link.IsLinkFamily V ∧
      (∀ p j θ, OffArc i a b j θ → V p j θ = K j θ) ∧
      (∀ u, ∀ θ ∈ Icc a b, (V (0, u) i θ : E₄) =
        ‖turnedVec u (expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ)) (Real.cos (γ θ))‖⁻¹ •
          turnedVec u (expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ)) (Real.cos (γ θ))) ∧
      (∀ x, V (x, 1) = V (x, 0)) ∧ (∀ u, V (1, u) = V (1, 0)) ∧
      (∀ p j t, (V p j t : E₄) ≠
        ‖turnedVec p.2 (-(Real.smoothTransition p.1 * expNegInvGlue 1)) 0 1‖⁻¹ •
          turnedVec p.2 (-(Real.smoothTransition p.1 * expNegInvGlue 1)) 0 1) ∧
      (∀ j t, 0 < (V (1, 0) j t : E₄) 3 →
        (V (1, 0) j t : E₄) 0 = 0 ∧ (V (1, 0) j t : E₄) 1 = 0) ∧
      ∃ θm ∈ Ioo a b, V (1, 0) i θm = Lasagna.Pole.pole := by
  set W : Set ℝ := Ioo (a - δ) (b + δ)
  have hIW : ∀ θ ∈ Icc a b, θ ∈ W := fun θ hθ =>
    ⟨sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos hθ.1 g.pos), lt_add_of_le_of_pos hθ.2 g.pos⟩
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  set η : ℝ → ℝ := fun θ => s * (K i θ : E₄) 2
  set k3 : ℝ → ℝ := fun θ => (K i θ : E₄) 3
  set μ : ℝ → ℝ := fun θ => ‖(⟨k3 θ, η θ⟩ : ℂ)‖
  have hne : ∀ θ ∈ W, (⟨k3 θ, η θ⟩ : ℂ) ≠ 0 := fun θ hθ z => by
    by_cases hi : θ ∈ Ioo a b
    exacts [(h.pos θ hi).2.ne' (congrArg Complex.re z),
      (g.out θ hθ hi).2 (congrArg Complex.im z)]
  have hμ : ∀ θ ∈ W, 0 < μ θ := fun θ hθ => norm_pos_iff.2 (hne θ hθ)
  have hμs : ContDiffOn ℝ ∞ μ W :=
    ((Complex.equivRealProdCLM.symm.contDiff).comp_contDiffOn
      ((contDiff_euclidean.1 hX 3).contDiffOn.prodMk
        (contDiff_const.mul (contDiff_euclidean.1 hX 2)).contDiffOn)).norm ℝ hne
  have hS : ContDiffOn ℝ ∞ (fun θ => Real.sin (γ θ)) W :=
    Real.contDiff_sin.comp_contDiffOn g.smooth
  have hC : ContDiffOn ℝ ∞ (fun θ => Real.cos (γ θ)) W :=
    Real.contDiff_cos.comp_contDiffOn g.smooth
  set σ : ℝ → ℝ := Real.smoothTransition
  set c := expNegInvGlue 1 with hcdef
  have hc : 0 < c := expNegInvGlue.pos_of_pos one_pos
  have hCpos : ∀ θ ∈ Ioo a b, 0 < Real.cos (γ θ) := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo (g.mem_Ioo hθ)
  have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ W) W := fun z hz => hz.2
  have hμ2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => μ z.2) (univ ×ˢ W) :=
    hμs.comp contDiff_snd.contDiffOn hsnd
  have hσs : ContDiff ℝ ∞ fun z : ℝ × ℝ => 1 - σ z.1 :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
  obtain ⟨V, hV, hVoff, hVarc⟩ := h.exists_motion g.pos g.window
    (R := fun x θ => (1 - σ x) * (μ θ * expNegInvGlue (Real.cos (γ θ))))
    (Z := fun _ θ => μ θ * (s * Real.sin (γ θ))) (W := fun _ θ => μ θ * Real.cos (γ θ))
    (hσs.contDiffOn.mul (hμ2.mul ((expNegInvGlue.contDiff.comp_contDiffOn hC).comp
      contDiff_snd.contDiffOn hsnd)))
    (hμ2.mul (contDiffOn_const.mul (hS.comp contDiff_snd.contDiffOn hsnd)))
    (hμ2.mul (hC.comp contDiff_snd.contDiffOn hsnd))
    (fun x θ hθ hn => by
      obtain ⟨e3, e2, -, hcn, -⟩ := h.out_trig g hθ hn
      refine ⟨by rw [expNegInvGlue.zero_of_nonpos hcn, mul_zero, mul_zero], ?_, e3⟩
      rw [show μ θ * (s * Real.sin (γ θ)) = s * (μ θ * Real.sin (γ θ)) from mul_left_comm _ _ _,
        show μ θ * Real.sin (γ θ) = s * (K i θ : E₄) 2 from e2, ← mul_assoc, h.sign_sq, one_mul])
    (fun x θ hθ => mul_pos (hμ θ (hIW θ (Ioo_subset_Icc_self hθ))) (hCpos θ hθ))
    (fun x θ hθ φ hφ d hd _ eZ eW => by
      have hμθ := hμ θ (hIW θ (Ioo_subset_Icc_self hθ))
      have hμφ := hμ φ (hIW φ (Ioo_subset_Icc_self hφ))
      have eS : μ θ * Real.sin (γ θ) = d * μ φ * Real.sin (γ φ) := by
        linear_combination s * eZ -
          (μ θ * Real.sin (γ θ) - d * μ φ * Real.sin (γ φ)) * h.sign_sq
      have em : μ θ = d * μ φ := by
        refine (pow_left_inj₀ hμθ.le (by positivity) two_ne_zero).1 ?_
        linear_combination (μ θ * Real.sin (γ θ) + d * μ φ * Real.sin (γ φ)) * eS +
          (μ θ * Real.cos (γ θ) + d * μ φ * Real.cos (γ φ)) * eW -
          μ θ ^ 2 * Real.sin_sq_add_cos_sq (γ θ) +
          (d * μ φ) ^ 2 * Real.sin_sq_add_cos_sq (γ φ)
      rw [← em] at eS
      exact g.strictAntiOn.injOn (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hφ)
        (Real.injOn_sin (Ioo_subset_Icc_self (g.mem_Ioo hθ))
          (Ioo_subset_Icc_self (g.mem_Ioo hφ)) (mul_left_cancel₀ hμθ.ne' eS)))
    (fun x θ hθ A B _ eZ eW => by
      have hW' := hIW θ (Ioo_subset_Icc_self hθ)
      have dγ := ((g.smooth.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hW')).hasDerivAt
      have dm := ((hμs.differentiableOn (by simp)).differentiableAt
        (isOpen_Ioo.mem_nhds hW')).hasDerivAt
      rw [(dm.fun_mul (dγ.sin.const_mul s)).deriv] at eZ
      rw [(dm.fun_mul dγ.cos).deriv] at eW
      have eB : B * μ θ * deriv γ θ = 0 := by
        linear_combination s * Real.cos (γ θ) * eZ - Real.sin (γ θ) * eW -
          Real.cos (γ θ) * (A * (μ θ * Real.sin (γ θ)) + B * (deriv μ θ * Real.sin (γ θ) +
            μ θ * (Real.cos (γ θ) * deriv γ θ))) * h.sign_sq -
          B * μ θ * deriv γ θ * Real.sin_sq_add_cos_sq (γ θ)
      rcases mul_eq_zero.1 eB with e | e
      · exact (mul_eq_zero.1 e).resolve_right (hμ θ hW').ne'
      · exact absurd e (g.falls θ (Ioo_subset_Icc_self hθ)).ne)
  have hT : ∀ x u, ∀ θ ∈ Icc a b, (V (x, u) i θ : E₄) =
      ‖turnedVec u ((1 - σ x) * expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ))
          (Real.cos (γ θ))‖⁻¹ •
        turnedVec u ((1 - σ x) * expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ))
          (Real.cos (γ θ)) := fun x u θ hθ => by
    have e := hVarc (x, u) θ hθ
    simp only at e
    rw [e, ← inv_norm_smul_smul (hμ θ (hIW θ hθ)) (turnedVec u
      ((1 - σ x) * expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ)) (Real.cos (γ θ))),
      smul_turnedVec (μ θ), mul_left_comm (μ θ) (1 - σ x)]
  have hrest1 : ∀ u, ∀ θ ∈ Icc a b, (V (1, u) i θ : E₄) = (V (1, 0) i θ : E₄) := fun u θ hθ => by
    rw [hT 1 u θ hθ, hT 1 0 θ hθ]
    simp only [σ, Real.smoothTransition.one, sub_self, zero_mul, turnedVec_zero_radius u 0]
  have hTne : ∀ x u θ, turnedVec u ((1 - σ x) * expNegInvGlue (Real.cos (γ θ)))
      (s * Real.sin (γ θ)) (Real.cos (γ θ)) ≠ 0 := fun x u θ z => by
    have h2 := congrArg (fun v : E₄ => v 2) z
    have h3 := congrArg (fun v : E₄ => v 3) z
    simp at h2 h3
    rcases h2 with h2 | h2
    · rcases h.sign with h' | h' <;> rw [h'] at h2 <;> norm_num at h2
    · have := Real.sin_sq_add_cos_sq (γ θ)
      rw [h2, h3] at this
      norm_num at this
  refine ⟨V, hV, hVoff, fun u θ hθ => ?_, fun x => ?_, fun u => ?_, fun p j t e => ?_,
    fun j t hpos => ?_, ?_⟩
  · rw [hT 0 u θ hθ]
    simp only [σ, Real.smoothTransition.zero, sub_zero, one_mul]
  · refine eq_of_arc (i := i) (a := a) (b := b)
      (fun j t ht => by rw [hVoff _ j t ht, hVoff _ j t ht]) fun t ht => Subtype.ext ?_
    rw [hT x 1 t ht, hT x 0 t ht, turnedVec_one]
  · exact eq_of_arc (i := i) (a := a) (b := b)
      (fun j t ht => by rw [hVoff _ j t ht, hVoff _ j t ht]) fun t ht => Subtype.ext (hrest1 u t ht)
  · -- the moving point is missed
    set v := turnedVec p.2 (-(Real.smoothTransition p.1 * c)) 0 1
    have hv : v ≠ 0 := fun z => one_ne_zero (congrArg (fun w : E₄ => w 3) z : (1 : ℝ) = 0)
    obtain ⟨t', ht, ho | ⟨rfl, hI⟩⟩ := exists_arc_or_offArc i a b j t
    · rw [ht, hVoff p j t' ho] at e
      have h3 := h.rest j t' ho
      rw [e, PiLp.smul_apply, smul_eq_mul] at h3
      have : v 3 = 1 := rfl
      rw [this, mul_one] at h3
      exact (inv_pos.2 (norm_pos_iff.2 hv)).not_ge h3
    · rw [ht, hT p.1 p.2 t' (Ioo_subset_Icc_self hI)] at e
      set T := turnedVec p.2 ((1 - σ p.1) * expNegInvGlue (Real.cos (γ t'))) (s * Real.sin (γ t'))
        (Real.cos (γ t'))
      set d := ‖T‖ * ‖v‖⁻¹
      have hd : T = d • v := by
        have hTn : ‖T‖ ≠ 0 := (norm_pos_iff.2 (hTne p.1 p.2 t')).ne'
        have := congrArg (‖T‖ • ·) e
        simpa [smul_smul, mul_inv_cancel₀ hTn, d] using this
      have c0 := congrArg (fun w : E₄ => w 0) hd
      have c1 := congrArg (fun w : E₄ => w 1) hd
      have c2 := congrArg (fun w : E₄ => w 2) hd
      have c3 := congrArg (fun w : E₄ => w 3) hd
      simp [T, v] at c0 c1 c2 c3
      have hsin : Real.sin (γ t') = 0 := by
        rcases c2 with h' | h'
        · rcases h.sign with e' | e' <;> rw [e'] at h' <;> norm_num at h'
        · exact h'
      have hcos : Real.cos (γ t') = 1 := by
        have := Real.sin_sq_add_cos_sq (γ t')
        rw [hsin] at this
        nlinarith [hCpos t' hI]
      rw [hcos] at c3
      rw [hcos, ← hcdef, ← c3] at c0 c1
      have : c * 1 = 0 := by
        rw [← Real.sin_sq_add_cos_sq (2 * π * p.2)]
        linear_combination Real.cos (2 * π * p.2) * c0 + Real.sin (2 * π * p.2) * c1
      exact hc.ne' (by linarith)
  · obtain ⟨t', ht, ho | ⟨rfl, hI⟩⟩ := exists_arc_or_offArc i a b j t
    · rw [ht, hVoff _ j t' ho] at hpos
      exact absurd (h.rest j t' ho) hpos.not_ge
    · rw [ht, hT 1 0 t' (Ioo_subset_Icc_self hI)]
      simp [σ, Real.smoothTransition.one]
  · obtain ⟨θm, hm, e⟩ := intermediate_value_Ioo' h.lt.le
      (g.smooth.continuousOn.mono fun θ hθ => hIW θ hθ)
      (show (0 : ℝ) ∈ Ioo (γ b) (γ a) by
        rw [g.start, g.finish]; constructor <;> linarith [Real.pi_pos])
    refine ⟨θm, hm, Subtype.ext ?_⟩
    rw [hT 1 0 θm (Ioo_subset_Icc_self hm)]
    have hpv : turnedVec 0 0 0 1 = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
      ext m
      fin_cases m <;> simp
    simp [σ, Real.smoothTransition.one, e, hpv, Lasagna.Pole.pole]

end FloerLinks.SphereLoops

end
