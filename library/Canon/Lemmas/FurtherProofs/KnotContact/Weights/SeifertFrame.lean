/-
The Seifert frame of a knot is the nontrivial loop of rotations.
-/
import Canon.Lemmas.Braid.BlackboardClosure
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.UprightTwist
import Canon.Lemmas.Burau.StateSum
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.OddFrame
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.TorusFrame

/-!
# The parity of the Seifert framing

The normal field of a knot with self-linking number zero and the tangent of the knot make a closed
loop of frames that the unit quaternions do not close.  As a framed knot, the knot is the closure of
a braid with the vertical field.  The exponent sum of the braid is the self-linking number, so it is
zero, and as the permutation of the strands is one cycle, the number of strands is odd.  This is the
number of turns of the tangent about the vertical field.

## Main results

* `KnotContact.isOddFrame_of_isClosedBraid`: the frames of a closed braid.
* `KnotContact.IsSeifertNormal.isOddFrame`: the frames of a Seifert normal field.
* `KnotContact.IsSeifertNormal.exists_isTorusFrame`: the frames over the conormal torus.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace Quaternion ContDiff
open Set Metric Quaternion Braid

/-- The velocity of a knot is periodic. -/
theorem periodic_velocity (K : SpaceKnot) :
    Function.Periodic (deriv (K 0)) (2 * Real.pi) := fun x => by
  rw [← deriv_comp_add_const (K 0) (2 * Real.pi) x]
  exact congrArg (deriv · x) (funext (K.periodic 0))

/-- **The frames of a closed braid** on an odd number of strands with the vertical field. -/
theorem isOddFrame_of_isClosedBraid {n : ℕ} {w : List (Fin (n - 1) × Bool)} {C : SpaceKnot}
    (hC : IsClosedBraid w C) (hn : Odd n) :
    IsOddFrame (fun _ => EuclideanSpace.single 2 1) (deriv (C 0)) := by
  obtain ⟨f, hf, hCt⟩ := id hC
  have hcyc : ∀ i j, (strandPerm w).SameCycle i j := fun i j => by
    obtain ⟨c, hc, -⟩ := hf i
    obtain ⟨c', hc', -⟩ := hf j
    rw [Subsingleton.elim c' c] at hc'
    exact hc.symm.trans hc'
  -- seen from above the velocity has a positive part in the direction of the angle
  have hpos : ∀ s : ℝ,
      0 < Real.cos (n * s) * deriv (C 0) s 1 - Real.sin (n * s) * deriv (C 0) s 0 := fun s => by
    have h1 := hC.isBraided 0 s
    have h2 := ClosedBraid.one_le_strandPos_fst w (f 0) (n * s)
    have h3 := hCt 0 s
    rw [minimalPeriod_eq_of_forall_sameCycle hcyc] at h3
    have h4 : C 0 s 0 = (ClosedBraid.strandPos w (f 0) (n * s)).1 * Real.cos (n * s) := by
      rw [h3]
      rfl
    have h5 : C 0 s 1 = (ClosedBraid.strandPos w (f 0) (n * s)).1 * Real.sin (n * s) := by
      rw [h3]
      rfl
    rw [h4, h5, mul_assoc, mul_assoc, ← mul_sub] at h1
    exact pos_of_mul_pos_right h1 (by linarith)
  let t : ℝ × ℝ → Space := fun a => (1 - Real.smoothTransition a.1) •
    !₂[-Real.sin (n * a.2), Real.cos (n * a.2), 0] + Real.smoothTransition a.1 • deriv (C 0) a.2
  have ht : ∀ a, 0 < (!₂[Real.cos (n * a.2), Real.sin (n * a.2), 0] : Space) 0 * t a 1 -
      (!₂[Real.cos (n * a.2), Real.sin (n * a.2), 0] : Space) 1 * t a 0 := fun a => by
    have h1 := Real.smoothTransition.nonneg a.1
    have h2 := Real.smoothTransition.le_one a.1
    have h3 := Real.sin_sq_add_cos_sq (n * a.2)
    have h4 : Real.cos (n * a.2) * t a 1 - Real.sin (n * a.2) * t a 0 =
        (1 - Real.smoothTransition a.1) + Real.smoothTransition a.1 *
          (Real.cos (n * a.2) * deriv (C 0) a.2 1 - Real.sin (n * a.2) * deriv (C 0) a.2 0) := by
      simp only [t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 - Real.smoothTransition a.1) * h3
    refine lt_of_lt_of_eq ?_ h4.symm
    rcases h1.eq_or_lt with h5 | h5
    · rw [← h5]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h2) (mul_pos h5 (hpos a.2))
  have key := IsOddFrame.of_homotopy (v := fun _ => EuclideanSpace.single 2 1) (t := t)
    continuous_const ?_ (fun _ _ => rfl) (fun u s => ?_) (fun a h => ?_)
    (fun a => single_ne_smul_of_pos (ht a)) ?_
  · simpa [t] using key
  · have h1 : Continuous fun a : ℝ × ℝ =>
        (!₂[-Real.sin (n * a.2), Real.cos (n * a.2), 0] : Space) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)
    have h2 : Continuous fun a : ℝ × ℝ => Real.smoothTransition a.1 :=
      Real.smoothTransition.continuous.comp continuous_fst
    exact ((continuous_const.sub h2).smul h1).add
      (h2.smul (((C.contDiff 0).continuous_deriv (by simp)).comp continuous_snd))
  · have h1 : (n : ℝ) * (s + 2 * Real.pi) = n * s + n * (2 * Real.pi) := by ring
    simp only [t, periodic_velocity C s, h1, Real.sin_add_nat_mul_two_pi,
      Real.cos_add_nat_mul_two_pi]
  · have := ht a
    rw [h] at this
    simp at this
  · simpa [t] using isOddFrame_turn hn

/-- **The frames of a Seifert normal field are odd.** -/
theorem IsSeifertNormal.isOddFrame {K : SpaceKnot} {N : ℝ → Space} (hN : IsSeifertNormal K N) :
    IsOddFrame N (deriv (K 0)) := by
  have hnt : ∀ s, ∀ c : ℝ, N s ≠ c • deriv (K 0) s := fun s c h => by
    have h1 : ⟪N s, c • deriv (K 0) s⟫ = 0 := by
      rw [real_inner_smul_right, hN.inner_deriv, mul_zero]
    rw [← h, real_inner_self_eq_norm_sq, hN.norm_eq_one] at h1
    norm_num at h1
  let L : Knot.FramedLink Space 1 :=
    { toLink := K
      framing := fun _ => N
      contDiff_framing' := fun _ => hN.contDiff
      periodic_framing' := fun _ => hN.periodic
      not_tangent' := fun i s c => by
        rw [Subsingleton.elim i 0]
        exact hnt s c }
  -- the framed knot is a closed braid with the vertical field
  obtain ⟨L₁, h01, hbr⟩ := L.toLink.exists_isotopic_braided
  obtain ⟨K₁, rfl, hiso₁⟩ := L.exists_isotopic_of_link_isotopic h01
  have hbr₁ : IsBraided K₁.toLink := hbr
  obtain ⟨k, hk⟩ := K₁.exists_isotopic_twist (upright K₁.toLink hbr₁) fun _ _ => rfl
  obtain ⟨K₂, h₂, hiso₂⟩ := hbr₁.exists_upright_isotopic_twist k
  obtain ⟨n, w, C, hC, hw, hiso₃⟩ := h₂.exists_isClosedBraid_upright_isotopic
  have hiso : (upright C hC).IsotopicB L :=
    (hiso₁.trans (hk.trans (hiso₂.symm.trans hiso₃))).symm
  have hβ : IsBlackboardClosure (BraidGroup.mk n (FreeGroup.mk w)) L :=
    ⟨w, upright C hC, rfl, hw, isBlackboard_upright C hC, hiso⟩
  -- its exponent sum is zero, so the number of strands is odd
  have hexp : ColoredJones.wordExponent w = 0 := by
    obtain ⟨ε₁, hε₁, h1⟩ := hβ.exists_pos_linkingIntegral_pushoff_eq_exponentSum
    obtain ⟨ε₀, hε₀, h0⟩ := hN.lk_eq_zero
    have h2 : 0 < min ε₁ (ε₀ / 2) := lt_min hε₁ (half_pos hε₀)
    have h3 := h0 _ ⟨h2, (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩
    have h4 : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [Knot.lk, Knot.integral_det_eq_linkingIntegral] at h3
    have h5 : Knot.linkingIntegral (K 0) (fun s => K 0 s + min ε₁ (ε₀ / 2) • N s) = _ :=
      h1 _ h2 (min_le_left _ _)
    rwa [h5, mul_div_cancel_left₀ _ h4, round_intCast,
      Burau.toAdd_exponentSum_mk_eq_wordExponent] at h3
  have hodd : Odd n := by
    obtain ⟨h1, h2⟩ := ColoredJones.isCycleOn_of_isClosure w K hβ.isClosure
    have h3 := ColoredJones.even_of_isCycleOn h1 w h2
    rw [hexp, sub_zero] at h3
    have h4 : Odd (n : ℤ) := by simpa using h3.add_odd odd_one
    exact_mod_cast h4
  obtain ⟨G, hG, hGf, hG0, hG1⟩ := hiso
  have key := IsOddFrame.of_homotopy (v := fun a => (G a.1).framing 0 a.2)
    (t := fun a => deriv ((G a.1).toFun 0) a.2) (hGf 0).continuous ?_
    (fun u s => (G u).periodic_framing' 0 s) (fun u s => periodic_velocity (G u).toLink s)
    (fun a => (G a.1).toLink.deriv_ne_zero 0 a.2) (fun a c => (G a.1).not_tangent' 0 a.2 c) ?_
  · simpa [hG1] using key
  · have h1 : (fun a : ℝ × ℝ => deriv ((G a.1).toFun 0) a.2) = fun a : ℝ × ℝ =>
        fderiv ℝ (fun p : ℝ × ℝ => (G p.1).toFun 0 p.2) a (0, 1) := funext fun a => by
      have h2 := ((hG 0).differentiable (by simp) a).hasFDerivAt.comp_hasDerivAt a.2
        ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2))
      exact h2.deriv
    rw [h1]
    exact ((hG 0).continuous_fderiv (by simp)).clm_apply continuous_const
  · simpa [hG0] using isOddFrame_of_isClosedBraid hw hodd

/-- **The parity of the Seifert framing.**  The covector and the tangent of the knot lift to the
unit quaternions by a map that changes its sign along both periods. -/
theorem IsSeifertNormal.exists_isTorusFrame {K : SpaceKnot} {N : ℝ → Space}
    (hN : IsSeifertNormal K N) : ∃ R, IsTorusFrame K N R := by
  obtain ⟨R, hR, hRF, hRs⟩ := hN.isOddFrame
  -- the quaternion that exchanges the two vectors of a frame
  obtain ⟨w, hw⟩ := exists_adPair_eq (r := (adPair 1).swap) ⟨(adPair_mem 1).2.1, (adPair_mem 1).1,
    neg_eq_iff_eq_neg.1 (adPair_mem 1).2.2.symm⟩
  have hswap : ∀ q, adPair (q * w) = (adPair q).swap := fun q => by
    rw [adPair_mul, hw, ← mul_one q, adPair_mul, mul_one]
    rfl
  have ho : ∀ s, ⟪unitTangent K s, N s⟫ = 0 := fun s => by
    rw [unitTangent, real_inner_smul_left, real_inner_comm, hN.inner_deriv, mul_zero]
  refine ⟨fun a => R a.1 * w * halfTurn a.2 * w, ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · exact (((hR.comp continuous_fst).mul continuous_const).mul
      (continuous_halfTurn.comp continuous_snd)).mul continuous_const
  · rw [hswap, adPair_mul_halfTurn, hswap, hRF, framePair_eq (hN.norm_eq_one _)
      (hN.inner_deriv _) (K.deriv_ne_zero 0 _), torusPoint, imQuat_turn (ho _)]
    rfl
  · refine Subtype.ext ?_
    simp only [hRs]
    show -(R a.1 : ℍ[ℝ]) * w * halfTurn a.2 * w = -((R a.1 : ℍ[ℝ]) * w * halfTurn a.2 * w)
    simp only [neg_mul]
  · have h1 : halfTurn (a.2 + 2 * Real.pi) = -halfTurn a.2 := by
      simpa using halfTurn_add_odd a.2 0
    refine Subtype.ext ?_
    simp only [h1]
    show (R a.1 : ℍ[ℝ]) * w * -halfTurn a.2 * w = -((R a.1 : ℍ[ℝ]) * w * halfTurn a.2 * w)
    simp only [mul_neg, neg_mul]

end KnotContact
