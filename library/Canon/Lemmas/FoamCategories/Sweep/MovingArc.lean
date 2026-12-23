/-
An arc of a link outside the unit ball, replaced by a moving arc.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.ArcReplace
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation

/-!
# A moving arc outside the unit ball

An arc of a link runs outside the unit ball, and the rest of the link lies in the ball.  The arc is
replaced by a moving arc: the directions of its points are given, and their distances from the
origin follow from those of the resting arc.  The arc may run as far out as it likes, so the motion
is written in the coordinates of the sphere, where the point at infinity is a point like any other.

## Main results

* `FoamCat.SweepExists.exists_arcFamily`: the family of links.
-/

open Knot Metric Set Real FloerLinks.SphereLoops
open scoped Manifold ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FoamCat.SweepExists

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The vector of four-space with first coordinates `y` and last coordinate `w`. -/
def lift (y : E₃) (w : ℝ) : EuclideanSpace ℝ (Fin 4) := !₂[y 0, y 1, y 2, w]

/-- The vector of `stereoInv x` in these coordinates. -/
theorem stereoVec_eq_lift (x : E₃) : stereoVec x = lift ((2 : ℝ) • x) (‖x‖ ^ 2 - 1) := by
  simp [stereoVec, lift]

/-- Multiples of the vectors. -/
theorem lift_smul (c : ℝ) (y : E₃) (w : ℝ) : lift (c • y) (c * w) = c • lift y w := by
  ext k
  fin_cases k <;> simp [lift]

/-- Sums of the vectors. -/
theorem lift_add (y y' : E₃) (w w' : ℝ) : lift (y + y') (w + w') = lift y w + lift y' w' := by
  ext k
  fin_cases k <;> simp [lift]

/-- The vector determines its two parts. -/
theorem lift_inj {y y' : E₃} {w w' : ℝ} (h : lift y w = lift y' w') : y = y' ∧ w = w' := by
  have e := fun k => congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z k) h
  refine ⟨?_, by simpa [lift] using e 3⟩
  ext k
  fin_cases k
  exacts [by simpa [lift] using e 0, by simpa [lift] using e 1, by simpa [lift] using e 2]

/-- A point of space on the ray of the first coordinates. -/
theorem exists_pos_of_stereoInv {q y : E₃} {w : ℝ} (h0 : lift y w ≠ 0)
    (h : (stereoInv q : EuclideanSpace ℝ (Fin 4)) = ‖lift y w‖⁻¹ • lift y w) :
    ∃ l > 0, q = l • y ∧ ‖q‖ ^ 2 - 1 = 2 * l * w := by
  have hq := norm_pos_iff.2 (stereoVec_ne_zero q)
  have hT := norm_pos_iff.2 h0
  have h' : ‖stereoVec q‖⁻¹ • stereoVec q = ‖lift y w‖⁻¹ • lift y w := h
  obtain ⟨k, hk, e⟩ : ∃ k > 0, stereoVec q = k • lift y w :=
    ⟨‖stereoVec q‖ * ‖lift y w‖⁻¹, by positivity, by
      rw [mul_smul, ← h', smul_smul, mul_inv_cancel₀ hq.ne', one_smul]⟩
  rw [stereoVec_eq_lift, ← lift_smul] at e
  obtain ⟨e1, e2⟩ := lift_inj e
  refine ⟨k / 2, by positivity, ?_, by linarith⟩
  rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) q, e1, smul_smul]
  congr 1
  ring

/-- The vector vanishes with both parts only. -/
theorem lift_ne_zero_of_left {y : E₃} (h : y ≠ 0) (w : ℝ) : lift y w ≠ 0 := fun e =>
  h (lift_inj (e.trans (by simpa using (lift_smul 0 0 0).symm))).1

/-- The derivative of a moving vector. -/
theorem hasDerivAt_lift {y : ℝ → E₃} {w : ℝ → ℝ} {y' : E₃} {w' θ : ℝ} (hy : HasDerivAt y y' θ)
    (hw : HasDerivAt w w' θ) : HasDerivAt (fun s => lift (y s) (w s)) (lift y' w') θ := by
  have h := fun k => hasDerivAt_euclidean_iff.1 hy k
  refine hasDerivAt_euclidean_iff.2 fun k => ?_
  fin_cases k
  exacts [h 0, h 1, h 2, hw]

variable {n : ℕ} {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}

/-- **A moving arc outside the unit ball.**  The arc of a link outside the ball is replaced by
moving curves, given by their directions `y` and the heights of the arc. -/
theorem exists_arcFamily {a' b' : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b)
    (hper : b < a + 2 * π) (hout : ∀ θ ∈ Ioo a b, 1 < ‖L i θ‖)
    (hoff : ∀ j θ, OffArc i a b j θ → ‖L j θ‖ ≤ 1) {y : ℝ × ℝ → E₃} (hy : ContDiff ℝ ∞ y)
    (hy' : ∀ t θ, θ ∉ Icc a' b' → y (t, θ) = (2 : ℝ) • L i θ)
    (hne : ∀ t, ∀ θ ∈ Ioo a b, y (t, θ) ≠ 0)
    (hinj : ∀ t, ∀ θ ∈ Ioo a b, ∀ θ' ∈ Ioo a b,
      (‖L i θ'‖ ^ 2 - 1) • y (t, θ) = (‖L i θ‖ ^ 2 - 1) • y (t, θ') → θ = θ')
    (himm : ∀ t, ∀ θ ∈ Icc a' b', ∃ v : E₃, ⟪v, y (t, θ)⟫ * deriv (fun s => ‖L i s‖ ^ 2) θ ≠
      (‖L i θ‖ ^ 2 - 1) * ⟪v, deriv (fun s => y (t, s)) θ⟫) :
    ∃ Q : ℝ → Link (𝓡 3) E₃ n, Link.IsLinkFamily Q ∧
      (∀ t j θ, OffArc i a b j θ → Q t j θ = L j θ) ∧
      (∀ t, ∀ θ ∈ Ioo a b, ∃ l > 0, Q t i θ = l • y (t, θ) ∧
        ‖Q t i θ‖ ^ 2 - 1 = 2 * l * (‖L i θ‖ ^ 2 - 1)) ∧
      ∀ t, (∀ θ ∈ Ioo a b, y (t, θ) = (2 : ℝ) • L i θ) → Q t = L := by
  set w : ℝ → ℝ := fun θ => ‖L i θ‖ ^ 2 - 1 with hw
  have hws : ContDiff ℝ ∞ w := ((L.contDiff i).norm_sq ℝ).sub contDiff_const
  set T : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun z => lift (y z) (w z.2) with hT
  have hTs : ContDiff ℝ ∞ T := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hy
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hy
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hy
    · exact hws.comp contDiff_snd
  have hrest : ∀ t θ, θ ∉ Icc a' b' → T (t, θ) = stereoVec (L i θ) := fun t θ h => by
    rw [stereoVec_eq_lift, hT]
    show lift (y (t, θ)) (w θ) = _
    rw [hy' t θ h]
  have hT0 : ∀ t θ, T (t, θ) ≠ 0 := fun t θ => by
    by_cases h : θ ∈ Icc a' b'
    · exact lift_ne_zero_of_left (hne t θ ⟨ha.trans_le h.1, h.2.trans_lt hb⟩) _
    · rw [hrest t θ h]
      exact stereoVec_ne_zero _
  have himm' : ∀ t, ∀ θ ∈ Icc a b,
      LinearIndependent ℝ ![T (t, θ), deriv (fun s => T (t, s)) θ] := by
    intro t θ _
    have hyd : HasDerivAt (fun s => y (t, s)) (deriv (fun s => y (t, s)) θ) θ :=
      ((hy.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) θ).hasDerivAt
    have hxd : HasDerivAt (L i) (deriv (L i) θ) θ :=
      ((L.contDiff i).differentiable (by simp) θ).hasDerivAt
    have hwd : HasDerivAt w (deriv (fun s => ‖L i s‖ ^ 2) θ) θ :=
      ((((L.contDiff i).norm_sq ℝ).differentiable (by simp) θ).hasDerivAt).sub_const 1
    rw [LinearIndependent.pair_iff, (hasDerivAt_lift hyd hwd).deriv]
    intro α β e
    obtain ⟨e1, e2⟩ : α • y (t, θ) + β • deriv (fun s => y (t, s)) θ = 0 ∧
        α * w θ + β * deriv (fun s => ‖L i s‖ ^ 2) θ = 0 := by
      refine lift_inj (h := ?_)
      rw [lift_add, lift_smul, lift_smul]
      exact e.trans (by simpa using (lift_smul 0 0 0).symm)
    suffices hβ : β = 0 by
      subst hβ
      rw [zero_smul, add_zero] at e
      exact ⟨(smul_eq_zero.1 e).resolve_right (hT0 t θ), rfl⟩
    by_cases h : θ ∈ Icc a' b'
    · obtain ⟨v, hv⟩ := himm t θ h
      have e3 := congrArg (fun z => ⟪v, z⟫) e1
      simp only [inner_add_right, inner_smul_right, inner_zero_right] at e3
      have : β * (⟪v, y (t, θ)⟫ * deriv (fun s => ‖L i s‖ ^ 2) θ -
          (‖L i θ‖ ^ 2 - 1) * ⟪v, deriv (fun s => y (t, s)) θ⟫) = 0 := by
        linear_combination ⟪v, y (t, θ)⟫ * e2 - w θ * e3
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hv)
    · have hyL : (fun s => y (t, s)) =ᶠ[𝓝 θ] fun s => (2 : ℝ) • L i s := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with s hs using hy' t s hs
      have hd : deriv (fun s => (2 : ℝ) • L i s) θ = (2 : ℝ) • deriv (L i) θ :=
        (hxd.const_smul (2 : ℝ)).deriv
      rw [hy' t θ h, hyL.deriv_eq, hd] at e1
      rw [(hxd.norm_sq).deriv] at e2
      have e3 := congrArg (fun z => ⟪L i θ, z⟫) e1
      simp only [inner_add_right, inner_smul_right, inner_zero_right,
        real_inner_self_eq_norm_sq] at e3
      have hα : α = 0 := by
        have : α * (‖L i θ‖ ^ 2 + 1) = 0 := by linear_combination e3 - e2
        exact (mul_eq_zero.1 this).resolve_right (by positivity)
      rw [hα, zero_smul, zero_add] at e1
      exact (smul_eq_zero.1 e1).resolve_right
        (smul_ne_zero two_ne_zero (L.deriv_ne_zero i θ))
  have hw0 : ∀ θ ∈ Ioo a b, 0 < w θ := fun θ hθ => by
    have := hout θ hθ
    show 0 < ‖L i θ‖ ^ 2 - 1
    nlinarith
  obtain ⟨U, hU, hUoff, hUon⟩ := exists_arcLinks L.toSphere i (δ := (a + 2 * π - b) / 4)
    (by linarith : a < b) (by linarith) (by linarith) T hTs.contDiffOn (fun t θ _ => hT0 t θ)
    (fun t θ _ h => by
      rw [hrest t θ fun h' => h ⟨ha.trans_le h'.1, h'.2.trans_lt hb⟩]
      rfl) himm'
    (fun t θ hθ θ' hθ' e => by
      have hc := inv_pos.2 (norm_pos_iff.2 (hT0 t θ))
      replace e : ‖T (t, θ)‖⁻¹ • lift (y (t, θ)) (w θ) =
          ‖T (t, θ')‖⁻¹ • lift (y (t, θ')) (w θ') := e
      rw [← lift_smul, ← lift_smul] at e
      obtain ⟨e1, e2⟩ := lift_inj e
      refine hinj t θ hθ θ' hθ' (smul_right_injective _ hc.ne' ?_)
      show ‖T (t, θ)‖⁻¹ • w θ' • y (t, θ) = ‖T (t, θ)‖⁻¹ • w θ • y (t, θ')
      rw [smul_comm, e1, smul_smul, smul_smul, e2, mul_comm])
    (fun t θ hθ => hw0 θ hθ) (fun j θ h => by
      rw [Link.coe_toSphere_apply]
      have := hoff j θ h
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (L j θ)]) (by positivity))
  have hoff' : ∀ t j θ, OffArc i a b j θ → U t j θ = stereoInv (L j θ) := hUoff
  obtain ⟨Q, hQ, hQU⟩ := Lasagna.exists_family_toSphere_eq hU fun t j θ => by
    have harc : ∀ θ ∈ Ioo a b, U t i θ ≠ spherePole := fun θ hθ h => by
      have e := (hUon t θ (Ioo_subset_Icc_self hθ)).symm.trans (congrArg Subtype.val h)
      replace e : ‖T (t, θ)‖⁻¹ • lift (y (t, θ)) (w θ) = lift 0 1 := e.trans (by
        ext k
        fin_cases k <;> simp [lift, spherePole])
      rw [← lift_smul] at e
      exact hne t θ hθ ((smul_eq_zero.1 (lift_inj e).1).resolve_left
        (inv_pos.2 (norm_pos_iff.2 (hT0 t θ))).ne')
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hk⟩ := exists_param a b θ
      rw [← ((U t).periodic j).int_mul k θ]
      rcases hk with hk | hk
      · exact harc _ hk
      · rw [hoff' t j _ (Or.inr hk)]
        exact stereoInv_ne_spherePole _
    · rw [hoff' t j θ (Or.inl hj)]
      exact stereoInv_ne_spherePole _
  have hQ' : ∀ t j θ, stereoInv (Q t j θ) = U t j θ := fun t j θ => by
    rw [← hQU t]
    rfl
  have hQoff : ∀ t j θ, OffArc i a b j θ → Q t j θ = L j θ := fun t j θ h =>
    stereoInv_injective ((hQ' t j θ).trans (hoff' t j θ h))
  refine ⟨Q, hQ, hQoff, fun t θ hθ => ?_, fun t ht => ?_⟩
  · exact exists_pos_of_stereoInv (hT0 t θ) (by
      rw [hQ', hUon t θ (Ioo_subset_Icc_self hθ)])
  · have harc : ∀ θ ∈ Ioo a b, Q t i θ = L i θ := fun θ hθ => stereoInv_injective (Subtype.ext (by
      have e : T (t, θ) = stereoVec (L i θ) := by
        rw [stereoVec_eq_lift, ← ht θ hθ]
      rw [hQ', hUon t θ (Ioo_subset_Icc_self hθ), e]
      rfl))
    refine Link.ext fun j θ => ?_
    rcases eq_or_ne j i with rfl | hj
    · obtain ⟨k, hk⟩ := exists_param a b θ
      rw [← ((Q t).periodic j).int_mul k θ, ← (L.periodic j).int_mul k θ]
      exact hk.elim (harc _) fun hk => hQoff t j _ (Or.inr hk)
    · exact hQoff t j θ (Or.inl hj)

end FoamCat.SweepExists

end
