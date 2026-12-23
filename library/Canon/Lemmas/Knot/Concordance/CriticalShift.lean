/-
Shifting the critical value of a concordance at a flat nondegenerate critical point.
-/
import Canon.Lemmas.Knot.Concordance.Perturbation
import Canon.Lemmas.Knot.Concordance.Periodize
import Canon.Lemmas.Knot.Concordance.SlabJoined

/-!
# Shifting a critical value

Let `c` be a critical point of the height of a concordance `F` at which `F` is in normal form:
affine in space and quadratic, with nondegenerate form, in the height.  Adding to the height a
small multiple of a bump function which is constant near `c` and supported close to `c` gives a
concordance between the same knots with the same critical points; the critical value at `c` is
moved by the multiple.  Slabs which contain the critical value of `F` are regular for the new
concordance, and the two concordances have the same level links away from the bump.  The shift is
made for slab maps (`Knot.IsSlabMap`), the maps which are concordances over a set of heights.

## Main results

* `Knot.IsLevelLink.of_eventuallyEq`: level links of two maps which agree near the level.
* `Knot.IsSlabMap.exists_shift`: the shifted map.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- The derivative of the quadratic function of a symmetric bilinear form. -/
theorem hasFDerivAt_quadratic (Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (hQs : ∀ v w, Q v w = Q w v)
    (w : ℝ × ℝ) : HasFDerivAt (fun w : ℝ × ℝ => Q w w / 2) (Q w) w := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => Q y y)
      ((Q w).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) + Q.flip w) w :=
    Q.hasFDerivAt.clm_apply (hasFDerivAt_id w)
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have e1 : (fun w : ℝ × ℝ => Q w w / 2) = fun y => (1 / 2 : ℝ) * Q y y := by
    funext y
    ring
  have e2 : Q w = (1 / 2 : ℝ) • ((Q w).comp (ContinuousLinearMap.id ℝ (ℝ × ℝ)) + Q.flip w) := by
    ext
    · simp [hQs (1, 0) w]
      ring
    · simp [hQs (0, 1) w]
      ring
  rw [e1, e2]
  exact h2

/-- A smooth function on the plane which vanishes outside a square has bounded derivative. -/
theorem exists_norm_fderiv_le {β₀ : ℝ × ℝ → ℝ} (hβ₀ : ContDiff ℝ ∞ β₀) {ρ₁ : ℝ}
    (hsupp : ∀ w, ρ₁ ≤ ‖w‖ → β₀ w = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ w, ‖fderiv ℝ β₀ w‖ ≤ M := by
  have hc : Continuous fun w => ‖fderiv ℝ β₀ w‖ :=
    (hβ₀.continuous_fderiv (by simp)).norm
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) (ρ₁ + 1)).image_of_continuousOn
    hc.continuousOn).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ ρ₁ + 1
  · exact (hM ⟨w, by simpa using hw, rfl⟩).trans (le_max_left _ _)
  · have h0 : β₀ =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      have ho : IsOpen {x : ℝ × ℝ | ρ₁ < ‖x‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds (show ρ₁ < ‖w‖ by linarith [not_le.1 hw])] with x hx
      exact hsupp x hx.le
    rw [h0.fderiv_eq]
    simp

/-- Every point of the plane has a deck translate whose first coordinate is within `π` of a
given number. -/
theorem exists_abs_add_deck_le (p : ℝ × ℝ) (x : ℝ) : ∃ k : ℤ, |(p + deck k).1 - x| ≤ Real.pi := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨-round ((p.1 - x) / (2 * Real.pi)), ?_⟩
  have h1 := abs_sub_round ((p.1 - x) / (2 * Real.pi))
  have e : (p + deck (-round ((p.1 - x) / (2 * Real.pi)))).1 - x =
      2 * Real.pi * ((p.1 - x) / (2 * Real.pi) - round ((p.1 - x) / (2 * Real.pi))) := by
    simp only [Prod.fst_add, deck_fst, Int.cast_neg]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hpi]
  nlinarith [Real.pi_pos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A level link of `F` at the height `c` is a level link of every map `F'` which agrees with `F`
near each point of the level `c` of `F` and whose level `c` lies in that of `F`. -/
theorem IsLevelLink.of_eventuallyEq {F F' : ℝ × ℝ → E × ℝ} {c : ℝ} {n : ℕ}
    {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ} (h : IsLevelLink F c L γ)
    (hsub : ∀ p, (F' p).2 = c → (F p).2 = c) (heq : ∀ p, (F p).2 = c → F' =ᶠ[𝓝 p] F) :
    IsLevelLink F' c L γ := by
  refine ⟨h.contDiff, fun i s => ?_, fun p hp => h.surj p (hsub p hp), fun i s => ?_⟩
  · rw [(heq _ (h.snd_apply i s)).self_of_nhds, h.apply]
  · obtain ⟨r, hr, hd⟩ := h.direction i s
    refine ⟨r, hr, ?_⟩
    rw [hd]
    have e : (fun p => (F' p).2) =ᶠ[𝓝 (γ i s)] fun p => (F p).2 := by
      filter_upwards [heq _ (h.snd_apply i s)] with q hq
      rw [hq]
    simp only [hamiltonian, e.fderiv_eq]

/-- In a flat piece the derivative of the height at the point `c + w` is the form `Q w`. -/
theorem hasFDerivAt_snd_of_flat {F : ℝ × ℝ → E × ℝ} {c : ℝ × ℝ} {ρ : ℝ} {A : ℝ × ℝ →L[ℝ] E}
    {Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hQs : ∀ v w, Q v w = Q w v)
    (hflat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = ((F c).1 + A w, (F c).2 + Q w w / 2))
    {w : ℝ × ℝ} (hw : ‖w‖ < ρ) : HasFDerivAt (fun p => (F p).2) (Q w) (c + w) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (F c).2 + Q (p - c) (p - c) / 2) (Q w) (c + w) := by
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (c + w) :=
      (hasFDerivAt_id _).sub_const c
    have h3 : HasFDerivAt (fun w : ℝ × ℝ => Q w w / 2) (Q w) (c + w - c) := by
      rw [add_sub_cancel_left]
      exact hasFDerivAt_quadratic Q hQs w
    have h4 := (h3.comp (c + w) h2).const_add (F c).2
    simpa using h4
  refine h1.congr_of_eventuallyEq ?_
  have ho : IsOpen {p : ℝ × ℝ | ‖p - c‖ < ρ} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [ho.mem_nhds (show ‖c + w - c‖ < ρ by rwa [add_sub_cancel_left])] with p hp
  have h5 := hflat (p - c) (le_of_lt hp)
  rw [add_sub_cancel] at h5
  rw [h5]

variable {F : ℝ × ℝ → E × ℝ} {S : Set ℝ}

/-- **Shifting a critical value of a slab map.**  Let the slab map `F` be in normal form
on the square of radius `ρ` about the point `c`, whose height is an inner point of the set of
heights `S`: affine in space and quadratic in the height, with a symmetric nondegenerate form
`Q`.  There is a radius `ρ₁ ≤ ρ` such that for every smooth function `β₀` which vanishes outside
the square of radius `ρ₁` and equals `1` near the origin, the function `β` which is `β₀ (p - c)`
near `c`, is invariant under the deck translations and vanishes outside the squares of radius
`ρ₁` about the deck translates of `c` has the following property: for all small `τ` the map
`p ↦ ((F p).1, (F p).2 + τ * β p)` is a slab map over `S` whose height has the same critical
points as that of `F`. -/
theorem IsSlabMap.exists_shift (hF : IsSlabMap F S) {c : ℝ × ℝ} (hcS : S ∈ 𝓝 (F c).2) {ρ : ℝ}
    (hρ : 0 < ρ)
    {A : ℝ × ℝ →L[ℝ] E} {Q : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hQs : ∀ v w, Q v w = Q w v)
    (hQ : Function.Injective Q)
    (hflat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = ((F c).1 + A w, (F c).2 + Q w w / 2)) :
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ ρ₁ ≤ 1 ∧ ∀ β₀ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ β₀ →
      (∀ w, ρ₁ ≤ ‖w‖ → β₀ w = 0) → (∃ ρ₂ > 0, ∀ w, ‖w‖ < ρ₂ → β₀ w = 1) →
      ∃ (β : ℝ × ℝ → ℝ) (η₀ : ℝ), 0 < η₀ ∧ ContDiff ℝ ∞ β ∧ (∀ p, β (p + deck 1) = β p) ∧
        (∀ w : ℝ × ℝ, |w.1| < Real.pi → β (c + w) = β₀ w) ∧
        (∀ p, (∀ k : ℤ, ρ₁ ≤ ‖p - (c + deck k)‖) → β p = 0) ∧
        ∀ τ : ℝ, |τ| ≤ η₀ → IsSlabMap (fun p => ((F p).1, (F p).2 + τ * β p)) S ∧
          ∀ p, fderiv ℝ (fun p => (F p).2 + τ * β p) p = 0 ↔
            fderiv ℝ (fun p => (F p).2) p = 0 := by
  set g : ℝ × ℝ → ℝ := fun p => (F p).2 with hgdef
  have hg : IsAnnulusHeight g := hF.isAnnulusHeight
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  -- the point `c` is critical, hence inside the open strip
  have hcrit : fderiv ℝ g c = 0 := by
    have h := (hasFDerivAt_snd_of_flat hQs hflat (w := 0) (by simpa using hρ)).fderiv
    rw [add_zero] at h
    rw [h, map_zero]
  obtain ⟨hc0, hc1⟩ := hg.snd_mem_Ioo_of_fderiv_eq_zero hcrit
  obtain ⟨ρ₀, hρ₀, ε₀, hε₀, hpert⟩ := hF.exists_forall_isSlabMap_of_close hc0 hc1 hcS
  -- the form is bounded below
  obtain ⟨m, hm, hQm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w, m * ‖w‖ ≤ ‖Q w‖ := by
    obtain ⟨K, hK, hanti⟩ := (LinearMap.injective_iff_antilipschitz
      (Q : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ →L[ℝ] ℝ)).1 hQ
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 (by exact_mod_cast hK), fun w => ?_⟩
    have h1 := hanti.le_mul_dist w 0
    simp only [dist_zero_right, ContinuousLinearMap.coe_coe, map_zero] at h1
    rw [inv_mul_le_iff₀ (by exact_mod_cast hK)]
    exact h1
  set ρ₁ : ℝ := min (min ρ ρ₀) 1 / 2 with hρ₁def
  have hρ₁ : 0 < ρ₁ := by positivity
  have hρ₁ρ : 2 * ρ₁ ≤ ρ := by
    rw [hρ₁def]
    linarith [min_le_left (min ρ ρ₀) 1, min_le_left ρ ρ₀]
  have hρ₁ρ₀ : 2 * ρ₁ ≤ ρ₀ := by
    rw [hρ₁def]
    linarith [min_le_left (min ρ ρ₀) 1, min_le_right ρ ρ₀]
  have hρ₁1 : 2 * ρ₁ ≤ 1 := by
    rw [hρ₁def]
    linarith [min_le_right (min ρ ρ₀) 1]
  refine ⟨ρ₁, hρ₁, by linarith, by linarith, fun β₀ hβ₀ hsupp hone => ?_⟩
  obtain ⟨ρ₂, hρ₂, hone⟩ := hone
  obtain ⟨β, hβ, hβper, hβeq, hβzero⟩ := exists_periodization (c := c) (r := ρ₁) (by linarith)
    (P₀ := fun q => β₀ (q - c)) (hβ₀.comp (contDiff_id.sub contDiff_const))
    (fun q hq => hsupp _ hq)
  obtain ⟨M, hM0, hM⟩ := exists_norm_fderiv_le hβ₀ hsupp
  have hβc : ∀ w : ℝ × ℝ, |w.1| < Real.pi → β (c + w) = β₀ w := by
    intro w hw
    rw [hβeq (c + w) (by simpa using hw), add_sub_cancel_left]
  -- the derivative of the bump near `c`
  have hβderiv : ∀ w : ℝ × ℝ, |w.1| < Real.pi → fderiv ℝ β (c + w) = fderiv ℝ β₀ w := by
    intro w hw
    have ho : IsOpen {p : ℝ × ℝ | |p.1 - c.1| < Real.pi} :=
      isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
    have hev : β =ᶠ[𝓝 (c + w)] fun q => β₀ (q - c) := by
      filter_upwards [ho.mem_nhds (show |(c + w).1 - c.1| < Real.pi by simpa using hw)] with q hq
      exact hβeq q hq
    rw [hev.fderiv_eq]
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => β₀ (q - c)) (fderiv ℝ β₀ w) (c + w) := by
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => p - c) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
          (c + w) := (hasFDerivAt_id _).sub_const c
      have h3 : HasFDerivAt β₀ (fderiv ℝ β₀ w) (c + w - c) := by
        rw [add_sub_cancel_left]
        exact (hβ₀.differentiable (by simp) w).hasFDerivAt
      have h4 := h3.comp (c + w) h2
      rw [ContinuousLinearMap.comp_id] at h4
      exact h4
    exact h1.fderiv
  set ρ₃ : ℝ := min ρ₂ ρ₁ with hρ₃def
  have hρ₃ : 0 < ρ₃ := lt_min hρ₂ hρ₁
  refine ⟨β, min (ε₀ / (M + 1)) (m * ρ₃ / (2 * (M + 1))), lt_min (by positivity) (by positivity),
    hβ, hβper, hβc, hβzero, fun τ hτ => ?_⟩
  have hτ1 : |τ| * M ≤ ε₀ := by
    have h1 : |τ| ≤ ε₀ / (M + 1) := hτ.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg τ]
  have hτ2 : |τ| * M < m * ρ₃ := by
    have h1 : |τ| ≤ m * ρ₃ / (2 * (M + 1)) := hτ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg τ, mul_pos hm hρ₃]
  have hgsm : ContDiff ℝ ∞ g := hg.contDiff
  have hgdiff : ∀ p, HasFDerivAt g (fderiv ℝ g p) p := fun p =>
    (hgsm.differentiable (by simp) p).hasFDerivAt
  have hβdiff : ∀ p, HasFDerivAt β (fderiv ℝ β p) p := fun p =>
    (hβ.differentiable (by simp) p).hasFDerivAt
  have hsum : ∀ p, fderiv ℝ (fun p => (F p).2 + τ * β p) p = fderiv ℝ g p + τ • fderiv ℝ β p :=
    fun p => ((hgdiff p).add ((hβdiff p).const_mul τ)).fderiv
  constructor
  · -- the new map is a slab map
    have hFsm : ContDiff ℝ ∞ F := hF.contDiff
    have hF'eq : (fun p => ((F p).1, (F p).2 + τ * β p)) =
        fun p => F p + ((0 : E), τ * β p) := by
      funext p
      ext1 <;> simp
    rw [hF'eq]
    refine hpert ρ₁ hρ₁ (by linarith) _ ?_ (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_)
    · exact hFsm.add (contDiff_const.prodMk (contDiff_const.mul hβ))
    · show F (p + deck 1) + ((0 : E), τ * β (p + deck 1)) = F p + ((0 : E), τ * β p)
      rw [hF.apply_add_deck, hβper]
    · show F p + ((0 : E), τ * β p) = F p
      rw [hβzero p hp]
      simp
    · have hFd : HasFDerivAt F (fderiv ℝ F p) p := (hFsm.differentiable (by simp) p).hasFDerivAt
      have h1 : HasFDerivAt (fun p => ((0 : E), τ * β p))
          ((ContinuousLinearMap.inr ℝ E ℝ).comp (τ • fderiv ℝ β p)) p := by
        have h2 : HasFDerivAt (fun p => τ * β p) (τ • fderiv ℝ β p) p := (hβdiff p).const_mul τ
        have h3 := (ContinuousLinearMap.inr ℝ E ℝ).hasFDerivAt.comp p h2
        exact h3
      have h5 : HasFDerivAt (fun p => F p + ((0 : E), τ * β p))
          (fderiv ℝ F p + (ContinuousLinearMap.inr ℝ E ℝ).comp (τ • fderiv ℝ β p)) p :=
        hFd.add h1
      rw [h5.fderiv, add_sub_cancel_left]
      have hw : |(p - c).1| < Real.pi := by
        have := norm_fst_le (p - c)
        rw [Real.norm_eq_abs] at this
        linarith
      have e : fderiv ℝ β p = fderiv ℝ β₀ (p - c) := by
        have := hβderiv (p - c) hw
        rwa [add_sub_cancel] at this
      calc ‖(ContinuousLinearMap.inr ℝ E ℝ).comp (τ • fderiv ℝ β p)‖
          ≤ ‖ContinuousLinearMap.inr ℝ E ℝ‖ * ‖τ • fderiv ℝ β p‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖τ • fderiv ℝ β p‖ := by
            gcongr
            exact ContinuousLinearMap.norm_inr_le_one ℝ E ℝ
        _ = |τ| * ‖fderiv ℝ β₀ (p - c)‖ := by rw [one_mul, norm_smul, Real.norm_eq_abs, e]
        _ ≤ |τ| * M := by gcongr; exact hM _
        _ ≤ ε₀ := hτ1
  · -- the critical points are the same
    intro p
    rw [hsum]
    -- reduce to a point near the column of `c`
    obtain ⟨k, hk⟩ := exists_abs_add_deck_le p c.1
    have hβperk : ∀ q (l : ℤ), β (q + deck l) = β q := by
      intro q l
      have hperiodic : Function.Periodic (fun t : ℝ => β (t, q.2)) (2 * Real.pi) := fun t => by
        have := hβper (t, q.2)
        have e : (t, q.2) + deck 1 = (t + 2 * Real.pi, q.2) := by
          ext <;> simp [deck]
        rw [e] at this
        exact this
      have h := hperiodic.int_mul l q.1
      have e : q + deck l = (q.1 + l * (2 * Real.pi), q.2) := by
        ext <;> simp [deck]
      rw [e]
      exact h
    have e1 : fderiv ℝ g (p + deck k) = fderiv ℝ g p := hg.fderiv_add_deck p k
    have e2 : fderiv ℝ β (p + deck k) = fderiv ℝ β p := by
      have h : (fun x => β (x + deck k)) = β := funext fun x => hβperk x k
      rw [← fderiv_comp_add_right, h]
    rw [← e1, ← e2]
    set q := p + deck k with hq
    set w := q - c with hw
    have hqw : q = c + w := by rw [hw, add_sub_cancel]
    have hw1 : |w.1| ≤ Real.pi := by simpa [hw] using hk
    by_cases hwn : ‖w‖ < 2 * ρ₁
    · have hw1' : |w.1| < Real.pi := by
        have := norm_fst_le w
        rw [Real.norm_eq_abs] at this
        linarith
      rw [hqw, hβderiv w hw1']
      by_cases hw3 : ‖w‖ < ρ₃
      · -- the bump is constant near the point
        have h0 : β₀ =ᶠ[𝓝 w] fun _ => (1 : ℝ) := by
          have ho : IsOpen {x : ℝ × ℝ | ‖x‖ < ρ₂} := isOpen_lt continuous_norm continuous_const
          filter_upwards [ho.mem_nhds (show ‖w‖ < ρ₂ from hw3.trans_le (min_le_left _ _))]
            with x hx
          exact hone x hx
        rw [h0.fderiv_eq]
        simp
      · -- the derivative of the height dominates
        have hgw : fderiv ℝ g (c + w) = Q w :=
          (hasFDerivAt_snd_of_flat hQs hflat (lt_of_lt_of_le hwn hρ₁ρ)).fderiv
        rw [hgw]
        have h1 : m * ρ₃ ≤ ‖Q w‖ :=
          (mul_le_mul_of_nonneg_left (not_lt.1 hw3) hm.le).trans (hQm w)
        have h2 : ‖τ • fderiv ℝ β₀ w‖ ≤ |τ| * M := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
          exact hM w
        constructor
        · intro h
          exfalso
          have h3 : Q w = -(τ • fderiv ℝ β₀ w) := eq_neg_of_add_eq_zero_left h
          rw [h3, norm_neg] at h1
          linarith
        · intro h
          exfalso
          rw [h, norm_zero] at h1
          linarith [mul_nonneg (abs_nonneg τ) hM0]
    · -- the bump vanishes near the point
      have h0 : β =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds q hρ₁] with x hx
        apply hβzero
        intro l
        have hxq : ‖x - q‖ < ρ₁ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
        by_cases hl : l = 0
        · subst hl
          rw [deck_zero, add_zero]
          have h1 : ‖w‖ ≤ ‖x - c‖ + ‖x - q‖ := by
            have : w = (x - c) - (x - q) := by rw [hw]; abel
            rw [this]
            exact norm_sub_le _ _
          linarith [not_lt.1 hwn]
        · have h1 : ‖(x - (c + deck l)).1‖ ≤ ‖x - (c + deck l)‖ := norm_fst_le _
          have h2 : (x - (c + deck l)).1 = (x - q).1 + w.1 - l * (2 * Real.pi) := by
            simp only [hw, Prod.fst_sub, Prod.fst_add, deck_fst]
            ring
          have h3 : |(x - q).1| < ρ₁ := by
            have := norm_fst_le (x - q)
            rw [Real.norm_eq_abs] at this
            linarith
          have h4 : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs hl
          rw [Real.norm_eq_abs, h2] at h1
          have h5 : 2 * Real.pi ≤ |(l : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          have h6 : |(l : ℝ) * (2 * Real.pi)| ≤
              |(x - q).1 + w.1 - l * (2 * Real.pi)| + |(x - q).1 + w.1| := by
            have : (l : ℝ) * (2 * Real.pi) =
                -((x - q).1 + w.1 - l * (2 * Real.pi)) + ((x - q).1 + w.1) := by ring
            calc |(l : ℝ) * (2 * Real.pi)|
                = |-((x - q).1 + w.1 - l * (2 * Real.pi)) + ((x - q).1 + w.1)| := by rw [← this]
              _ ≤ |-((x - q).1 + w.1 - l * (2 * Real.pi))| + |(x - q).1 + w.1| := abs_add_le _ _
              _ = _ := by rw [abs_neg]
          have h7 : |(x - q).1 + w.1| ≤ |(x - q).1| + |w.1| := abs_add_le _ _
          linarith
      rw [h0.fderiv_eq]
      simp

end Knot
