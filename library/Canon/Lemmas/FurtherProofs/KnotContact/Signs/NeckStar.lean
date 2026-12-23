/-
Closed stars as stars over an operator turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockOrder
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PointedProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Reframed

/-!
# Closed stars are stars

An operator turned about is a problem with one puncture.  The problems on the closed disc that are
glued from it and a problem with one end are stars over it, in its frame near infinity and with
their terms of order zero cut off far out.

## Main definitions

* `KnotContact.EndProblem.neckStar`: the glued problem, in the order of a star.

## Main results

* `KnotContact.EndOperator.IsFarFrame.exists_isStar`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale scale_le)

/-- The places in a list with `a` entries that is followed by a block with `b` entries. -/
def pairOrder (a b : ℕ) : Fin a ⊕ₗ (Σₗ _ : Fin 1, Fin b) ≃o Fin (a + b) :=
  (blockOrder a fun _ : Fin 1 => b).trans (Fin.castOrderIso (by simp))

/-- The entries of the list. -/
theorem append_pairOrder_inl {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (i : Fin a) :
    Fin.append u v (pairOrder a b (toLex (.inl i))) = u i :=
  Fin.append_left _ _ i

/-- The entries of the block. -/
theorem append_pairOrder_inr {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) (i : Fin 1)
    (k : Fin b) : Fin.append u v (pairOrder a b (toLex (.inr (toLex ⟨i, k⟩)))) = v k := by
  have h : pairOrder a b (toLex (.inr (toLex ⟨i, k⟩))) = Fin.natAdd a k := by
    refine Fin.ext ?_
    change a + (finSigmaFinEquiv (⟨i, k⟩ : Σ _ : Fin 1, Fin b) : ℕ) = a + k
    rw [finSigmaFinEquiv_apply]
    obtain rfl := Subsingleton.elim i 0
    simp
  rw [h, Fin.append_right]

/-- The closed star with the neck first, and the equations of `C'` before those of `Z`. -/
def EndProblem.neckStar (Z : EndProblem) (C' : EndOperator) (φ : ℂ → Vec) (lam : ℝ)
    (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) : EndProblem where
  frame := F
  potential := B
  unknowns := 1 + Z.unknowns
  image := Fin.append (fun _ => φ) fun j z => lam⁻¹ • Z.image j (z / lam)
  equations := C'.index + Z.equations
  form := Fin.append (fun j ξ => C'.forms j fun z => ξ (invert z)) fun j ξ =>
    Z.form j fun z => ξ (lam * z)

variable {Z : EndProblem} {C C' : EndOperator} {r : Vec} {R ρ lam ρ' Λ η : ℝ}
  {Θ : ℂ → Vec →L[ℂ] Vec} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}

/-- The frame of a boundary point is the identity up to the radius `ρ`. -/
theorem pointFrame_eq_id (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ ρ) : pointFrame ρ z = .id ℂ Vec := by
  rw [pointFrame, pointExponent_of_le hρ (by gcongr), Real.exp_zero, one_smul, add_sub_cancel]

/-- A change of frame that is the identity near a point does not change the term there. -/
theorem gaugePotential_eq_self {Φ : ℂ → Vec →L[ℂ] Vec} (B : ℂ → Vec →L[ℝ] Vec)
    (hΦ : ∀ z ∈ upperHalf, ‖z‖ ≤ ρ → Φ z = .id ℂ Vec) {z : ℂ} (hz : z ∈ upperHalf)
    (h : ‖z‖ < ρ) : gaugePotential Φ B z = B z := by
  refine gaugePotential_of_eventuallyEq hz ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (continuous_norm.continuousAt.eventually_lt_const h)] with w hw hw' using hΦ w hw hw'.le

/-- The term in a frame at a point depends on the term at this point. -/
theorem gaugePotential_congr_term (Φ : ℂ → Vec →L[ℂ] Vec) {B B' : ℂ → Vec →L[ℝ] Vec} {z : ℂ}
    (h : B z = B' z) : gaugePotential Φ B z = gaugePotential Φ B' z := by
  rw [gaugePotential, gaugePotential, h]

/-- **Closed stars are stars** over the operator turned about, when they are cut off far out. -/
theorem EndOperator.IsFarFrame.exists_isStar (hΘ : C'.IsFarFrame ρ Θ) (hρ : 1 < ρ)
    (hends : (C'.turned r R ρ Θ).HasEnds (pointOperator (2 * ρ)) fun _ => C) (hη : 0 < η) :
    ∃ N₀ : ℝ, ∀ N ≥ N₀, ∀ {Z : EndProblem} {lam ρ' Λ : ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
      {B : ℂ → Vec →L[ℝ] Vec} {φ : ℂ → Vec}, Z.IsClosedStar C' lam ρ' Λ η F B →
      C'.IsNearNeck r R η φ →
      (C'.turned r R ρ Θ).IsStar {0} (fun j ξ => C'.forms j fun z => ξ (invert z)) (fun _ => Z)
        (fun _ => 0) (fun _ => lam) (fun _ => ρ') Λ η
        (((Z.neckStar C' φ lam F B).reframed Θ).pointed (2 * ρ) N) (pairOrder 1 Z.unknowns)
        (pairOrder C'.index Z.equations) := by
  obtain ⟨R₁, -, -, h₁⟩ := hends.top.exists_near_top hη
  refine ⟨max R₁ (2 * ρ), fun N hN Z lam ρ' Λ F B φ h hφ => ?_⟩
  have hN := max_le_iff.1 hN
  have hN0 : 0 < N := by linarith
  have hid {s : ℝ} (hs : |s| ≤ ρ) : Θ s = .id ℂ Vec :=
    hΘ.eq_id s (by simp [upperHalf]) (by simpa using hs)
  have hframe (G : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) {s : ℝ} (hs : |s| ≤ ρ) :
      ((Θ s).inverse.restrictScalars ℝ).comp (G s) = G s := by
    rw [hid hs, ContinuousLinearMap.inverse_id]
    rfl
  have hpoint (G : ℂ → Vec →L[ℝ] Vec) {z : ℂ} (hz : z ∈ upperHalf) (h : ‖z‖ < 2 * ρ) :
      gaugePotential (pointFrame (2 * ρ)) G z = G z :=
    gaugePotential_eq_self G (fun w _ hw => pointFrame_eq_id (by linarith) hw) hz h
  have hcut {z : ℂ} (hz : ‖z‖ ≤ N) : Real.smoothTransition (2 - ‖z‖ / N) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have : ‖z‖ / N ≤ 1 := (div_le_one hN0).2 hz
    linarith
  have hnear {z : ℂ} (hz : z ∈ upperHalf) (h : ‖z‖ < ρ) :
      (((Z.neckStar C' φ lam F B).reframed Θ).pointed (2 * ρ) N).potential z = B z := by
    have h2 := hpoint (fun z => Real.smoothTransition (2 - ‖z‖ / N) • gaugePotential Θ B z) hz
      (by linarith)
    rw [hcut (by linarith), one_smul, gaugePotential_eq_self B hΘ.eq_id hz h] at h2
    exact h2
  have hle : Real.exp Λ * ρ' ≤ 1 := h.outer
  set P := C'.turned r R ρ Θ
  set E := ((Z.neckStar C' φ lam F B).reframed Θ).pointed (2 * ρ) N
  have hE : E.frame = fun s : ℝ => ((Θ s).inverse.restrictScalars ℝ).comp (F s) := rfl
  have hP : P.frame = fun s : ℝ =>
    ((Θ s).inverse.restrictScalars ℝ).comp (C'.frame (-1 / s)) := rfl
  have hx (i : Fin (C'.turned r R ρ Θ).arity) : (C'.turned r R ρ Θ).puncture i = 0 := rfl
  have hO {z : ℂ} (hz : z ∈ {z : ℂ | ∀ i, Real.exp (-Λ) * ρ' < ‖z - P.puncture i‖}) :
      z ∈ {z : ℂ | Real.exp (-Λ) * ρ' < ‖z‖} := by
    simpa using (show Real.exp (-Λ) * ρ' < ‖z - ((0 : ℝ) : ℂ)‖ from hz (0 : Fin 1))
  let ψ (_ : Fin 1) : ℂ → Vec := φ
  let ψ' (j : Fin Z.unknowns) (z : ℂ) : Vec := lam⁻¹ • Z.image j (z / lam)
  let q (j : Fin C'.index) (ξ : ℂ → Vec) : ℝ := C'.forms j fun z => ξ (invert z)
  let q' (j : Fin Z.equations) (ξ : ℂ → Vec) : ℝ := Z.form j fun z => ξ (lam * z)
  refine ⟨fun _ => h.lam_pos, fun i => by rw [hx, sub_zero, abs_zero, add_zero]; exact h.inner,
    fun _ => h.outer,
    ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩,
    fun i s hs => ?_, fun i z hz hzs => ?_, fun j z => ?_, fun j z hz => ?_, fun i k z => ?_,
    fun i ξ => ?_, fun i k ξ => ?_⟩
  · rcases le_or_gt |s| ρ with h1 | h1
    · have h2 := h.isClose.frame s ⟨hO hs.1, hs.2⟩
      rwa [← hframe F h1, ← hframe (fun s => C'.frame (-1 / s)) h1] at h2
    · have h2 : E.frame s = P.frame s := by
        rw [hE, hP]
        exact congrArg _ (h.frame_far s (by linarith))
      exact (norm_le_zero_iff.2 (sub_eq_zero.2 h2)).trans hη.le
  · rcases lt_or_ge |s| ρ with h1 | h1
    · have h2 (G : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) :
          (fun s : ℝ => ((Θ s).inverse.restrictScalars ℝ).comp (G s)) =ᶠ[𝓝 s] G := by
        filter_upwards [continuous_abs.continuousAt.eventually_lt_const h1] with t ht using
          hframe G ht.le
      rw [hE, hP, (h2 F).deriv_eq, (h2 fun s => C'.frame (-1 / s)).deriv_eq]
      exact h.isClose.deriv s ⟨hO hs.1, hs.2⟩
    · have h2 : E.frame =ᶠ[𝓝 s] P.frame := by
        filter_upwards [continuous_abs.continuousAt.eventually_const_lt (hρ.trans_le h1)] with t ht
        simp only [hE, hP]
        rw [h.frame_far t ht.le]
      rw [h2.deriv_eq, sub_self, norm_zero, mul_zero]
      exact hη.le
  · have h0 : z ≠ 0 := fun h0 => hz.2 (by simp [h0])
    have hs0 : scale {0} z ≤ ‖z‖ := by
      simpa using scale_le (Finset.mem_singleton_self (0 : ℂ)) h0
    rcases lt_or_ge ‖z‖ ρ with h1 | h1
    · have h2 := h.isClose.potential z ⟨⟨hO hz.1.1, hz.1.2⟩, hz.2⟩
      rw [hnear hz.1.2 h1]
      rwa [← gaugePotential_eq_self (invertForm C'.potential) hΘ.eq_id hz.1.2 h1,
        ← hpoint (gaugePotential Θ (invertForm C'.potential)) hz.1.2 (by linarith)] at h2
    · set b := gaugePotential Θ (invertForm C'.potential)
      have h2 : gaugePotential Θ B z = b z :=
        gaugePotential_congr_term Θ (h.potential_far z hz.1.2 (by linarith))
      have hEp : E.potential = gaugePotential (pointFrame (2 * ρ)) fun w =>
        Real.smoothTransition (2 - ‖w‖ / N) • gaugePotential Θ B w := rfl
      have hPp : P.potential = gaugePotential (pointFrame (2 * ρ)) b := rfl
      set T := (pointOperator (2 * ρ)).potential
      have hT : T = gaugePotential (pointFrame (2 * ρ)) 0 := rfl
      obtain ⟨c, hc, hc0, hc1⟩ : ∃ c, c = Real.smoothTransition (2 - ‖z‖ / N) ∧ 0 ≤ c ∧ c ≤ 1 :=
        ⟨_, rfl, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have h3 : E.potential z - P.potential z = (1 - c) • (T z - P.potential z) := by
        have h4 := gaugePotential_segment (pointFrame (2 * ρ)) b 0 (1 - c) z
        rw [hEp, hPp, hT, gaugePotential_congr_term (pointFrame (2 * ρ))
          (B' := fun w => (1 - (1 - c)) • b w + (1 - c) • (0 : ℂ → Vec →L[ℝ] Vec) w), h4]
        · module
        · rw [h2, ← hc, Pi.zero_apply]
          module
      rw [h3]
      rcases le_total ‖z‖ N with h4 | h4
      · have h5 : 1 - c = 0 := by rw [hc, hcut h4, sub_self]
        rw [norm_smul, h5, norm_zero, zero_mul, mul_zero]
        exact hη.le
      · have h5 : ‖(1 - c) • (T z - P.potential z)‖ ≤
            ‖P.potential z - T z‖ := by
          have h6 : ‖1 - c‖ ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          rw [norm_smul, norm_sub_rev (P.potential z)]
          exact mul_le_of_le_one_left (norm_nonneg _) h6
        exact (mul_le_mul hs0 h5 (norm_nonneg _) (norm_nonneg _)).trans
          (h₁ z hz.1.2 (hN.1.trans h4))
  · rw [hx, sub_zero] at hs
    rw [sub_zero, ← h.frame_eq s hs]
    exact hframe F (by linarith)
  · rw [hx, Complex.ofReal_zero, sub_zero] at hzs
    rw [hnear hz (by linarith), h.potential_eq z hz hzs, Complex.ofReal_zero, sub_zero]
  · exact (congrArg (fun v : Vec => ‖v - P.image j z‖)
      (congrFun (append_pairOrder_inl ψ ψ' j) z)).trans_le (hφ z).1
  · exact (congrFun (append_pairOrder_inl ψ ψ' j) z).trans ((hφ z).2 hz)
  · rw [Complex.ofReal_zero, sub_zero]
    exact congrFun (append_pairOrder_inr ψ ψ' i k) z
  · exact congrFun (append_pairOrder_inl q q' i) ξ
  · simp only [Complex.ofReal_zero, zero_add]
    exact congrFun (append_pairOrder_inr q q' i k) ξ

end KnotContact

end
