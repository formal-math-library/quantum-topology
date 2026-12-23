/-
The values of holomorphic discs with one pole of small residue.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleValues

/-!
# Discs with one pole of small residue

Let a linear function of the coordinates extend continuously to the poles, and let its value at a
pole bound the size of the pole.  Then the coordinates of a disc with one pole are bounded off a
disc about the pole whose radius is proportional to the residue.

## Main definitions

* `SymplecticKhovanov.IsPoleRow Φ U f L ϱ`: the linear function.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.exists_norm_le`: the bound.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- A function with a simple pole is bounded, up to a constant, by its residue over the distance to
the pole. -/
theorem norm_le_of_simple_pole {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {g : ℂ → F} {a : ℂ} {w : F} {ρ R : ℝ} (hρ : 0 < ρ)
    (hd : DifferentiableOn ℂ g (ball a ρ \ {a}))
    (hw : Tendsto (fun z => (z - a) • g z) (𝓝[≠] a) (𝓝 w)) (hR : ∀ z, dist z a = ρ / 2 → ‖g z‖ ≤ R)
    {z : ℂ} (hz : dist z a < ρ / 2) (hza : z ≠ a) : ‖g z‖ ≤ ‖w‖ / dist z a + 2 * R := by
  set p : ℂ → F := Function.update (fun z => (z - a) • g z) a w with hp
  have hpa : p a = w := Function.update_self _ _ _
  have hpz : ∀ z ≠ a, p z = (z - a) • g z := fun z hz => Function.update_of_ne hz _ _
  have hpd : DifferentiableOn ℂ p (ball a ρ) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds a hρ)).1
      ⟨((differentiableOn_id.sub_const a).smul hd).congr fun z hz => hpz z hz.2, ?_⟩
    exact continuousAt_update_same.2 hw
  have hcl : closure (ball a (ρ / 2)) = closedBall a (ρ / 2) := closure_ball a (by positivity)
  have hmax : ∀ z ∈ closedBall a (ρ / 2), ‖p z‖ ≤ ρ / 2 * R := by
    refine fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (DifferentiableOn.diffContOnCl ?_) (fun z hz => ?_) (hcl.ge hz)
    · rw [hcl]
      exact hpd.mono (closedBall_subset_ball (by linarith))
    · rw [frontier_ball a (by positivity : ρ / 2 ≠ 0)] at hz
      rw [hpz z (ne_of_mem_sphere hz (by positivity)), norm_smul, ← dist_eq_norm, mem_sphere.1 hz]
      exact mul_le_mul_of_nonneg_left (hR z hz) (by positivity)
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ * R)
    (hpd.mono (ball_subset_ball (by linarith))) (fun z hz => by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans ((add_le_add (hmax z (ball_subset_closedBall hz))
        (hmax a (mem_closedBall_self (by positivity)))).trans_eq (by ring))) (mem_ball.2 hz)
  have h2 : ρ * R / (ρ / 2) = 2 * R := by field_simp
  have h0 : 0 < dist z a := dist_pos.2 hza
  rw [h2, hpa, hpz z hza, dist_eq_norm] at h1
  have h3 := norm_le_norm_add_norm_sub' ((z - a) • g z) w
  rw [norm_smul, ← dist_eq_norm] at h3
  rw [div_add' _ _ _ h0.ne', le_div_iff₀' h0]
  linarith

/-- Discs are continuous on the open strip. -/
theorem continuousAt_stripForm {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun z => stripForm u (Complex.equivRealProdCLM z)) z :=
  ContinuousAt.comp (f := Complex.equivRealProdCLM)
    ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds
      (Icc_mem_nhds hz.1 hz.2) univ_mem)) Complex.equivRealProdCLM.continuous.continuousAt

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {F F' F₁ : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁]

/-- The continuous map `ϱ` is the linear function `L` of the coordinates `Φ` off the poles, and a
bound for its value at a pole bounds the size of the pole of `Φ`. -/
structure IsPoleRow (Φ : X → F) (U : Set X) (f : X → ℂ) (L : F →L[ℂ] F₁) (ϱ : X → F₁) : Prop where
  continuous : Continuous ϱ
  apply_eq : ∀ x, (x ∈ U → f x ≠ 0) → ϱ x = L (Φ x)
  exists_norm_mul_le : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ U, f x = 0 → ‖ϱ x‖ ≤ R →
    ∀ᶠ y in 𝓝 x, f y ≠ 0 → ‖f y‖ * ‖Φ y‖ ≤ C

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X}
  {f : X → ℂ} {Ψ : X → F'} {L : F →L[ℂ] F₁} {ϱ : X → F₁} {Q : Set ℂ}

/-- Along a disc the row is holomorphic near the pole. -/
theorem IsPoleDisc.differentiableOn_row {R ρ : ℝ} {a r : ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsPoleDisc J Φ U f R ρ a r u) (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ)
    [CompleteSpace F₁] (hϱ : IsPoleRow Φ U f L ϱ) {ρ' : ℝ} (hρ' : 0 < ρ') (hρρ : ρ' ≤ ρ)
    (hball : ball a ρ' ⊆ Complex.re ⁻¹' Ioo 0 1) :
    DifferentiableOn ℂ (planeForm ϱ (stripForm u)) (ball a ρ') := by
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds a hρ')).1
    ⟨fun z hz => ?_, hϱ.continuous.continuousAt.comp
      (continuousAt_stripForm u (hball (mem_ball_self hρ')))⟩
  have h1 := L.differentiableAt.comp z (hu.differentiableAt_planeForm h (hball hz.1) hz.2
    (.inr ((mem_ball.1 hz.1).trans_le hρρ)))
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds hz] with y hy
  exact hϱ.apply_eq _ (hu.ne_zero (Ioo_subset_Icc_self (hball hy.1)) hy.2)

/-- **The coordinates of a disc with one pole** are bounded off a disc about the pole whose radius
is proportional to the residue. -/
theorem HasPoleCoordinates.exists_norm_le [CompleteSpace F] [CompleteSpace F₁]
    (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) (hϱ : IsPoleRow Φ U f L ϱ) (hQ : IsCompact Q)
    (hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1) (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C R' : ℝ, 0 ≤ C ∧ ∀ a ∈ Q, ∀ r u, IsPoleDisc J Φ U f R ρ a r u → ∀ z : ℂ,
      z.re ∈ Icc (0 : ℝ) 1 → z ≠ a → C * ‖r‖ ≤ dist z a →
        ‖planeForm Φ (stripForm u) z‖ ≤ R' := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := hQ.exists_cthickening_subset_open
    (isOpen_Ioo.preimage Complex.continuous_re) hQs
  set ρ₁ := min ρ ρ₀ with hρ₁
  have h0 : 0 < ρ₁ := lt_min hρ hρ₀
  have hball : ∀ a ∈ Q, closedBall a ρ₁ ⊆ Complex.re ⁻¹' Ioo 0 1 := fun a ha =>
    ((closedBall_subset_closedBall (min_le_right _ _)).trans
      (closedBall_subset_cthickening ha _)).trans hsub
  obtain ⟨R₁, hR₁⟩ := h.exists_norm_outer_le (J := J) hQ hQs R ρ (half_pos h0)
  obtain ⟨C, hC⟩ := hϱ.exists_norm_mul_le (‖L‖ * R₁)
  refine ⟨|C|, 1 + 2 * |R₁|, abs_nonneg C, fun a ha r u hu z hz hza hzr => ?_⟩
  rcases le_or_gt (ρ₁ / 2) (dist z a) with hzρ | hzρ
  · linarith [hR₁ a ha r u hu z hz hzρ, le_abs_self R₁, abs_nonneg R₁]
  have hd : DifferentiableOn ℂ (planeForm Φ (stripForm u)) (ball a ρ₁ \ {a}) := fun z hz =>
    (hu.differentiableAt_planeForm h (hball a ha (ball_subset_closedBall hz.1)) hz.2
      (.inr ((mem_ball.1 hz.1).trans_le (min_le_left _ _)))).differentiableWithinAt
  have hsphere : ∀ z, dist z a = ρ₁ / 2 → ‖planeForm Φ (stripForm u) z‖ ≤ R₁ := fun z hz =>
    hR₁ a ha r u hu z (Ioo_subset_Icc_self (hball a ha (by rw [mem_closedBall, hz]; linarith)))
      hz.ge
  -- the residue
  obtain ⟨hr, C', hC'⟩ := hu.tendsto_mul h
  have hw := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    (f := fun z => (z - a) • planeForm Φ (stripForm u) z) (c := a) (by
      filter_upwards [(sdiff_mem_nhdsWithin_compl (ball_mem_nhds a h0) {a})] with z hz
      exact ((differentiableAt_id.sub_const a).smul (hd.differentiableAt
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)))) ⟨C', by
          rw [eventually_map]
          filter_upwards [hC'] with z hz
          simpa [norm_smul] using hz⟩
  set w := limUnder (𝓝[≠] a) fun z => (z - a) • planeForm Φ (stripForm u) z with hwdef
  have hwr : ‖w‖ ≤ |C| * ‖r‖ := by
    have hre := hu.hasResidue.re_mem
    obtain ⟨haU, ha0⟩ := (hu.hasResidue.eq_zero_iff a (Ioo_subset_Icc_self hre)).2 rfl
    have hcl : closure (ball a (ρ₁ / 2)) = closedBall a (ρ₁ / 2) := closure_ball a (by positivity)
    have hϱa : ‖planeForm ϱ (stripForm u) a‖ ≤ ‖L‖ * R₁ := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := a) (r := ρ₁ / 2))
        (DifferentiableOn.diffContOnCl ?_) (fun z hz => ?_)
        (subset_closure (mem_ball_self (half_pos h0)))
      · rw [hcl]
        exact (hu.differentiableOn_row h hϱ h0 (min_le_left _ _) (ball_subset_closedBall.trans
          (hball a ha))).mono (closedBall_subset_ball (by linarith))
      · rw [frontier_ball a (by positivity : ρ₁ / 2 ≠ 0)] at hz
        have hz1 := hball a ha (sphere_subset_closedBall.trans
          (closedBall_subset_closedBall (half_le_self h0.le)) hz)
        have h1 : planeForm ϱ (stripForm u) z = L (planeForm Φ (stripForm u) z) :=
          hϱ.apply_eq _ (hu.ne_zero (Ioo_subset_Icc_self hz1) (ne_of_mem_sphere hz (by positivity)))
        rw [h1]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hsphere z hz) (norm_nonneg _))
    have hc := continuousAt_stripForm u hre
    have hle : ‖w‖ ≤ ‖r‖ * C := by
      refine le_of_tendsto_of_tendsto hw.norm (hr.norm.mul_const C) ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually (hC _ haU ha0 hϱa)),
        mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (h.inner.isOpen.mem_nhds haU)),
        mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hre),
        self_mem_nhdsWithin] with z hz hzU hzs hza
      have h1 := hu.ne_zero (Ioo_subset_Icc_self hzs) hza hzU
      have h2 : ℓ (planeForm Φ (stripForm u) z) = (planeForm f (stripForm u) z)⁻¹ :=
        h.apply_eq_inv _ hzU h1
      have h3 := norm_pos_iff.2 h1
      rw [h2, norm_smul, norm_mul, norm_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← div_eq_inv_mul, le_div_iff₀' h3]
      exact hz h1
    rw [mul_comm]
    exact hle.trans (mul_le_mul_of_nonneg_left (le_abs_self C) (norm_nonneg r))
  refine (norm_le_of_simple_pole h0 hd hw hsphere hzρ hza).trans (add_le_add
    ((div_le_one (dist_pos.2 hza)).2 (hwr.trans hzr)) ?_)
  exact mul_le_mul_of_nonneg_left (le_abs_self R₁) zero_le_two

end SymplecticKhovanov
