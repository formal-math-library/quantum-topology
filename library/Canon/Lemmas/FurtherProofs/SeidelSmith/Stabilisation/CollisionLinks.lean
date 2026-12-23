import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionPhase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.PathLinks

/-!
# Links of spheres while a third point joins the pair

## Main results

* `SeidelSmith.IsGradedPotentialPath.abs_sub_le_of_curve`: comparison of gradings along a moving
  point.
* `SeidelSmith.IsCollision.eventually_linkedAlong`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Module Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

/-- **Comparison of gradings** along a moving point. -/
theorem IsGradedPotentialPath.abs_sub_le_of_curve {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} {ν : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {F : ℝ → Set E} {Φ : ℝ → E → ℝ}
    {L : Set E} {f : ℝ → E → E} {θ : E → ℝ → ℝ} (h : IsGradedPotentialPath ν F Φ L f θ)
    {y : ℝ → E} (hy : ContinuousOn y (Icc 0 1)) (hyL : MapsTo y (Icc 0 1) L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {r : ℝ} (hr : r < 1 / 6) (h0 : |θ (y 0) 0 - g 0| ≤ r)
    {w : Circle} (hph : ∀ s ∈ Icc (0 : ℝ) 1, ∃ τ : ℝ, |τ| ≤ r ∧
      HasSquaredPhase (ν (f s (y s))) (tangent (f s '' L) (f s (y s)))
        (w * Circle.exp (2 * Real.pi * g s) * Circle.exp (2 * Real.pi * τ))) :
    |θ (y 1) 1 - g 1| ≤ 3 * r := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∃ τ : ℝ, |τ| ≤ r ∧
      Circle.exp (2 * Real.pi * (θ (y s) s - g s - τ)) = w := fun s hs => by
    obtain ⟨τ, hτ, h2⟩ := hph s hs
    refine ⟨τ, hτ, ?_⟩
    rw [mul_sub, mul_sub, Circle.exp_sub, Circle.exp_sub,
      phase_unique (h.hasSquaredPhase _ (hyL hs) s hs) h2, div_div, mul_assoc, mul_div_cancel_right]
  obtain ⟨τ₀, hτ₀, h2⟩ := h1 0 (left_mem_Icc.2 zero_le_one)
  have hr0 := (abs_nonneg τ₀).trans hτ₀
  refine abs_le_of_near_int (g := fun s => θ (y s) s - g s) ((h.continuousOn.comp
    (hy.prodMk continuousOn_id) fun s hs => ⟨hyL hs, hs⟩).sub hg) (by linarith)
      (h0.trans (by linarith)) (fun s hs => ?_) 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨τ, hτ, h3⟩ := h1 s hs
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h3.trans h2.symm)
  have h4 : θ (y s) s - g s - m = θ (y 0) 0 - g 0 - τ₀ + τ := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination hm
  refine ⟨m, ?_⟩
  rw [h4]
  refine (abs_add_le _ _).trans ?_
  have h5 := abs_sub (θ (y 0) 0 - g 0) τ₀
  linarith

variable {n : ℕ} {ε δ : ℝ} {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {κ : ℝ → ℂ}
  (h : IsCollision ε δ c k₀ κ)
include h

theorem IsCollision.continuous_collisionPoint {η : ℝ} (hη : 0 < η) (s : ℝ) :
    Continuous (collisionPoint ε δ η c k₀ κ s) := by
  have hδ : 0 < δ := by linarith [h.mem_Icc.1]
  have h1 := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
    ((contDiff_place h.contDiff).prodMk ((contDiff_pi.1 h.contDiff k₀).prodMk h.contDiff_weight))
  have h2 := (contDiff_entrySphere (contDiff_collisionWeight hδ) h1 (contDiff_collisionEntry ε η)
    (contDiff_collisionCorner ε δ η) (contDiff_collisionBlock (ε := ε) hδ hη)).continuous.comp
      (Continuous.prodMk_right s)
  have h3 := (contDiff_signedChart (n := n) ε).continuous.comp ((continuous_const
    (y := (place (c s), c s k₀, κ s))).prodMk (continuous_fst.prodMk h2))
  exact h3

/-- **Links of the spheres** while a third point joins the pair. -/
theorem IsCollision.eventually_linkedAlong (hn : 1 ≤ n) {c' : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ}
    (hc' : ContDiff ℝ ∞ c') (hcc : ∀ x, ∏ k, (X - C (c' x k)) =
      collisionPolynomial ε δ x.2 x.1 * ∏ k ∈ Finset.univ.erase k₀, (X - C (c x.1 k)))
    {A A' : Set (Slice n)} {a a' : Slice n → ℝ}
    (hA : AreJoined (fibreVolume n) (fun s => fibre n (c s)) A a A' a') {r : ℝ} (hr : 0 < r)
    (hr' : r < 1 / 6) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
      HasTrace (fun s => c' (s, η)) p → ∀ {b : Slice (n + 1) → ℝ},
      IsGrading (fibreVolume (n + 1)) (collisionPoint ε δ η c k₀ κ 0 '' A ×ˢ sphere 0 1) b →
      ∃ b' : Slice (n + 1) → ℝ,
        LinkedAlong p (collisionPoint ε δ η c k₀ κ 0 '' A ×ˢ sphere 0 1) b
          (collisionPoint ε δ η c k₀ κ 1 '' A' ×ˢ sphere 0 1) b' ∧
        ∀ {α : ℝ}, ∀ σ ∈ ({1, -1} : Set ℝ), (∀ Q ∈ A, |b (collisionPoint ε δ η c k₀ κ 0
          (Q, poleVector σ (movingProjection c k₀ κ (0, Q)))) - (a Q + α)| ≤ r) →
          ∀ Q ∈ A', |b' (collisionPoint ε δ η c k₀ κ 1
            (Q, poleVector σ (movingProjection c k₀ κ (1, Q)))) - (a' Q + α)| ≤ 3 * r := by
  obtain ⟨f, θ, hf, hθ0, rfl, hθ1⟩ := hA
  filter_upwards [h.eventually_exists_path hn hc'.continuous hcc hf.toIsExactPath,
    h.eventually_phase hn hf.toIsExactPath hr, self_mem_nhdsWithin]
    with η ⟨Φ, e, hΦ, he, hee⟩ hph hη x y p hp b hb
  obtain ⟨Θ, b', hΘ, hΘ0, hb', hL⟩ := he.exists_linkedAlong (by omega)
    (hc'.comp (contDiff_id.prodMk contDiff_const)) hp hΦ hb
  have hS : ∀ s, e s '' (collisionPoint ε δ η c k₀ κ 0 '' A ×ˢ sphere 0 1) =
      collisionPoint ε δ η c k₀ κ s '' (f s '' A) ×ˢ sphere 0 1 := fun s => by
    ext w
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(f s z.1, z.2), ⟨mem_image_of_mem _ hz.1, hz.2⟩, (hee s z hz).symm⟩
    · rintro ⟨⟨_, v⟩, ⟨⟨Q, hQ, rfl⟩, hv⟩, rfl⟩
      exact ⟨_, ⟨(Q, v), ⟨hQ, hv⟩, rfl⟩, hee s (Q, v) ⟨hQ, hv⟩⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hS 1] at hL
  refine ⟨b', hL, fun {α} σ hσ hbα => ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  have hP := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
    ((contDiff_place h.contDiff).prodMk ((contDiff_pi.1 h.contDiff k₀).prodMk h.contDiff_weight))
  have hfc := hf.contDiff.continuous
  have hvc : Continuous fun s => poleVector σ (movingProjection c k₀ κ (s, f s Q)) :=
    (contDiff_poleVector σ).continuous.comp (hP.continuous.comp (continuous_id.prodMk
      (hfc.comp (continuous_id.prodMk continuous_const))))
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, (Q, poleVector σ (movingProjection c k₀ κ (s, f s Q))) ∈
      A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun s hs => by
    obtain ⟨h5, h6⟩ := h.movingProjection_spec hn hs (hf.mapsTo s hs hQ)
    exact ⟨hQ, mem_sphere_zero_iff_norm.2
      (norm_poleVector h5 h6 hσ)⟩
  have h2 := hΘ.abs_sub_le_of_curve (y := fun s => collisionPoint ε δ η c k₀ κ 0
      (Q, poleVector σ (movingProjection c k₀ κ (s, f s Q))))
    ((h.continuous_collisionPoint hη 0).comp (continuous_const.prodMk hvc)).continuousOn
    (fun s hs => mem_image_of_mem _ (hv s hs)) (g := fun s => θ Q s + α)
    ((hf.continuousOn.comp (f := fun s => (Q, s)) (by fun_prop) fun s hs => ⟨hQ, hs⟩).add
      continuousOn_const) hr' ?_ (w := productPhase n * Circle.exp (-(2 * Real.pi * α)))
    fun s hs => ?_
  · have h3 := hb' _ (mem_image_of_mem _ (hv 1 h1))
    rw [hee 1 _ (hv 1 h1)] at h3
    rw [hθ1 Q hQ, h3]
    exact h2
  · rw [hΘ0 _ (mem_image_of_mem _ (hv 0 h0)), hf.zero Q hQ, hθ0 Q hQ]
    exact hbα Q hQ
  · obtain ⟨B, -⟩ := hΘ.hasSquaredPhase _ (mem_image_of_mem _ (hv s hs)) s hs
    have h5 := hee s _ (hv s hs)
    obtain ⟨τ, hτ, h3⟩ := hph σ hσ s hs Q hQ (hp ⟨s, hs⟩).1 (hS s)
      (he.mapsTo s hs).image_subset h5
      ((finrank_eq_card_basis B).trans (Fintype.card_fin _)) (hf.hasSquaredPhase Q hQ s hs)
    have h4 : productPhase n * Circle.exp (-(2 * Real.pi * α)) *
        Circle.exp (2 * Real.pi * (θ Q s + α)) =
          productPhase n * Circle.exp (2 * Real.pi * θ Q s) := by
      rw [mul_assoc, ← Circle.exp_add]
      congr 2
      ring
    refine ⟨τ, hτ, ?_⟩
    rw [h4]
    exact h3

end SeidelSmith
