/-
Lemmas only: a link is the class of itself and of its changes of parameter.
-/
import Canon.Lemmas.Knot.PolygonChain.Reparam
import Canon.Lemmas.Knot.PolyPath

/-!
# The class of a link and of its changes of parameter

A link is a base path for itself: the links near it, at a small scale and distance, are isotopic
to it.  So are the links near the link composed with a change of parameter with rates between two
positive numbers.

## Main results

* `Knot.MonoRate.le_inner_deriv`, `Knot.monoRate_of_le_inner_deriv`: rates and velocities.
* `Knot.Link.nearIso_self`: a link is in the class of itself.
* `Knot.Link.nearIso_comp`: a link is in the class of its changes of parameter.
-/

open scoped Manifold ContDiff InnerProductSpace Topology

open Filter Set

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- A differentiable path that advances in a direction at a rate has velocity of at least this
component along the direction inside the interval. -/
theorem MonoRate.le_inner_deriv {g : ℝ → F} {w : F} {m lo hi x : ℝ} (h : MonoRate g w m lo hi)
    (hg : DifferentiableAt ℝ g x) (hlo : lo ≤ x) (hhi : x < hi) : m ≤ ⟪deriv g x, w⟫_ℝ := by
  have hd : HasDerivAt (fun y => ⟪g y, w⟫_ℝ) ⟪deriv g x, w⟫_ℝ x := by
    simpa using hg.hasDerivAt.inner ℝ (hasDerivAt_const x w)
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE x)) ?_
  filter_upwards [Ioo_mem_nhdsGT hhi] with y hy
  have h1 := h x y hlo hy.1.le hy.2.le
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1), ← inner_sub_left]
  exact h1

/-- A differentiable path whose velocity has at least a component along a direction advances in
this direction at this rate. -/
theorem monoRate_of_le_inner_deriv {g : ℝ → F} (hg : Differentiable ℝ g) {w : F} {m lo hi : ℝ}
    (h : ∀ τ ∈ Icc lo hi, m ≤ ⟪deriv g τ, w⟫_ℝ) : MonoRate g w m lo hi := by
  intro a b ha hab hb
  have hd : ∀ τ, HasDerivAt (fun x => ⟪g x, w⟫_ℝ) ⟪deriv g τ, w⟫_ℝ τ := fun τ => by
    simpa using (hg τ).hasDerivAt.inner ℝ (hasDerivAt_const τ w)
  have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc lo hi)
    (f := fun x => ⟪g x, w⟫_ℝ) (C := m)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x).deriv]
      exact h x (interior_subset hx))
    a ⟨ha, hab.trans hb⟩ b ⟨ha.trans hab, hb⟩ hab
  rw [inner_sub_left]
  exact key

namespace Link

/-- **A link is in the class of itself.** -/
theorem nearIso_self (L : Link 𝓘(ℝ, F) F n) : NearIso (fun i => L i) L := by
  obtain ⟨m₀, hm₀, δ₁, hδ₁, hspeed, -, hrate⟩ := L.exists_speed_rate
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L i t)
    (fun i => ((L.contDiff i).continuous).comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ i j s t h => L.injective h) (half_pos hδ₁)
  refine ⟨δ₁ / 4, by linarith, c / 3, by linarith, fun L' hL' => ?_⟩
  have hpos : ∀ i s, 0 < 3 / 4 * m₀ * ‖deriv (L i) s‖ := fun i s =>
    mul_pos (by positivity) (hm₀.trans_le (hspeed i s))
  refine Link.isotopic_of_isNear (δ' := δ₁) (half_pos hδ₁) (by linarith) (hfar ())
    (fun i s => ⟨_, _, hpos i s, (hrate i s).mono (by linarith) le_rfl⟩)
    (by linarith : c / 3 < c / 2) L' L hL'
    ⟨fun i t => by simp [(show (0 : ℝ) ≤ c / 3 by linarith)], fun i x w m hm hmono => ?_⟩
  exact hm.trans_le (hmono.le_inner_deriv (((L.contDiff i).differentiable (by simp)) x)
    (by linarith) (by linarith))

/-- **A link is in the class of its changes of parameter.** -/
theorem nearIso_comp (L : Link 𝓘(ℝ, F) F n) {φ : Fin n → ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hlo : ∀ i x y, x ≤ y → c * (y - x) ≤ φ i y - φ i x)
    (hhi : ∀ i x y, x ≤ y → φ i y - φ i x ≤ C * (y - x))
    (hφ : ∀ i x, φ i (x + 2 * Real.pi) = φ i x + 2 * Real.pi) :
    NearIso (fun i x => L i (φ i x)) L := by
  have hmono : ∀ i, StrictMono (φ i) := fun i a b hab => by
    nlinarith [hlo i a b hab.le, mul_pos hc (sub_pos.2 hab)]
  have hcont : ∀ i, Continuous (φ i) := fun i =>
    (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal C hC.le]
      rcases le_total a b with hab | hab
      · rw [abs_of_nonpos (sub_nonpos.2 ((hmono i).monotone hab)),
          abs_of_nonpos (sub_nonpos.2 hab)]
        linarith [hhi i a b hab]
      · rw [abs_of_nonneg (sub_nonneg.2 ((hmono i).monotone hab)),
          abs_of_nonneg (sub_nonneg.2 hab)]
        exact hhi i b a hab).continuous
  have hsurj : ∀ i, Function.Surjective (φ i) := fun i y => by
    set R := (|y| + |φ i 0| + 1) / c
    have hR : 0 < R := div_pos (by positivity) hc
    have h1 := hlo i 0 R hR.le
    have h2 := hlo i (-R) 0 (by linarith)
    have e : c * R = |y| + |φ i 0| + 1 := mul_div_cancel₀ _ hc.ne'
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (a := -R) (b := R) (by linarith)
      (hcont i).continuousOn (show y ∈ Icc (φ i (-R)) (φ i R) from
        ⟨by linarith [neg_abs_le y, le_abs_self (φ i 0)],
          by linarith [le_abs_self y, neg_abs_le (φ i 0)]⟩)
    exact ⟨x, hx⟩
  choose ψ hψ using hsurj
  have hψmono : ∀ i x y, x ≤ y → ψ i x ≤ ψ i y := fun i x y hxy =>
    (hmono i).le_iff_le.1 (by rwa [hψ, hψ])
  refine NearIso.of_comp (fun i => (L.contDiff i).continuous.comp (hcont i))
    (fun i x => by simp only [Function.comp_apply, hφ]; exact L.periodic i _)
    (φ := ψ) (one_div_pos.2 hC) (C := 1 / c) (fun i x y hxy => ?_) (fun i x y hxy => ?_)
    (fun i x => (hmono i).injective (by rw [hψ, hφ, hψ])) ?_
  · have h := hhi i _ _ (hψmono i x y hxy)
    rw [hψ, hψ] at h
    rw [one_div_mul_eq_div, div_le_iff₀ hC]
    linarith
  · have h := hlo i _ _ (hψmono i x y hxy)
    rw [hψ, hψ] at h
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith
  · simpa only [Function.comp_apply, hψ] using L.nearIso_self

end Link

end Knot
