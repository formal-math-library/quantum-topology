/-
Winding of maps from the circle to the circle, by lifting through `Circle.exp`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Winding of circle maps

Elementary degree theory for maps from the circle to itself, obtained by lifting homotopies
through the covering `Circle.exp : ℝ → Circle`.  The results are stated without a degree function:

* `Circle.zpow_homotopic_exp_comp`: if `z ↦ z ^ n` is homotopic to a map `z ↦ exp (θ z)`, for a
  continuous real function `θ` on the circle, then `n = 0`;
* `Circle.zpow_not_factors_through_ball`: the power map `z ↦ z ^ n` factors continuously through
  a closed ball of a normed space only if `n = 0`;
* `Circle.zpow_homotopic_injective`: if `z ↦ z ^ n` is homotopic to an injective map of the circle
  to itself, then `n = 1` or `n = -1`.

They are used for curves in a solid torus: a curve winding `n ≠ 0` times around the solid torus
lies in no ball, and one winding `n ≠ ±1` times is not isotopic to the core.
-/

open Topology Real

namespace Circle

/-- A continuous map from the plane to the circle lifts through `Circle.exp`. -/
theorem exists_lift_plane (F : C(ℝ × ℝ, Circle)) :
    ∃ G : C(ℝ × ℝ, ℝ), ∀ p, exp (G p) = F p := by
  obtain ⟨x, hx⟩ := exp_surjective (F (0, 0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    isCoveringMap_exp.existsUnique_continuousMap_lifts F (0, 0) x hx
  exact ⟨G, fun p => congrFun hG p⟩

/-- A continuous map from the closed unit ball of a real normed space to the circle lifts
through `Circle.exp`. -/
theorem exists_lift_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Metric.closedBall (0 : E) 1 → Circle} (hN : Continuous N) :
    ∃ ν : Metric.closedBall (0 : E) 1 → ℝ, Continuous ν ∧ ∀ x, exp (ν x) = N x := by
  have hpos : ∀ x : E, 0 < max 1 ‖x‖ := fun x => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmem : ∀ x : E, (max 1 ‖x‖)⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
    intro x
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos x).le,
      inv_mul_le_iff₀ (hpos x), mul_one]
    exact le_max_right _ _
  have hcont : Continuous fun x : E => (max 1 ‖x‖)⁻¹ • x :=
    ((continuous_const.max continuous_norm).inv₀ fun x => (hpos x).ne').smul continuous_id
  let F : C(E, Circle) := ⟨fun x => N ⟨(max 1 ‖x‖)⁻¹ • x, hmem x⟩, hN.comp (hcont.subtype_mk _)⟩
  obtain ⟨t, ht⟩ := exp_surjective (F 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 t ht
  refine ⟨fun x => G x, G.continuous.comp continuous_subtype_val, fun x => ?_⟩
  have h1 : exp (G (x : E)) = F (x : E) := congrFun hG (x : E)
  rw [h1]
  have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  simp only [F, ContinuousMap.coe_mk]
  congr 1
  apply Subtype.ext
  simp [max_eq_left hx]

/-- Two continuous real functions on a preconnected space with the same exponential differ by a
constant integer multiple of `2π`. -/
theorem exists_int_forall_eq_add {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, exp (f x) = exp (g x)) :
    ∃ m : ℤ, ∀ x, f x = g x + m * (2 * π) := by
  have h' : ∀ x, ∃ m : ℤ, f x = g x + m * (2 * π) := fun x => exp_eq_exp.1 (h x)
  choose j hj using h'
  have hpi : (2 * π) ≠ 0 := by positivity
  have hjc : Continuous j := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
    have : (fun x => ((j x : ℤ) : ℝ)) = fun x => (f x - g x) / (2 * π) := by
      funext x
      rw [hj x]
      field_simp
      ring
    rw [Function.comp_def, this]
    exact (hf.sub hg).div_const _
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    refine ⟨j x₀, fun x => ?_⟩
    rw [hj x, PreconnectedSpace.constant ‹_› hjc (x := x) (y := x₀)]
  · exact ⟨0, fun x => (hX ⟨x⟩).elim⟩

/-- A homotopy `H` of maps from the circle to itself has a continuous lift `G` to the plane,
`exp (G (t, s)) = H (t, exp s)`, and the lift moves by a fixed integer multiple `d` of `2π` when
the second variable goes once around: `d` is the common degree of the maps `H (t, ·)`. -/
theorem exists_lift_homotopy (H : unitInterval × Circle → Circle) (hH : Continuous H) :
    ∃ (G : ℝ × ℝ → ℝ) (d : ℤ), Continuous G ∧
      (∀ (t : unitInterval) (s : ℝ), exp (G (t, s)) = H (t, exp s)) ∧
        ∀ r s, G (r, s + 2 * π) = G (r, s) + d * (2 * π) := by
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun p => H (Set.projIcc 0 1 zero_le_one p.1, exp p.2),
      hH.comp
        ((continuous_projIcc.comp continuous_fst).prodMk (exp.continuous.comp continuous_snd))⟩
  obtain ⟨G, hG⟩ := exists_lift_plane F
  have hper : ∀ p : ℝ × ℝ, exp (G (p.1, p.2 + 2 * π)) = exp (G p) := by
    intro p
    rw [hG, hG]
    simp only [F, ContinuousMap.coe_mk, exp_add_two_pi]
  obtain ⟨d, hd⟩ := exists_int_forall_eq_add
    (G.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    G.continuous hper
  refine ⟨G, d, G.continuous, fun t s => ?_, fun r s => hd (r, s)⟩
  rw [hG]
  simp only [F, ContinuousMap.coe_mk, Set.projIcc_val]

/-- If the map `z ↦ z ^ n` of the circle is homotopic to a map of the form `z ↦ exp (θ z)`, for
a continuous real function `θ` on the circle, then `n = 0`. -/
theorem zpow_homotopic_exp_comp {n : ℤ} (H : unitInterval × Circle → Circle) (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = z ^ n) {θ : Circle → ℝ} (hθ : Continuous θ)
    (h1 : ∀ z, H (1, z) = exp (θ z)) : n = 0 := by
  obtain ⟨G, d, hG, hlift, hjump⟩ := exists_lift_homotopy H hH
  -- at time `0` the lift is `s ↦ n * s` up to a constant, so the jump is `n`
  have e0 : ∀ s : ℝ, exp (G (0, s)) = exp (n * s) := by
    intro s
    have := hlift 0 s
    simp only [Set.Icc.coe_zero] at this
    rw [this, h0, exp_intCast_mul]
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add (f := fun s : ℝ => G (0, s))
    (g := fun s : ℝ => (n : ℝ) * s)
    (hG.comp (continuous_const.prodMk continuous_id)) (continuous_const.mul continuous_id) e0
  have hpi : (2 * π) ≠ 0 := by positivity
  have hdn : (d : ℝ) = n := by
    have h2 := hjump 0 0
    rw [hm (0 + 2 * π), hm 0] at h2
    have : (n : ℝ) * (2 * π) = d * (2 * π) := by linarith
    exact (mul_right_cancel₀ hpi this).symm
  -- at time `1` the lift is `s ↦ θ (exp s)` up to a constant, so the jump is `0`
  have e1 : ∀ s : ℝ, exp (G (1, s)) = exp (θ (exp s)) := by
    intro s
    have h3 := hlift 1 s
    simp only [Set.Icc.coe_one] at h3
    rw [h3, h1]
  obtain ⟨m', hm'⟩ := exists_int_forall_eq_add (f := fun s : ℝ => G (1, s))
    (g := fun s : ℝ => θ (exp s))
    (hG.comp (continuous_const.prodMk continuous_id)) (hθ.comp exp.continuous) e1
  have hd0 : (d : ℝ) = 0 := by
    have h2 := hjump 1 0
    have h5 := hm' (0 + 2 * π)
    have h6 := hm' 0
    have h7 : exp (0 + 2 * π) = exp 0 := by rw [exp_add, exp_two_pi, mul_one]
    simp only [h7] at h5
    have : (d : ℝ) * (2 * π) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact (hpi h).elim
  have : (n : ℝ) = 0 := by rw [← hdn, hd0]
  exact_mod_cast this

/-- If the map `z ↦ z ^ n` of the circle is homotopic to a constant map, then `n = 0`. -/
theorem zpow_nullhomotopic {n : ℤ} (H : unitInterval × Circle → Circle) (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = z ^ n) (c : Circle) (h1 : ∀ z, H (1, z) = c) : n = 0 := by
  obtain ⟨t, ht⟩ := exp_surjective c
  exact zpow_homotopic_exp_comp H hH h0 (θ := fun _ => t) continuous_const
    fun z => (h1 z).trans ht.symm

/-- The power map `z ↦ z ^ n` of the circle factors continuously through a closed ball of a real
normed space only if `n = 0`. -/
theorem zpow_not_factors_through_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℤ}
    (δ : Circle → Metric.closedBall (0 : E) 1) (hδ : Continuous δ)
    (q : Metric.closedBall (0 : E) 1 → Circle) (hq : Continuous q)
    (h : ∀ z, q (δ z) = z ^ n) : n = 0 := by
  have hmem : ∀ (t : unitInterval) (z : Circle),
      ((unitInterval.symm t : ℝ) • (δ z : E)) ∈ Metric.closedBall (0 : E) 1 := by
    intro t z
    have hz : ‖(δ z : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 (δ z).2
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (unitInterval.symm t).2.1]
    calc (unitInterval.symm t : ℝ) * ‖(δ z : E)‖ ≤ 1 * 1 :=
          mul_le_mul (unitInterval.symm t).2.2 hz (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let H : unitInterval × Circle → Circle := fun p =>
    q ⟨(unitInterval.symm p.1 : ℝ) • (δ p.2 : E), hmem p.1 p.2⟩
  have hH : Continuous H := by
    refine hq.comp (Continuous.subtype_mk ?_ _)
    exact ((continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_fst)).smul
      (continuous_subtype_val.comp (hδ.comp continuous_snd)))
  refine zpow_nullhomotopic H hH (fun z => ?_) (q ⟨0, by simp⟩) (fun z => ?_)
  · rw [← h z]
    simp only [H, unitInterval.symm_zero, Set.Icc.coe_one, one_smul]
  · simp only [H, unitInterval.symm_one, Set.Icc.coe_zero, zero_smul]

/-- If the map `z ↦ z ^ n` of the circle is homotopic to an injective map of the circle to
itself, then `n = 1` or `n = -1`. -/
theorem zpow_homotopic_injective {n : ℤ} (H : unitInterval × Circle → Circle) (hH : Continuous H)
    (h0 : ∀ z, H (0, z) = z ^ n) (h1 : Function.Injective fun z => H (1, z)) :
    n = 1 ∨ n = -1 := by
  obtain ⟨G, d, hG, hlift, hjump⟩ := exists_lift_homotopy H hH
  have hpi : (2 * π) ≠ 0 := by positivity
  have hpos : (0 : ℝ) < 2 * π := by positivity
  have e0 : ∀ s : ℝ, exp (G (0, s)) = exp (n * s) := by
    intro s
    have := hlift 0 s
    simp only [Set.Icc.coe_zero] at this
    rw [this, h0, exp_intCast_mul]
  obtain ⟨m, hm⟩ := exists_int_forall_eq_add (f := fun s : ℝ => G (0, s))
    (g := fun s : ℝ => (n : ℝ) * s)
    (hG.comp (continuous_const.prodMk continuous_id)) (continuous_const.mul continuous_id) e0
  have hdn : d = n := by
    have h2 := hjump 0 0
    rw [hm (0 + 2 * π), hm 0] at h2
    have : (n : ℝ) * (2 * π) = d * (2 * π) := by linarith
    exact_mod_cast (mul_right_cancel₀ hpi this).symm
  subst hdn
  -- the lift at time `1`
  set ψ : ℝ → ℝ := fun s => G (1, s) with hψ
  have hψc : Continuous ψ := hG.comp (continuous_const.prodMk continuous_id)
  have hψexp : ∀ s, exp (ψ s) = H (1, exp s) := by
    intro s
    have := hlift 1 s
    simpa only [Set.Icc.coe_one] using this
  have hinj : ∀ s s', exp (ψ s) = exp (ψ s') → exp s = exp s' := by
    intro s s' hss
    rw [hψexp, hψexp] at hss
    exact h1 hss
  have hψjump : ψ (0 + 2 * π) = ψ 0 + d * (2 * π) := hjump 1 0
  by_contra hne
  obtain ⟨hne1, hne2⟩ := not_or.1 hne
  rcases lt_trichotomy d 0 with hd | hd | hd
  · -- `d ≤ -2`: the lift passes through `ψ 0 - 2π` strictly inside the period
    have hd2 : d ≤ -2 := by omega
    have hd2' : (d : ℝ) ≤ -2 := by exact_mod_cast hd2
    have hmem : ψ 0 - 2 * π ∈ Set.Icc (ψ (0 + 2 * π)) (ψ 0) := by
      rw [hψjump]
      constructor
      · nlinarith
      · linarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ 0 + 2 * π)
      hψc.continuousOn hmem
    have hexp : exp (ψ s) = exp (ψ 0) := by
      rw [hsv, exp_sub_two_pi]
    have hs0 := hinj s 0 hexp
    rw [exp_zero, exp_eq_one] at hs0
    obtain ⟨k, hk⟩ := hs0
    have hs1 : s ≠ 0 := by
      rintro rfl
      linarith
    have hs2 : s ≠ 0 + 2 * π := by
      rintro rfl
      rw [hψjump] at hsv
      have : ((d : ℝ) + 1) * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · have : (d : ℝ) = -1 := by linarith
        exact hne2 (by exact_mod_cast this)
      · exact hpi h
    have hlt1 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs1)
    have hlt2 : s < 0 + 2 * π := lt_of_le_of_ne hs.2 hs2
    rw [hk] at hlt1 hlt2
    have hk1 : (0 : ℝ) < k := by
      by_contra hk0
      have hk0' := not_lt.1 hk0
      nlinarith
    have hk2 : (k : ℝ) < 1 := by
      by_contra hk0
      have hk0' := not_lt.1 hk0
      nlinarith
    have hk1' : 0 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    omega
  · -- `d = 0`: the lift is periodic, so it takes the same value at two antipodal parameters
    subst hd
    have hper : ψ (0 + 2 * π) = ψ 0 := by simpa using hψjump
    set φ : ℝ → ℝ := fun s => ψ (s + π) - ψ s with hφ
    have hφc : Continuous φ := (hψc.comp (continuous_id.add continuous_const)).sub hψc
    have hφ0 : φ π = -φ 0 := by
      simp only [hφ]
      have : π + π = 0 + 2 * π := by ring
      rw [this, hper]
      simp
    have hzero : ∃ s, φ s = 0 := by
      rcases le_total (φ 0) 0 with h | h
      · have hmem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ π) := ⟨h, by rw [hφ0]; linarith⟩
        obtain ⟨s, -, hs⟩ := intermediate_value_Icc pi_pos.le hφc.continuousOn hmem
        exact ⟨s, hs⟩
      · have hmem : (0 : ℝ) ∈ Set.Icc (φ π) (φ 0) := ⟨by rw [hφ0]; linarith, h⟩
        obtain ⟨s, -, hs⟩ := intermediate_value_Icc' pi_pos.le hφc.continuousOn hmem
        exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hzero
    have hval : ψ (s + π) = ψ s := by
      simp only [hφ] at hs
      linarith
    have := hinj (s + π) s (by rw [hval])
    rw [exp_add] at this
    have h3 : exp π = 1 := by
      have h4 : exp s * exp π = exp s * 1 := by rw [this, mul_one]
      exact mul_left_cancel h4
    exact exp_pi_ne_one h3
  · -- `d ≥ 2`: the lift passes through `ψ 0 + 2π` strictly inside the period
    have hd2 : 2 ≤ d := by omega
    have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hmem : ψ 0 + 2 * π ∈ Set.Icc (ψ 0) (ψ (0 + 2 * π)) := by
      rw [hψjump]
      constructor
      · linarith
      · nlinarith
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 0 + 2 * π)
      hψc.continuousOn hmem
    have hexp : exp (ψ s) = exp (ψ 0) := by
      rw [hsv, exp_add_two_pi]
    have hs0 := hinj s 0 hexp
    rw [exp_zero, exp_eq_one] at hs0
    obtain ⟨k, hk⟩ := hs0
    have hs1 : s ≠ 0 := by
      rintro rfl
      linarith
    have hs2 : s ≠ 0 + 2 * π := by
      rintro rfl
      rw [hψjump] at hsv
      have : ((d : ℝ) - 1) * (2 * π) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · have : (d : ℝ) = 1 := by linarith
        exact hne1 (by exact_mod_cast this)
      · exact hpi h
    have hlt1 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs1)
    have hlt2 : s < 0 + 2 * π := lt_of_le_of_ne hs.2 hs2
    rw [hk] at hlt1 hlt2
    have hk1 : (0 : ℝ) < k := by
      by_contra hk0
      have hk0' := not_lt.1 hk0
      nlinarith
    have hk2 : (k : ℝ) < 1 := by
      by_contra hk0
      have hk0' := not_lt.1 hk0
      nlinarith
    have hk1' : 0 < k := by exact_mod_cast hk1
    have hk2' : k < 1 := by exact_mod_cast hk2
    omega

end Circle
