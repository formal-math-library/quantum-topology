/-
The discs of a fan meet the surface at right angles.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscPlane
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.FanNormals

/-!
# The rims of the discs of a fan

A fan arrives at the surface along the normal, and it runs away from the discs on both sides.  So
the normal of the surface is tangent to the discs along their rims.

## Main results

* `FurtherProofs.KuperbergFramed.inner_gradVec_rim`: the discs meet the surface at right angles.
* `FurtherProofs.KuperbergFramed.inner_normalSeen_rim`: the same, seen in another framing.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}
  {E G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The discs of a fan meet the surface at right angles.** -/
theorem inner_gradVec_rim (hσ : σ = 1 ∨ σ = -1) (hG : IsFraming o G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    (j : Fin g) {z : ℂ} (hz : ‖z‖ = 1) :
    inner ℝ (gradVec G (fun q => ((e j).symm q).2) (e j (z, 0))) (gradVec G h (e j (z, 0))) =
      0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    simp [div_pow, sq σ, hσσ]
    norm_num
  have hsrc {w : ℂ} (hw : ‖w‖ ≤ 1) : (w, (0 : ℝ)) ∈ (e j).source :=
    (he j).disc_subset ⟨mem_closedBall_zero_iff.2 hw, rfl⟩
  have h0γ (i : Fin g) (u : Circle) : h (γ i u) = 0 := by
    obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, hwu⟩ := (hrim i).superset (mem_range_self u)
    obtain rfl : s = 0 := hs
    have h1 := ((he i).eq_zero_iff (w, 0) ((he i).disc_subset
      ⟨sphere_subset_closedBall hw, rfl⟩)).2 (mem_sphere_zero_iff_norm.1 hw)
    exact hwu ▸ (mul_eq_zero.1 h1).resolve_left hσ0
  have hχc : ContinuousAt χ !₂[0, σ / 2, 0] := hχ.1.continuous.continuousAt
  -- away from the base point
  have key {w : ℂ} (hw : ‖w‖ = 1) (hwγ : e j (w, 0) ≠ γ j 1) :
      inner ℝ (gradVec G (fun q => ((e j).symm q).2) (e j (w, 0))) (gradVec G h (e j (w, 0))) =
        0 := by
    have hp0 : h (e j (w, 0)) = 0 :=
      (mul_eq_zero.1 (((he j).eq_zero_iff _ (hsrc hw.le)).2 hw)).resolve_left hσ0
    have hpt : e j (w, 0) ∈ (e j).target := (e j).map_source (hsrc hw.le)
    have hγp (i : Fin g) : e j (w, 0) ≠ γ i 1 := fun h1 => by
      by_cases hij : i = j
      · exact hwγ (hij ▸ h1)
      · obtain ⟨x, hx, hxi⟩ := (hrim i).superset (mem_range_self 1)
        exact disjoint_left.1 (hd hij) ⟨x, ⟨sphere_subset_closedBall hx.1, hx.2⟩, hxi⟩
          ⟨(w, 0), ⟨mem_closedBall_zero_iff.2 hw.le, rfl⟩, h1⟩
    obtain ⟨u, hu⟩ := (hrim j).subset ⟨(w, 0), ⟨mem_sphere_zero_iff_norm.2 hw, rfl⟩, rfl⟩
    have hb : e j (w, 0) ∉ Θ '' {v | 0 < σ * v 2} := fun h1 =>
      (hUe.subset h1).1.2 (by simp [hp0])
    obtain ⟨ψ, hψ, hψ0⟩ := exists_isSurfaceChart o hh hp0 (hreg _ hp0)
    have hN : 0 < ‖gradVec G h (e j (w, 0))‖ :=
      norm_pos_iff.2 (gradVec_ne_zero (hreg _ hp0))
    by_contra ha
    set a := inner ℝ (gradVec G (fun q => ((e j).symm q).2) (e j (w, 0)))
      (gradVec G h (e j (w, 0))) with ha'
    have h1 : ∀ᶠ q in 𝓝 (e j (w, 0)), ∀ v, 0 < σ * v 2 → Θ v = q →
        0 < a * inner ℝ (gradVec G (fun q => ((e j).symm q).2) (Θ v)) (fanVelocity G Θ v) := by
      refine eventually_of_notMem_fan hσ0 hχc hΘ hb (fun h1 => hoff _ hc j u
        (h1.symm.trans hu.symm)) fun x hx hxp => ?_
      have h2 := tendsto_fanVelocity hG hh hσ hψ hΘ (y := 0) (by simp) (hψ0 ▸ hγp)
        (hψ0 ▸ norm_pos_iff.1 hN) hx (hxp.trans hψ0.symm)
      have h3 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (e j (w, 0))) := hxp ▸
        (hΘ.1 x (show 0 ≤ σ * x 2 by rw [hx, mul_zero])).mono_left
          (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
      have h4 := (((continuousAt_gradVec hG ((contMDiffAt_symm_snd (he j) hpt).of_le
        (by simp))).tendsto.comp h3).inner h2).const_mul a
      have h5 : 0 < a * inner ℝ (gradVec G (fun q => ((e j).symm q).2) (e j (w, 0)))
          (unitNormal G h (ψ 0)) := by
        rw [hψ0, unitNormal, real_inner_smul_right, ← ha', mul_left_comm]
        exact mul_pos (inv_pos.2 hN) (mul_self_pos.2 ha)
      filter_upwards [h4.eventually (lt_mem_nhds h5), self_mem_nhdsWithin] with v hv hv0
      rw [real_inner_smul_right, mul_left_comm] at hv
      exact (mul_pos_iff_of_pos_left (inv_pos.2 (norm_pos_iff.2
        (fanVelocity_ne_zero (hΘ.2.2.2.1 v hv0).1)))).1 hv
    -- an inner point of the disc
    have h2 := (((e j).continuousAt (hsrc hw.le)).eventually h1).eventually_nhds
    have h3 : Tendsto (fun r : ℝ => ((r : ℂ) * w, (0 : ℝ))) (𝓝[<] 1) (𝓝 (w, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 1 _ (by simp))
    obtain ⟨r, hr, hr0⟩ := ((h3.eventually h2).and (Ioo_mem_nhdsLT one_pos)).exists
    have hrw : ‖(r : ℂ) * w‖ < 1 := by
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.1.le]
      exact hr0.2
    have hrp : 0 < σ * h (e j (r * w, 0)) := ((he j).pos_iff _ (hsrc hrw.le)).2 hrw
    have hne {q : M} (hq : h q = 0) : e j (r * w, 0) ≠ q := fun h4 => by
      rw [h4, hq, mul_zero] at hrp
      exact lt_irrefl _ hrp
    have hrt := (e j).map_source (hsrc hrw.le)
    have h4 := eventually_symm_snd_eq_zero_iff (continuous_const.mul hh.continuous) he hd hUe j hrw
    obtain ⟨m, hm, h5⟩ := exists_le_mul_inner_disc hσ hG hG hχc hΘ hrp.not_ge
      (hne (apply_eq_zero_of_mem hχ (by simp))) (fun i => hne (h0γ i 1))
      (h4.self_of_nhds.1 (by rw [(e j).left_inv (hsrc hrw.le)]))
      ((contMDiffAt_symm_snd (he j) hrt).of_le (by simp)) (mfderiv_symm_snd_ne_zero (he j) hrt) h4
    -- a point on the wrong side
    have h6 : Tendsto (fun δ : ℝ => ((r : ℂ) * w, -(δ * (σ * a)))) (𝓝[>] 0)
        (𝓝 ((r : ℂ) * w, 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    obtain ⟨δ, ⟨⟨h7, h8⟩, h9, h10⟩, hδ⟩ := ((h6.eventually ((hr.and ((e j).open_source.mem_nhds
      (hsrc hrw.le))).and (((e j).continuousAt (hsrc hrw.le)).eventually (h4.and h5)))).and
        self_mem_nhdsWithin).exists
    rw [(e j).left_inv h8] at h9 h10
    obtain ⟨v, hv, hvq⟩ := not_not.1 fun h11 =>
      neg_ne_zero.2 (mul_ne_zero (ne_of_gt hδ) (mul_ne_zero hσ0 ha)) (h9.2 h11)
    have h11 := h7 v hv hvq
    have h12 := (by positivity : 0 ≤ m * |-(δ * (σ * a))| * ‖fanVelocity G Θ v‖).trans
      (h10 v hv hvq)
    rw [← hvq] at h12
    refine h12.not_gt (lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hδ h11)))
    linear_combination (-(δ * (a * inner ℝ (gradVec G (fun q => ((e j).symm q).2) (Θ v))
      (fanVelocity G Θ v)))) * hσσ
  -- the base point
  obtain ⟨⟨w, s⟩, ⟨hw, hs⟩, hwγ⟩ := (hrim j).superset (mem_range_self 1)
  obtain rfl : s = 0 := hs
  have hf : Continuous fun u : Circle => inner ℝ (gradVec G (fun q => ((e j).symm q).2)
      (e j ((u : ℂ), 0))) (gradVec G h (e j ((u : ℂ), 0))) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    have h1 := hsrc u.norm_coe.le
    have h2 : ContinuousAt (fun u : Circle => e j ((u : ℂ), 0)) u :=
      ((e j).continuousAt h1).comp (f := fun u : Circle => ((u : ℂ), (0 : ℝ))) (by fun_prop)
    exact (ContinuousAt.comp (f := fun u : Circle => e j ((u : ℂ), 0)) (continuousAt_gradVec hG
      ((contMDiffAt_symm_snd (he j) ((e j).map_source h1)).of_le (by simp))) h2).inner
        ((continuous_gradVec hG hh).continuousAt.comp h2)
  have : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, fun h1 => by
    have h2 := congrArg (fun u : Circle => (u : ℂ)) h1
    norm_num [Circle.coe_exp, Complex.exp_pi_mul_I, Complex.ext_iff] at h2⟩⟩
  let u₀ : Circle := ⟨w, hw⟩
  have h1 := hf.ext_on (dense_compl_singleton u₀) continuous_const fun (u : Circle) hu =>
    key u.norm_coe fun h1 => hu (Subtype.ext (congrArg Prod.fst ((e j).injOn (hsrc u.norm_coe.le)
      (hsrc u₀.norm_coe.le) (h1.trans hwγ.symm))))
  exact congrFun h1 ⟨z, mem_sphere_zero_iff_norm.2 hz⟩

/-- **The normal of the surface is tangent to the discs** along their rims, seen in any framing. -/
theorem inner_normalSeen_rim (hσ : σ = 1 ∨ σ = -1) (hG : IsFraming o G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    (j : Fin g) {z : ℂ} (hz : ‖z‖ = 1) :
    inner ℝ (gradVec E (fun q => ((e j).symm q).2) (e j (z, 0)))
      (normalSeen E G (fun p => σ * h p) (e j (z, 0))) = 0 := by
  rw [normalSeen, real_inner_smul_right, inner_gradVec_symm (F := G), LinearEquiv.symm_apply_apply,
    gradVec_const_mul G (hh.mdifferentiableAt (by simp)), real_inner_smul_right,
    inner_gradVec_rim hσ hG hh hreg hχ hoff hΘ he hrim hd hUe j hz, mul_zero, mul_zero]

end FurtherProofs.KuperbergFramed
