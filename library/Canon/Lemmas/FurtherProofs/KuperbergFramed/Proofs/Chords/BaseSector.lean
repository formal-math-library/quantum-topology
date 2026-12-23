/-
The first vector of a framing near the base point of a circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BaseGrowth
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimNormals

/-!
# The sector at a base point

Near the base point of a circle the first vector of a framing is not between the opposite of the fan
and a field which points away from the disc.

## Main results

* `FurtherProofs.KuperbergFramed.exists_fan_sector`: the field.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity frameGradient_sq)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {E G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The gradient of a function which vanishes on a half of a plane of a chart. -/
theorem gradVec_eq_of_half_plane {φ : OpenPartialHomeomorph M VecThree}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : M} (hx : x ∈ φ.source) {f s : M → ℝ}
    (hf : DifferentiableAt ℝ (f ∘ φ.symm) (φ x)) (hs : ∀ᶠ y in 𝓝 x, φ y 0 = s y)
    (h0 : φ x 0 = 0) (h1 : φ x 1 = 0)
    (hf0 : ∀ᶠ y in 𝓝 (φ x), y 0 = 0 → 0 < y 1 → (f ∘ φ.symm) y = 0) :
    gradVec G f x = fderiv ℝ (f ∘ φ.symm) (φ x) (EuclideanSpace.single 0 1) • gradVec G s x := by
  have hφx : MDifferentiableAt (𝓡 3) (𝓡 3) φ x := ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
    (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have key : ∀ {k : VecThree → ℝ} {k' : M → ℝ}, DifferentiableAt ℝ k (φ x) →
      (∀ᶠ y in 𝓝 x, k (φ y) = k' y) → ∀ i, gradVec G k' x i =
        fderiv ℝ k (φ x) (mfderiv (𝓡 3) (𝓡 3) φ x (G x (EuclideanSpace.single i 1))) :=
    fun {k k'} hk hkk i => by
      have h2 := ((mdifferentiableAt_iff_differentiableAt.2 hk).hasMFDerivAt.comp x
        hφx.hasMFDerivAt).congr_of_eventuallyEq (hkk.mono fun y hy => hy.symm)
      rw [gradVec_apply, frameGradient, h2.mfderiv, mfderiv_eq_fderiv]
      rfl
  ext i
  refine (key hf ((φ.eventually_left_inverse hx).mono fun y hy => congrArg f hy) i).trans
    ((fderiv_eq_of_half_plane hf h0 h1 hf0 _).trans ?_)
  rw [PiLp.smul_apply, smul_eq_mul, mul_comm,
    key (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt hs, ContinuousLinearMap.fderiv]
  rfl

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The sector at a base point.** Near a base point the first vector is not between the opposite
of the fan and a field `a` which points away from the disc; along the circle `a` is tangent to the
surface and orthogonal to the circle. -/
theorem exists_fan_sector (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E) (hG : IsFraming o G)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart (fun p => σ * h p) (e j))
    (hrim : ∀ j, e j '' (sphere 0 1 ×ˢ {0}) = range (γ j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j)))
    (hUe : Θ '' {v | 0 < σ * v 2} =
      ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ ⋃ j, meridianDisc (e j))
    {W : M → VecThree}
    (hW : ∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ W (Θ v) = (c * σ) • fanVelocity E Θ v)
    (j : Fin g) :
    ∃ a : M → VecThree, (∀ᶠ q in 𝓝 (γ j 1), ContinuousAt a q ∧
      0 < inner ℝ (gradVec E (fun q => ((e j).symm q).2) q) (a q) ∧
      (q ∈ Θ '' {v | 0 < σ * v 2} → ∀ c d : ℝ, 0 ≤ c → 0 ≤ d * ((e j).symm q).2 →
        (E q).symm (G q (EuclideanSpace.single 0 1)) ≠ c • W q + d • a q)) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), inner ℝ (gradVec E h (γ j (Circle.exp τ))) (a (γ j (Circle.exp τ))) = 0 ∧
        inner ℝ ((G (γ j (Circle.exp τ))).symm (E (γ j (Circle.exp τ)) (a (γ j (Circle.exp τ)))))
          (frameVelocity G (γ j) τ) = 0 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hc : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_one, Fin.sum_univ_three]
    simp [div_pow, sq σ, hσσ]
    norm_num
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p => σ * h p := contMDiff_const.mul hh
  -- the circle on the rim of the disc
  have hγ (u : Circle) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z, (0 : ℝ)) ∈ (e j).source ∧ e j (z, 0) = γ j u := by
    obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, hzu⟩ := (hrim j).superset (mem_range_self u)
    obtain rfl : r = 0 := hr
    exact ⟨z, mem_sphere_zero_iff_norm.1 hz, (he j).disc_subset ⟨sphere_subset_closedBall hz, rfl⟩,
      hzu⟩
  have hγ0 (u : Circle) : h (γ j u) = 0 := by
    obtain ⟨z, hz, hzs, hzu⟩ := hγ u
    exact hzu ▸ (mul_eq_zero.1 (((he j).eq_zero_iff _ hzs).2 hz)).resolve_left hσ0
  have hγs (u : Circle) : ((e j).symm (γ j u)).2 = 0 := by
    obtain ⟨z, hz, hzs, hzu⟩ := hγ u
    rw [← hzu, (e j).left_inv hzs]
  have hγn (u : Circle) : inner ℝ (gradVec G (fun q => ((e j).symm q).2) (γ j u))
      (gradVec G h (γ j u)) = 0 := by
    obtain ⟨z, hz, hzs, hzu⟩ := hγ u
    exact hzu ▸ inner_gradVec_rim hσ hG hh hreg hχ hoff hΘ he hrim hd hUe j hz
  have hpD : γ j 1 ∈ meridianDisc (e j) := by
    obtain ⟨z, hz, hzs, hzu⟩ := hγ 1
    exact ⟨(z, 0), ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩, hzu⟩
  have hU := eventually_mem_iff_of_mem_meridianDisc he hd hUe hpD
  obtain ⟨-, -, -, -, ⟨D, hD, -⟩, -⟩ := id hΘ
  have hγc : Continuous (γ j) :=
    ((hD j).1.continuous.comp (continuous_subtype_val.subtype_mk fun u : Circle =>
      mem_closedBall_zero_iff.2 u.norm_coe.le)).congr fun u => (hD j).2.2.2.1 _ u rfl
  set p := γ j 1
  have hp0 : σ * h p = 0 := by rw [hγ0, mul_zero]
  obtain ⟨φ, hφ, hpφ, hφt, hφx⟩ := exists_rimChart hk (he j) hpD hp0 fun h0 =>
    smul_ne_zero hσ0 (hreg _ (hγ0 1))
      ((const_smul_mfderiv (hh.mdifferentiableAt (by simp)) σ).symm.trans h0)
  have hBS : ∀ᶠ x in 𝓝 p, x ∈ {p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0} ↔ 0 < φ x 1 := by
    filter_upwards [φ.open_source.mem_nhds hpφ] with x hx
    rw [(hφx x hx).2]
    exact ⟨fun h1 => not_le.1 h1.2, fun h1 => ⟨h1.le, h1.not_ge⟩⟩
  have hU' : ∀ᶠ x in 𝓝 p, x ∈ Θ '' {v | 0 < σ * v 2} ↔ 0 < φ x 1 ∧ φ x 0 ≠ 0 := by
    filter_upwards [φ.open_source.mem_nhds hpφ, hU] with x hx hxU
    rw [hxU, (hφx x hx).1, (hφx x hx).2]
  obtain ⟨f, hf, hg, hg', hg0, hfan⟩ := exists_equation_of_isFan hσ0
    hχ.1.continuous.continuousAt hΘ j (fun h1 => ((hU'.self_of_nhds.1 h1).2 (by
      rw [(hφx p hpφ).1, hγs]))) (fun h1 => hoff _ hc j 1 h1.symm) hφ hpφ hBS hU'
  -- the gradient of the equation
  have hφ0 : φ p 0 = 0 := (hφx p hpφ).1.trans (hγs 1)
  have hφ1 : φ p 1 = 0 := (hφx p hpφ).2.trans hp0
  have hgrad : ∀ᶠ x in 𝓝 p, φ x 0 = 0 → φ x 1 = 0 → gradVec G f x =
      fderiv ℝ (f ∘ φ.symm) (φ x) (EuclideanSpace.single 0 1) •
        gradVec G (fun q => ((e j).symm q).2) x := by
    have h1 : ∀ᶠ y in 𝓝 (φ p), DifferentiableAt ℝ (f ∘ φ.symm) y :=
      ((hg.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
        hy.differentiableAt (by simp)
    filter_upwards [φ.open_source.mem_nhds hpφ, (φ.continuousAt hpφ).eventually
      (h1.and hg0.eventually_nhds)] with x hx hx' h0 h1
    exact gradVec_eq_of_half_plane hφ hx hx'.1 (by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy using (hφx y hy).1) h0 h1 hx'.2
  set μ := fderiv ℝ (f ∘ φ.symm) (φ p) (EuclideanSpace.single 0 1)
  have hμ : μ ≠ 0 := fun h0 => hg' (ContinuousLinearMap.ext fun v =>
    (fderiv_eq_of_half_plane (hg.differentiableAt (by simp)) hφ0 hφ1 hg0 v).trans
      (mul_eq_zero_of_right _ h0))
  have hsign := (φ.continuousAt hpφ).eventually (eventually_mul_pos_of_half_plane
    (hg.of_le (by simp)) hg' hφ0 hφ1 hg0)
  have hf1 : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 f q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (by simp))
  have hT : Continuous fun q : M × VecThree => (E q.1).symm (G q.1 q.2) :=
    hE.continuous_symm.comp hG.1
  let a : M → VecThree := fun q => (E q).symm (G q (μ • gradVec G f q))
  have ha : ∀ᶠ q in 𝓝 p, ContinuousAt a q := hf1.mono fun q hq =>
    hT.continuousAt.comp (f := fun q => (q, μ • gradVec G f q))
      (continuousAt_id.prodMk ((continuousAt_gradVec hG hq).const_smul μ))
  have haG (k : M → ℝ) (q : M) : inner ℝ (gradVec E k q) (a q) =
      μ * inner ℝ (gradVec G k q) (gradVec G f q) := by
    rw [inner_gradVec_symm (F := G), LinearEquiv.symm_apply_apply, real_inner_smul_right]
  refine ⟨a, ?_, ?_⟩
  · have h1 : 0 < inner ℝ (gradVec E (fun q => ((e j).symm q).2) p) (a p) := by
      rw [haG, hgrad.self_of_nhds hφ0 hφ1, real_inner_smul_right, ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hμ) (real_inner_self_pos.2 (gradVec_ne_zero
        (mfderiv_symm_snd_ne_zero (he j) (hφt hpφ))))
    have h2 := ((continuousAt_gradVec hE ((contMDiffAt_symm_snd (he j) (hφt hpφ)).of_le
      (by simp))).inner ha.self_of_nhds).eventually (lt_mem_nhds h1)
    filter_upwards [ha, h2, hsign, hf1, hU, hfan, φ.open_source.mem_nhds hpφ]
      with q hq hq2 hqs hqf hqU hqfan hqφ
    refine ⟨hq, hq2, fun hqΘ c d hc0 hd0 heq => ?_⟩
    obtain ⟨hq0, hqs0⟩ := hqU.1 hqΘ
    obtain ⟨v, hv, rfl⟩ := hqΘ
    obtain ⟨c', hc', hcW⟩ := hW v hv
    have h3 := hqs ((hφx _ hqφ).1 ▸ hqs0) ((hφx _ hqφ).2 ▸ hq0)
    rw [(hφx _ hqφ).1, comp_apply, φ.left_inv hqφ] at h3
    have hf0 : f (Θ v) ≠ 0 := fun h4 => by
      rw [h4, mul_zero, mul_zero] at h3
      exact lt_irrefl _ h3
    have h4 : gradVec G (f ^ 2) (Θ v) = (2 * f (Θ v)) • gradVec G f (Θ v) :=
      congrArg (WithLp.toLp 2) (frameGradient_sq G (hqf.mdifferentiableAt (by simp)))
    refine (hqfan v hv rfl).2 (c * c') (d * μ / (2 * f (Θ v))) (by positivity) ?_ ?_
    · have h5 : d * μ / (2 * f (Θ v)) = d * ((e j).symm (Θ v)).2 *
          (μ * (((e j).symm (Θ v)).2 * f (Θ v))) / (2 * (((e j).symm (Θ v)).2 * f (Θ v)) ^ 2) := by
        field_simp
      exact h5 ▸ div_nonneg (mul_nonneg hd0 h3.le) (by positivity)
    · rw [h4, smul_smul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hf0)]
      have h5 := congrArg (fun w => (G (Θ v)).symm (E (Θ v) w)) heq
      simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, hcW, map_add, map_smul,
        a, fanVelocity] at h5
      rw [h5, fanVelocity, smul_smul, smul_smul, mul_assoc]
  · have hτ : Tendsto (fun τ : ℝ => γ j (Circle.exp τ)) (𝓝 0) (𝓝 p) :=
      Continuous.tendsto' (hγc.comp Circle.exp.continuous) 0 _ (by simp [p])
    filter_upwards [hτ.eventually (hgrad.and (φ.open_source.mem_nhds hpφ))] with τ hx
    have h1 := hx.1 ((hφx _ hx.2).1.trans (hγs _)) ((hφx _ hx.2).2.trans (by rw [hγ0, mul_zero]))
    refine ⟨?_, ?_⟩
    · rw [haG, h1, real_inner_smul_right, real_inner_comm, hγn, mul_zero, mul_zero]
    · simp only [a]
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, h1, smul_smul,
        real_inner_smul_left, real_inner_comm, frameVelocity, ← mfderiv_eq_inner_gradVec]
      refine mul_eq_zero_of_right _ ?_
      by_cases h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ : ℝ => γ j (Circle.exp τ)) τ
      · have h3 := mfderiv_comp_apply τ ((contMDiffAt_symm_snd (he j) (hφt hx.2)).mdifferentiableAt
          (by simp)) h2 (1 : ℝ)
        refine h3.symm.trans ?_
        rw [show (fun q => ((e j).symm q).2) ∘ (fun τ : ℝ => γ j (Circle.exp τ)) = fun _ => 0 from
          funext fun u => hγs _, mfderiv_const]
        rfl
      · rw [mfderiv_zero_of_not_mdifferentiableAt h2]
        exact map_zero _

end FurtherProofs.KuperbergFramed
