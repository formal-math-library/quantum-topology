/-
The direction of a fan near a curve on the Heegaard surface.
-/
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanNormal

/-!
# The direction of a fan near a curve on the surface

A fan of a handlebody is an open embedding of the half space, so its direction is a continuous
function of the point of the handlebody. Near a compact curve on the Heegaard surface, off the base
points and the singular point of the combing, it is close to the normal.

## Main results

* `FurtherProofs.KuperbergFramed.eventually_mem_of_isFan`,
  `FurtherProofs.KuperbergFramed.continuousAt_fanVelocity`: continuity.
* `FurtherProofs.KuperbergFramed.eventually_of_isFan`: near a point of the surface.
* `FurtherProofs.KuperbergFramed.eventually_forall_of_isFan`: near a compact curve.
-/

open Set Filter Kuperberg Manifold
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- The tangent map of a function which is continuously differentiable near a point is continuous
there. -/
theorem continuousAt_tangentMap {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {f : M → M'} {p : TangentBundle I M} (hf : ContMDiffAt I I' 1 f p.1) :
    ContinuousAt (tangentMap I I' f) p := by
  obtain ⟨u, hu, hfu⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hf
  have hU : Bundle.TotalSpace.proj ⁻¹' interior u ∈ 𝓝 p :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 hu)
  refine (((hfu.mono interior_subset).continuousOn_tangentMapWithin le_rfl
    isOpen_interior.uniqueMDiffOn).continuousAt hU).congr ?_
  filter_upwards [hU] with q hq
  exact tangentMapWithin_eq_tangentMap (isOpen_interior.uniqueMDiffOn _ hq)
    ((hfu.contMDiffAt (mem_interior_iff_mem_nhds.1 hq)).mdifferentiableAt (by simp))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {e Θ : EuclideanSpace ℝ (Fin 3) → M} {B S : Set M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The points of the open half space. -/
theorem isOpen_half (σ : ℝ) : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < σ * v 2} :=
  isOpen_lt continuous_const
    (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of a fan is continuous. -/
theorem eventually_mem_of_isFan (hΘ : IsFan F B S γ σ e Θ) {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : 0 < σ * v₀ 2) {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : O ∈ 𝓝 v₀) :
    ∀ᶠ p in 𝓝 (Θ v₀), ∀ v, 0 < σ * v 2 → Θ v = p → v ∈ O := by
  obtain ⟨-, hsm, hinj, hbij, -⟩ := hΘ
  have h1 : map Θ (𝓝 v₀) = 𝓝 (Θ v₀) := map_nhds_eq_of_bijective_mfderiv
    (((hsm v₀ hv₀).contMDiffAt ((isOpen_half σ).mem_nhds hv₀)).of_le (by simp)) (hbij v₀ hv₀)
  have h2 : Θ '' (O ∩ {v | 0 < σ * v 2}) ∈ 𝓝 (Θ v₀) :=
    h1 ▸ image_mem_map (inter_mem hO ((isOpen_half σ).mem_nhds hv₀))
  filter_upwards [h2] with p hp v hv hvp
  obtain ⟨w, hw, rfl⟩ := hp
  rw [hinj hv hw.2 hvp]
  exact hw.1

/-- The velocity of a fan is continuous. -/
theorem continuousAt_fanVelocity (hF : IsFraming o F) (hΘ : IsFan F B S γ σ e Θ)
    {v₀ : EuclideanSpace ℝ (Fin 3)} (hv₀ : 0 < σ * v₀ 2) : ContinuousAt (fanVelocity F Θ) v₀ := by
  have h1 := continuousAt_tangentMap (I := 𝓡 3) (I' := 𝓡 3) (f := Θ)
    (p := ⟨v₀, EuclideanSpace.single 2 (1 : ℝ)⟩)
    (((hΘ.2.1 v₀ hv₀).contMDiffAt ((isOpen_half σ).mem_nhds hv₀)).of_le (by simp))
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      (⟨v, EuclideanSpace.single 2 (1 : ℝ)⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp (Continuous.prodMk_left _)
  exact hF.continuous_symm.continuousAt.comp (h1.comp (f := fun v : EuclideanSpace ℝ (Fin 3) =>
    (⟨v, EuclideanSpace.single 2 (1 : ℝ)⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    h2.continuousAt)

omit [IsManifold (𝓡 3) ∞ M] in
/-- What holds along a fan where it arrives at a point of the surface holds near this point, unless
the point is in the ball around the singular point of the combing. -/
theorem eventually_of_isFan [T2Space M] {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hσ : σ = 1 ∨ σ = -1) (hχ : Continuous χ)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    {b : M} (hb : h b = 0) (hball : b ∉ χ '' Metric.closedBall 0 1)
    {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ x, x 2 = 0 → Θ x = b → ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, P v) :
    ∀ᶠ p in 𝓝 b, ∀ v, 0 < σ * v 2 → Θ v = p → P v := by
  have hlim : ∀ᶠ v in comap Θ (𝓝 b) ⊓ 𝓟 {v | 0 < σ * v 2}, P v := by
    refine mem_iff_ultrafilter.2 fun u hu => ?_
    have hopen : ∀ᶠ v in (u : Filter (EuclideanSpace ℝ (Fin 3))), 0 < σ * v 2 :=
      le_principal_iff.1 (hu.trans inf_le_right)
    have hlim : Tendsto Θ u (𝓝 b) := tendsto_iff_comap.2 (hu.trans inf_le_left)
    obtain ⟨hc, -, -, -, ⟨d, -, -, hop, -⟩, hfar, -⟩ := id hΘ
    have hbd : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 ∈ u := by
      by_contra hout
      have h1 : ∀ᶠ v in (u : Filter (EuclideanSpace ℝ (Fin 3))), Θ v ∈
          χ '' Metric.closedBall 0 1 := by
        filter_upwards [hopen, Ultrafilter.compl_mem_iff_notMem.2 hout] with v hv hv2
        have hv2' : 2 ≤ ‖v‖ := by
          by_contra! h2
          exact hv2 (mem_closedBall_zero_iff.2 h2.le)
        exact ⟨_, mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall hσ
          (add_fanInversion_mem_startBall hv2')), (hfar v hv.le hv2').symm⟩
      exact hball (((isCompact_closedBall _ _).image hχ).isClosed.mem_of_tendsto hlim h1)
    obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) u (le_principal_iff.2 hbd)
    have hx' : (u : Filter (EuclideanSpace ℝ (Fin 3))) ≤ 𝓝[{v | 0 < σ * v 2}] x :=
      le_inf hx (le_principal_iff.2 hopen)
    have hx0 : 0 ≤ σ * x 2 := ge_of_tendsto (((continuous_const.mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).tendsto x).mono_left hx)
      (hopen.mono fun v hv => hv.le)
    have hΘx : Θ x = b := tendsto_nhds_unique
      (((hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)).mono_left hx')
      hlim
    refine hx' (hP x ?_ hΘx)
    by_contra hx2
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have h1 := (hop.subset (mem_image_of_mem Θ
      (show 0 < σ * x 2 from hx0.lt_of_ne' (mul_ne_zero hσ0 hx2)))).1.2
    rw [hΘx] at h1
    exact h1 (by simp [hb])
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 hlim)] with p hp v hv hvp
  exact hp v hvp hv

/-- **The direction of a fan near a compact curve on the surface.** -/
theorem eventually_forall_of_isFan [T2Space M] {χ χ' : EuclideanSpace ℝ (Fin 3) → M}
    (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hσ : σ = 1 ∨ σ = -1)
    (hχ : IsSurfaceChart o h χ) (hχ' : Continuous χ')
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ' (!₂[0, σ / 2, 0] + q)) Θ)
    {K : Set ℝ} (hK : IsCompact K) {c : ℝ → M} {P : ℝ × ℝ → M}
    (hP : ∀ θ ∈ K, Tendsto P (𝓝 (0, θ)) (𝓝 (c θ))) (hc : ∀ θ ∈ K, ∃ y, y 2 = 0 ∧ χ y = c θ)
    (hγ : ∀ θ ∈ K, ∀ j, c θ ≠ γ j 1) (hball : ∀ θ ∈ K, c θ ∉ χ' '' Metric.closedBall 0 1)
    (hN : ∀ θ ∈ K, gradVec F h (c θ) ≠ 0) {Q : (ℝ × M) × EuclideanSpace ℝ (Fin 3) → Prop}
    (hQ : ∀ θ ∈ K, ∀ᶠ x in 𝓝 ((θ, c θ), unitNormal F h (c θ)), Q x) :
    ∀ᶠ l in 𝓝 (0 : ℝ), ∀ θ ∈ K, ∀ v, 0 < σ * v 2 → Θ v = P (l, θ) →
      Q ((θ, Θ v), ‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) := by
  refine hK.eventually_forall_of_forall_eventually fun θ hθ => ?_
  obtain ⟨y, hy, hyc⟩ := hc θ hθ
  have h0 := hQ θ hθ
  rw [nhds_prod_eq] at h0
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h0
  have h1 := eventually_of_isFan hσ hχ' hΘ (hyc ▸ apply_eq_zero_of_mem hχ hy) (hball θ hθ)
    (P := fun v => pb (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)) fun x hx hxb => by
      have h2 := tendsto_fanVelocity hF hh hσ hχ hΘ hy (hyc ▸ hγ θ hθ) (hyc ▸ hN θ hθ) hx
        (hxb.trans hyc.symm)
      rw [hyc] at h2
      exact h2.eventually hb
  filter_upwards [(hP θ hθ).eventually h1,
    ((continuous_snd.tendsto (0, θ)).prodMk_nhds (hP θ hθ)).eventually ha] with x hx hxa v hv hvx
  exact hab (hvx ▸ hxa) (hx v hv hvx)

end FurtherProofs.KuperbergFramed
