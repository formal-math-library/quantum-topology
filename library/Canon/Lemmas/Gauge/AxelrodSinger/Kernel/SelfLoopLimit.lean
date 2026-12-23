/-
The limit at the diagonal of the contraction of a polar kernel.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.SelfLoop

/-!
# The limit at the diagonal of the contraction of a polar kernel

On pairs of vectors at two nearby points which differ, in a chart, by a multiple of the distance
of the points, the contraction of a polar kernel with the bracket tends to that of its diagonal
part: in polar coordinates such vectors stay bounded, and at depth zero the value forgets both
the direction and the component along it.

## Main results

* `Gauge.AxelrodSinger.IsPolarKernel.tendsto_contraction`.
-/

open Set Module Filter Asymptotics
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) univ}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The quotient by the distance of a function which is of the order of the distance is
eventually bounded. -/
private theorem exists_norm_inv_smul_le {α : Type*} {l : Filter α} {f Δ : α → E₃}
    (hf : f =O[l] Δ) : ∃ c, ∀ᶠ y in l, ‖‖Δ y‖⁻¹ • f y‖ ≤ c := by
  obtain ⟨c, hc⟩ := hf.bound
  refine ⟨|c|, hc.mono fun y hy => ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rcases eq_or_ne ‖Δ y‖ 0 with h | h
  · rw [h, div_zero]
    exact abs_nonneg _
  · rw [div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
    exact hy.trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))

/-- **The contraction of a polar kernel tends to that of its diagonal part** on pairs of vectors
whose difference in the chart is of the order of the distance of the points. -/
theorem IsPolarKernel.tendsto_contraction (hL : IsPolarKernel Θ B τ hτ L ρ) {U : Set M}
    {s : M → P.E} (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U)
    (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (i : Fin (finrank ℝ E)) (v w : E₃)
    (v' w' : M → E₃)
    (hv : (fun y => v' y - v) =O[𝓝[≠] x] fun y => extChartAt (𝓡 3) x y - extChartAt (𝓡 3) x x)
    (hw : (fun y => w' y - w) =O[𝓝[≠] x] fun y => extChartAt (𝓡 3) x y - extChartAt (𝓡 3) x x) :
    Tendsto (fun y => ∑ c, ∑ d, structureConstant I (G := G) B b i c d *
        kernelComponent L s (b c) (b d) (x, y)
          ![(v, tangentCoordChange (𝓡 3) x y y (v' y)), (w, tangentCoordChange (𝓡 3) x y y (w' y))])
      (𝓝[≠] x)
      (𝓝 (∑ c, ∑ d, structureConstant I (G := G) B b i c d * ρ (s x) ![v, w] (b c) (b d))) := by
  have : LieGroup I (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact LieGroup.of_le (I := I) (n := ∞) (WithTop.coe_le_coe.2 le_top)
  choose F hFc hFpos hFzero using fun c d => hL.boundary x U s hs (b c) (b d)
  set e := extChartAt (𝓡 3) x
  set z₀ : E₃ := e x with hz₀
  let Δ : M → E₃ := fun y => e y - z₀
  let pt : M → E₃ × E₃ × E₃ := fun y =>
    (‖Δ y‖⁻¹ • Δ y, ‖Δ y‖⁻¹ • (v' y - v), ‖Δ y‖⁻¹ • (w' y - w))
  obtain ⟨cv, hcv⟩ := exists_norm_inv_smul_le hv
  obtain ⟨cw, hcw⟩ := exists_norm_inv_smul_le hw
  let K : Set (E₃ × E₃ × E₃) :=
    Metric.sphere 0 1 ×ˢ Metric.closedBall 0 cv ×ˢ Metric.closedBall 0 cw
  have hK : IsCompact K :=
    (isCompact_sphere _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hsrc : ∀ᶠ y in 𝓝[≠] x, y ∈ e.source ∧ y ∈ U ∧ Δ y ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := 𝓡 3) x),
      nhdsWithin_le_nhds (hs.1.mem_nhds hx), self_mem_nhdsWithin] with y hy hyU hne
    exact ⟨hy, hyU, sub_ne_zero.2 fun h => hne (e.injOn hy (mem_extChartAt_source x) h)⟩
  have hptK : ∀ᶠ y in 𝓝[≠] x, pt y ∈ K := by
    filter_upwards [hsrc, hcv, hcw] with y hy h1 h2
    exact ⟨mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy.2.2),
      mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
  have hΔ : Tendsto (fun y => ‖Δ y‖) (𝓝[≠] x) (𝓝 0) := by
    have h : Tendsto Δ (𝓝[≠] x) (𝓝 (z₀ - z₀)) :=
      ((continuousAt_extChartAt (I := 𝓡 3) x).sub continuousAt_const).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [sub_self] at h
    simpa using h.norm
  -- the value in polar coordinates
  let Z : ℝ × E₃ × E₃ × E₃ → ℝ := fun a => ∑ c, ∑ d, structureConstant I (G := G) B b i c d *
    F c d (z₀, a.1, a.2.1) ![((v, 0, a.2.2.1) : PolarSpace), ((w, 0, a.2.2.2) : PolarSpace)]
  let S : Set (ℝ × E₃ × E₃ × E₃) := {a | ((z₀, a.1, a.2.1) : PolarSpace) ∈ chartPairDomain x U}
  have hZ : ContinuousOn Z S := by
    refine continuousOn_finsetSum _ fun c _ => continuousOn_finsetSum _ fun d _ => ?_
    refine continuousOn_const.mul ?_
    have hg : ContinuousOn (fun a : ℝ × E₃ × E₃ × E₃ => F c d (z₀, a.1, a.2.1)) S :=
      (hFc c d).continuousOn.comp (by fun_prop) fun a ha => ha
    have happ : Continuous fun p : (PolarSpace [⋀^Fin 2]→L[ℝ] ℝ) × (Fin 2 → PolarSpace) =>
        p.1 p.2 :=
      continuous_eval
    refine happ.comp_continuousOn (hg.prodMk (Continuous.continuousOn (continuous_pi fun j => ?_)))
    fin_cases j
    · exact continuous_const.prodMk (continuous_const.prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    · exact continuous_const.prodMk (continuous_const.prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hzero : ∀ u d₁ d₂ : E₃, u ≠ 0 → (0, u, d₁, d₂) ∈ S ∧ Z (0, u, d₁, d₂) =
      ∑ c, ∑ d, structureConstant I (G := G) B b i c d * ρ (s x) ![v, w] (b c) (b d) := by
    intro u d₁ d₂ hu
    set q : PolarSpace := (z₀, 0, u)
    have hcp : chartPair x q = (x, x) := by simp [chartPair, q, Manifold.polarMap, z₀, e]
    have hq : q ∈ chartPairDomain x U := by
      refine ⟨mem_extChartAt_target x, ?_, ?_, ?_, hu⟩
      · simp [q, Manifold.polarMap, z₀, e]
      · rw [hcp]; exact hx
      · rw [hcp]; exact hx
    refine ⟨hq, ?_⟩
    set Ω := angularForm (fun q => Manifold.framedDirection x τ (q.1, q.2.2))
      (polarConnection hτ x) q ![((v, 0, d₁) : PolarSpace), ((w, 0, d₂) : PolarSpace)]
    have hdiag : ∀ c, structureConstant I (G := G) B b i c c = 0 := fun c => by
      linarith [structureConstant_swap (G := G) (B := B) (I := I) b i c c]
    have hval : ∀ c d, F c d q ![((v, 0, d₁) : PolarSpace), ((w, 0, d₂) : PolarSpace)] =
        ρ (s x) ![v, w] (b c) (b d) - (if c = d then 1 else 0) * Ω := by
      intro c d
      rw [hFzero c d q hq rfl (v, 0, d₁) (w, 0, d₂) rfl rfl, hcp, hb,
        tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x),
        tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 3) x)]
    show ∑ c, ∑ d, _ * F c d q _ = _
    simp only [hval, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hdiag, sub_zero]
  have hline : ∀ y, y ∈ e.source → Δ y ≠ 0 →
      (Manifold.polarMap ((z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y) : PolarSpace)).2 = e y := fun y _ hy => by
    show z₀ + ‖Δ y‖ • ‖Δ y‖⁻¹ • Δ y = e y
    rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
    simp [Δ]
  have hpoint : ∀ᶠ y in 𝓝[≠] x, (‖Δ y‖, pt y) ∈ S ∧ Z (‖Δ y‖, pt y) =
      ∑ c, ∑ d, structureConstant I (G := G) B b i c d * kernelComponent L s (b c) (b d) (x, y)
        ![(v, tangentCoordChange (𝓡 3) x y y (v' y)),
          (w, tangentCoordChange (𝓡 3) x y y (w' y))] := by
    filter_upwards [hsrc] with y hy
    obtain ⟨hye, hyU, hne⟩ := hy
    set q : PolarSpace := (z₀, ‖Δ y‖, ‖Δ y‖⁻¹ • Δ y)
    have hcp : chartPair x q = (x, y) := by
      refine Prod.ext ?_ ?_
      · simp [chartPair, q, Manifold.polarMap, z₀, e]
      · show e.symm (Manifold.polarMap q).2 = y
        rw [hline y hye hne, e.left_inv hye]
    have hq : q ∈ chartPairDomain x U :=
      ⟨mem_extChartAt_target x, by rw [hline y hye hne]; exact e.map_source hye,
        by rw [hcp]; exact hx, by rw [hcp]; exact hyU,
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hne)) hne⟩
    refine ⟨hq, Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_⟩
    show F c d q _ = _
    rw [hFpos c d q hq (norm_pos_iff.2 hne)]
    show kernelComponent L s (b c) (b d) (chartPair x q) _ = _
    rw [hcp]
    refine congrArg (kernelComponent L s (b c) (b d) (x, y)) (funext fun j => ?_)
    refine (mfderiv_chartPair x hq.1 hq.2.1 _).trans ?_
    rw [hcp]
    have harg : ∀ a b : E₃, a + (q.2.1 • ‖Δ y‖⁻¹ • (b - a) + (0 : ℝ) • q.2.2) = b := fun a b => by
      show a + (‖Δ y‖ • ‖Δ y‖⁻¹ • (b - a) + (0 : ℝ) • q.2.2) = b
      rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hne), zero_smul, add_zero, add_sub_cancel]
    fin_cases j
    · exact Prod.ext (tangentCoordChange_self (v := v) (mem_extChartAt_source (I := 𝓡 3) x))
        (congrArg (tangentCoordChange (𝓡 3) x y y) (harg v (v' y)))
    · exact Prod.ext (tangentCoordChange_self (v := w) (mem_extChartAt_source (I := 𝓡 3) x))
        (congrArg (tangentCoordChange (𝓡 3) x y y) (harg w (w' y)))
  refine Tendsto.congr' (hpoint.mono fun y h => h.2)
    ((tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 h𝒰 => ?_)
  obtain ⟨p, hp, hlim⟩ := hK.ultrafilter_le_nhds (𝒰.map pt)
    (le_principal_iff.2 (h𝒰 hptK))
  have hp1 : p.1 ≠ 0 := fun h => by simpa [h] using hp.1
  obtain ⟨hpS, hpZ⟩ := hzero p.1 p.2.1 p.2.2 hp1
  rw [← hpZ]
  have ht : Tendsto (fun y => (‖Δ y‖, pt y)) 𝒰 (𝓝[S] (0, p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hΔ.mono_left h𝒰).prodMk_nhds hlim,
      h𝒰 (hpoint.mono fun y h => h.1)⟩
  exact (hZ (0, p) hpS).tendsto.comp ht

end Gauge.AxelrodSinger

end
