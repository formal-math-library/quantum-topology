/-
A surface straightened at a transverse crossing.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Graph
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Straightening at a transverse crossing

With the notation of `Lasagna.exists_graph_of_transverse`, an isotopy supported in a given
neighbourhood of the crossing makes the surface near it a flat disc `q {‖ξ‖ < ρ} × {w}` with the
constant field `(0, c)`, and creates no new crossing.

## Main results

* `Lasagna.exists_isFixingIsotopy_straight`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Bundle Metric

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] [BoundarylessManifold I W] {q : ℂ × ℂ → W}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The surface straightened at a transverse crossing.** -/
theorem exists_isFixingIsotopy_straight (oS : Manifold.Orientation (𝓡∂ 2) S) {j : S → W}
    (hj : ContMDiff (𝓡∂ 2) I ∞ j) (hji : Injective j) {ν : S → TangentBundle I W}
    (hν : ContMDiff (𝓡∂ 2) I.tangent ∞ ν) (hνp : ∀ x, (ν x).proj = j x)
    (hνt : ∀ x (a : TangentSpace (𝓡∂ 2) x), ν x ≠ ⟨j x, mfderiv (𝓡∂ 2) I j x a⟩)
    (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ q) (hqi : Injective q) {h : W → F}
    (hh : ContMDiff I 𝓘(ℝ, F) ∞ h) (hhq : ∀ p, h (q p) = 0 ↔ p.1 = 0) {s : S}
    (hs : (𝓡∂ 2).IsInteriorPoint s) (hsq : j s ∈ range q) (hs0 : h (j s) = 0)
    (hd : Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, F) (fun x => h (j x)) s)) {N : Set W} (hN : IsOpen N)
    (hsN : j s ∈ N) :
    ∃ (ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W) (w c : ℂ) (ρ ε : ℝ) (G : Set W),
      IsFixingIsotopy ψ ∧ (∀ t, ∀ y ∉ N, ψ t y = y) ∧ 0 < ρ ∧ ρ * (‖w‖ + 1) ≤ 1 / 2 ∧ c ≠ 0 ∧
      (ε = 1 ∨ ε = -1) ∧ j s = q (0, w) ∧ IsOpen G ∧ G ⊆ N ∧ (∀ ξ : ℂ, ‖ξ‖ < ρ → q (ξ, w) ∈ G) ∧
      (∀ x, h (ψ 1 (j x)) = 0 → x = s ∨ ψ 1 (j x) = j x) ∧
      (∀ x, ψ 1 (j x) ∈ G → ∃ ξ : ℂ, ‖ξ‖ < ρ ∧ ψ 1 (j x) = q (ξ, w)) ∧
      ∀ ξ : ℂ, ‖ξ‖ < ρ → ∃ x, ψ 1 (j x) = q (ξ, w) ∧
        tangentMap I I (ψ 1) (ν x) = tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, w), ((0, c) : ℂ × ℂ)⟩ ∧
        ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x),
          b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun x) ∧
          tangentMap I I (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I j x (b 0)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, w), ((1, 0) : ℂ × ℂ)⟩ ∧
          tangentMap I I (ψ 1) ⟨j x, mfderiv (𝓡∂ 2) I j x (b 1)⟩ =
            tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨(ξ, w), (((ε : ℂ) * Complex.I, 0) : ℂ × ℂ)⟩ := by
  obtain ⟨V, O, z, μ, σ, ε, hV, h0V, hO, h0O, hON, hσ0, hz, hμ, hε, honly, hgr⟩ :=
    exists_graph_of_transverse oS hj hji hν hνp hνt hq hqi hh hhq hs hsq hs0 hd hN hsN
  have hjs : j s = q (0, z 0) := by rw [← hσ0]; exact (hgr 0 h0V).1
  set b : ℂ → ℂ := fun ξ => Manifold.graphNormalPart z ξ (μ ξ)
  have hdz : ContDiffOn ℝ ∞ (fderiv ℝ z) V := hz.fderiv_of_isOpen hV le_rfl
  have hb : ContDiffOn ℝ ∞ b V := hμ.snd.sub (hdz.clm_apply hμ.fst)
  have hb0 : b 0 ≠ 0 := (hgr 0 h0V).2.2.1
  -- a small disc
  obtain ⟨O₁, hO₁, η, hη, hsub⟩ : ∃ O₁ ∈ 𝓝 (0 : ℂ), ∃ η > 0, O₁ ×ˢ ball (z 0) η ⊆ O := by
    obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds h0O)
    obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 hO₂
    exact ⟨O₁, hO₁, η, hη, (prod_mono Subset.rfl hb).trans hsub⟩
  obtain ⟨δ, hδ, hδP⟩ : ∃ δ > 0, ∀ ξ ∈ ball (0 : ℂ) δ,
      ξ ∈ V ∧ ξ ∈ O₁ ∧ z ξ ∈ ball (z 0) η ∧ b 0 * (b ξ)⁻¹ ∈ Complex.slitPlane := by
    refine Metric.mem_nhds_iff.1 (inter_mem (hV.mem_nhds h0V) (inter_mem hO₁ (inter_mem
      ((hz.contDiffAt (hV.mem_nhds h0V)).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hη)) ?_)))
    have hc : ContinuousAt (fun ξ => b 0 * (b ξ)⁻¹) 0 := continuousAt_const.mul
      (((hb.contDiffAt (hV.mem_nhds h0V)).continuousAt).inv₀ hb0)
    exact hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (by simp [hb0]))
  set U : Set ℂ := ball 0 δ
  have hUV : U ⊆ V := fun ξ hξ => (hδP ξ hξ).1
  have hne : ∀ ξ ∈ U, b ξ ≠ 0 := fun ξ hξ => (hgr ξ (hUV hξ)).2.2.1
  let χ : ContDiffBump (0 : ℂ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  set C : Set ℂ := closedBall 0 (δ / 2)
  -- the new graph, field and logarithm of the change of the normal part
  set z' : ℂ → ℂ := fun ξ => z ξ + χ ξ • (z 0 - z ξ)
  set ℓ : ℂ → ℂ := fun ξ => χ ξ • Complex.log (b 0 * (b ξ)⁻¹)
  set μ' : ℂ → ℂ × ℂ := fun ξ => ((1 - χ ξ) • (μ ξ).1,
    fderiv ℝ z' ξ ((1 - χ ξ) • (μ ξ).1) + Complex.exp (ℓ ξ) * b ξ)
  have hχ : ContDiffOn ℝ ∞ (fun ξ => χ ξ) U := χ.contDiff.contDiffOn
  have hz' : ContDiffOn ℝ ∞ z' U :=
    (hz.mono hUV).add (hχ.smul (contDiffOn_const.sub (hz.mono hUV)))
  have hℓ : ContDiffOn ℝ ∞ ℓ U := hχ.smul fun ξ hξ =>
    ContDiffAt.comp_contDiffWithinAt (g := Complex.log) (f := fun w => b 0 * (b w)⁻¹) ξ
      ((Complex.contDiffAt_log (hδP ξ hξ).2.2.2).restrict_scalars ℝ)
      (contDiffWithinAt_const.mul ((hb.mono hUV ξ hξ).inv (hne ξ hξ)))
  have hm : ContDiffOn ℝ ∞ (fun ξ => (1 - χ ξ) • (μ ξ).1) U :=
    (contDiffOn_const.sub hχ).smul (hμ.fst.mono hUV)
  have hμ' : ContDiffOn ℝ ∞ μ' U :=
    hm.prodMk (((hz'.fderiv_of_isOpen isOpen_ball le_rfl).clm_apply hm).add
      ((Complex.contDiff_exp.comp_contDiffOn hℓ).mul (hb.mono hUV)))
  have hoff : ∀ ξ ∈ U \ C, z' ξ = z ξ ∧ μ' ξ = μ ξ ∧ ℓ ξ = 0 := by
    rintro ξ ⟨-, hξC⟩
    have hz0 : ∀ w ∈ Cᶜ, χ w = 0 := fun w hw => χ.zero_of_le_dist (by
      simp only [C, mem_compl_iff, mem_closedBall, not_le] at hw
      exact hw.le)
    have hev : z' =ᶠ[𝓝 ξ] z := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hξC] with w hw
      simp [z', hz0 w hw]
    refine ⟨hev.self_of_nhds, Prod.ext ?_ ?_, ?_⟩ <;>
      simp [μ', ℓ, b, hz0 ξ hξC, hev.fderiv_eq, Manifold.graphNormalPart]
  have hseg : ∀ ξ ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, (ξ, z ξ + t • (z' ξ - z ξ)) ∈ O := by
    intro ξ hξ t ht
    obtain ⟨-, hξO, hzη, -⟩ := hδP ξ (closedBall_subset_ball (by linarith) hξ)
    refine hsub ⟨hξO, ?_⟩
    have hts : t * χ ξ ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg ht.1 χ.nonneg, mul_le_one₀ ht.2 χ.nonneg χ.le_one⟩
    simpa [z', smul_smul, mul_assoc] using
      (convex_ball (z 0) η).add_smul_sub_mem hzη (mem_ball_self hη) hts
  obtain ⟨Θ, C', hC', hC'U, hΘ, hev⟩ := Manifold.exists_supportedFamily_graphShear isOpen_ball
    (hz.mono hUV) hz' (hμ.mono hUV) hμ' hℓ hne
    (fun ξ _ => by simp [μ', b, Manifold.graphNormalPart]) (isCompact_closedBall _ _)
    (closedBall_subset_ball (by linarith)) hoff hO hseg
  have hΘO : Manifold.IsSupportedFamily O Θ := hΘ.mono inter_subset_left
  obtain ⟨-, -, -, K, hK, hKO, hid⟩ := id hΘ
  obtain ⟨ψ, hψ, hfix, hon⟩ := hΘO.exists_isFixingIsotopy hO (fun p _ => hq p) hqi.injOn
    fun p _ => BoundarylessManifold.isInteriorPoint
  have hqO : IsOpen (q '' O) := hq.isLocalHomeomorph.isOpenMap O hO
  -- the differential through the chart
  have htm : ∀ p ∈ O, ∀ v : ℂ × ℂ, tangentMap I I (ψ 1) (tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨p, v⟩) =
      tangentMap 𝓘(ℝ, ℂ × ℂ) I q ⟨Θ 1 p, fderiv ℝ (Θ 1) p v⟩ := by
    intro p hp v
    have hΘd : DifferentiableAt ℝ (Θ 1) p :=
      (hΘO.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
    have hev : ψ 1 ∘ q =ᶠ[𝓝 p] q ∘ Θ 1 := by
      filter_upwards [hO.mem_nhds hp] with y hy
      exact hon 1 y hy
    have hqd : ∀ y, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) I q y := fun y =>
      (hq.contMDiff y).mdifferentiableAt (by simp)
    refine TotalSpace.ext (hon 1 p hp) (heq_of_eq ?_)
    have hc := (((ψ 1).mdifferentiable (by simp) _).hasMFDerivAt.comp p
      (hqd p).hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq, ((hqd _).hasMFDerivAt.comp p hΘd.hasFDerivAt.hasMFDerivAt).mfderiv] at hc
    exact (DFunLike.congr_fun hc v).symm
  -- the moved surface in `q '' O`
  have hmove : ∀ x, ∀ p ∈ O, j x = q p → x = σ p.1 ∧
      (p.1 ∈ U → ψ 1 (j x) = q (p.1, z' p.1)) ∧ (p.1 ∉ U → ψ 1 (j x) = j x) := by
    intro x p hp hxp
    obtain ⟨hpV, hp2, hx⟩ := honly x p hp hxp
    refine ⟨hx, fun hpU => ?_, fun hpU => ?_⟩
    · rw [hxp, hon 1 p hp, show p = (p.1, z p.1) from Prod.ext rfl hp2, (hev _ hpU).1]
    · rw [hxp, hon 1 p hp, hid 1 p fun hpK => hpU (hC'U (hKO hpK).2.1)]
  have hmapsTo : ∀ x, ψ 1 (j x) ∈ q '' O → j x ∈ q '' O := fun x hx => by
    by_contra hn
    exact hn (hfix 1 _ hn ▸ hx)
  set ρ : ℝ := min (1 / (2 * (‖z 0‖ + 1))) (δ / 4)
  have hρU : ∀ {ξ : ℂ}, ‖ξ‖ < ρ → ξ ∈ U := fun {ξ} hξ => by
    have : ρ ≤ δ / 4 := min_le_right _ _
    exact mem_ball_zero_iff.2 (by linarith)
  have hflat : ∀ {ξ : ℂ}, ‖ξ‖ < ρ → z' ξ = z 0 ∧ fderiv ℝ z' ξ = 0 ∧ μ' ξ = (0, b 0) := by
    intro ξ hξ
    have h1 : ∀ w ∈ ball (0 : ℂ) (δ / 4), χ w = 1 := fun w hw =>
      χ.one_of_mem_closedBall (ball_subset_closedBall hw)
    have hξb : ξ ∈ ball (0 : ℂ) (δ / 4) :=
      mem_ball_zero_iff.2 (hξ.trans_le (min_le_right _ _))
    have hev : z' =ᶠ[𝓝 ξ] fun _ => z 0 := by
      filter_upwards [isOpen_ball.mem_nhds hξb] with w hw
      simp [z', h1 w hw]
    have hd0 : fderiv ℝ z' ξ = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    refine ⟨hev.self_of_nhds, hd0, Prod.ext ?_ ?_⟩
    · simp [μ', h1 ξ hξb]
    · simp [μ', ℓ, h1 ξ hξb, hd0, Complex.exp_log (Complex.slitPlane_ne_zero
        (hδP ξ (hρU hξ)).2.2.2), mul_assoc, inv_mul_cancel₀ (hne ξ (hρU hξ))]
  have hG : ball (0 : ℂ) ρ ×ˢ ball (z 0) η ⊆ O := fun p hp =>
    hsub ⟨(hδP p.1 (hρU (mem_ball_zero_iff.1 hp.1))).2.1, hp.2⟩
  refine ⟨ψ, z 0, b 0, ρ, ε, q '' (ball 0 ρ ×ˢ ball (z 0) η), hψ,
    fun t y hy => hfix t y fun ⟨p, hp, hpy⟩ => hy (hpy ▸ hON hp),
    lt_min (by positivity) (by positivity),
    (le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (le_of_eq (div_div 1 2 _).symm)),
    hb0, hε, hjs, hq.isLocalHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_ball),
    image_subset_iff.2 (hG.trans hON),
    fun ξ hξ => mem_image_of_mem q ⟨mem_ball_zero_iff.2 hξ, mem_ball_self hη⟩,
    fun x hx => ?_, fun x hx => ?_, fun ξ hξ => ?_⟩
  · by_cases hxO : j x ∈ q '' O
    · obtain ⟨p, hp, hpx⟩ := hxO
      obtain ⟨hxσ, hin, hout⟩ := hmove x p hp hpx.symm
      by_cases hpU : p.1 ∈ U
      · rw [hin hpU] at hx
        exact Or.inl (hxσ.trans ((congrArg σ ((hhq _).1 hx)).trans hσ0))
      · exact Or.inr (hout hpU)
    · exact Or.inr (hfix 1 _ hxO)
  · obtain ⟨p', hp', hpx'⟩ := hx
    obtain ⟨p, hp, hpx⟩ := hmapsTo x ⟨p', hG hp', hpx'⟩
    obtain ⟨-, hin, hout⟩ := hmove x p hp hpx.symm
    have hρp : ‖p'.1‖ < ρ := mem_ball_zero_iff.1 hp'.1
    by_cases hpU : p.1 ∈ U
    · have he : p' = (p.1, z' p.1) := hqi (hpx'.trans (hin hpU))
      refine ⟨p.1, by rwa [he] at hρp, ?_⟩
      rw [hin hpU, (hflat (by rwa [he] at hρp)).1]
    · have he : p' = p := hqi (hpx'.trans ((hout hpU).trans hpx.symm))
      exact absurd (hρU (he ▸ hρp)) hpU
  · obtain ⟨hfl, hdfl, hμfl⟩ := hflat hξ
    have hξU := hρU hξ
    obtain ⟨hjξ, hνξ, -, e, he, he0, he1⟩ := hgr ξ (hUV hξU)
    obtain ⟨-, hξO, hzη, -⟩ := hδP ξ hξU
    have hpO : (ξ, z ξ) ∈ O := hsub ⟨hξO, hzη⟩
    obtain ⟨hpt, hfield⟩ := hev ξ hξU
    have hgraph : ∀ a : ℂ, fderiv ℝ (Θ 1) (ξ, z ξ) (a, fderiv ℝ z ξ a) = (a, 0) := by
      intro a
      have hΘd : DifferentiableAt ℝ (Θ 1) (ξ, z ξ) :=
        (hΘO.1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
      have h1 := HasFDerivAt.comp (g := Θ 1) (f := fun w : ℂ => (w, z w)) ξ hΘd.hasFDerivAt
        ((hasFDerivAt_id ξ).prodMk (((hz.contDiffAt (hV.mem_nhds (hUV hξU))).differentiableAt
          (by simp)).hasFDerivAt))
      have h2 : HasFDerivAt (fun w : ℂ => (w, z' w))
          ((ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)) ξ :=
        (hasFDerivAt_id ξ).prodMk (hdfl ▸ ((hz'.contDiffAt (isOpen_ball.mem_nhds hξU)
          ).differentiableAt (by simp)).hasFDerivAt)
      have h3 := h1.unique (h2.congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hξU] with w hw
        exact (hev w hw).1))
      exact DFunLike.congr_fun h3 a
    refine ⟨σ ξ, by rw [hjξ, hon 1 _ hpO, hpt, hfl], ?_, e, he, ?_, ?_⟩
    · rw [hνξ, htm _ hpO, hpt, hfield, hfl, hμfl]
    · rw [he0, htm _ hpO, hpt, hgraph, hfl]
    · rw [he1, htm _ hpO, hpt, hgraph, hfl]

end Lasagna

end
