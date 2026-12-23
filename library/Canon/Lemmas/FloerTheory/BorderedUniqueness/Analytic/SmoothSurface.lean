/-
A Riemann surface carrying crossing topological circles as straight lines.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.HolomorphicDisc
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.CircleGraph

/-!
# The Riemann surface of crossing circles

A closed surface of genus `n` with finitely many topological circles, crossing as the axes of
given charts, is homeomorphic to a compact Riemann surface in which the crossing charts are
smooth, the circles are straight in smooth charts away from the crossings, and one given crossing
chart is, up to a factor, holomorphic near its centre.

## Main results

* `FloerTheory.BorderedUniqueness.exists_riemannSurface_straight`: the surface.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric Function

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The multiplication by a non-zero complex number. -/
private def dilate (u : ℂˣ) : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft u

private theorem dilate_apply (u : ℂˣ) (z : ℂ) : dilate u z = (u : ℂ) * z := rfl

private theorem dilate_symm_apply (u : ℂˣ) (z : ℂ) : (dilate u).symm z = (u⁻¹ : ℂˣ) * z := rfl

/-- **The Riemann surface of crossing circles.** -/
theorem exists_riemannSurface_straight {S : Type*} [TopologicalSpace S] {n : ℕ}
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody n))) {ι : Type*} [Finite ι]
    {a : ι → Circle → S} (ha : ∀ i, Topology.IsEmbedding (a i)) {m : ℕ} {pt : Fin m → S}
    (hpt : Injective pt) (hmeet : ∀ i k, i ≠ k → range (a i) ∩ range (a k) ⊆ range pt)
    {c : Fin m → OpenPartialHomeomorph S ℂ}
    (hc : ∀ p, pt p ∈ (c p).source ∧ c p (pt p) = 0 ∧
      ∀ z ∈ (c p).target, (c p).symm z ∈ (⋃ i, range (a i)) ↔ z.im = 0 ∨ z.re = 0)
    (p₀ : Fin m) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (_ : ConnectedSpace X) (Φ : X ≃ₜ S) (f : OpenPartialHomeomorph X ℂ)
      (ρ : ℝ) (χ : Fin m → OpenPartialHomeomorph X ℂ),
      Nonempty (X ≃ₜ frontier (Manifold3.handlebody n)) ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      f.target = ball 0 1 ∧ (∀ z ∈ ball (0 : ℂ) 1, Φ (f.symm z) = (c p₀).symm ((ρ : ℂ) * u * z)) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target ∧
      (∀ p, Φ.symm (pt p) ∈ (χ p).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (χ p) (χ p).source ∧
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (χ p).symm (χ p).target ∧
        ∀ x ∈ (χ p).source, Φ x ∈ (c p).source ∧ χ p x = c p (Φ x)) ∧
      ∀ x, Φ x ∈ (⋃ i, range (a i)) → Φ x ∉ range pt →
        ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞, x ∈ φ.source ∧
          ∀ᶠ y in 𝓝 x, Φ y ∈ (⋃ i, range (a i)) ↔ (φ y).im = 0 := by
  classical
  obtain ⟨hS⟩ := hS
  obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard n
  obtain ⟨θ⟩ := FloerAnalysis.Diag.Hyperelliptic.exists_homeomorph_standard n
  let Y : Type := FloerAnalysis.Diag.Hyperelliptic.Curve n
  have : IsManifold 𝓘(ℝ, ℂ) ∞ Y := RiemannSurface.isManifold_real
  let Ψ : Y ≃ₜ S := θ.symm.trans (ψ.symm.trans hS.symm)
  -- the straightening isotopy of the model
  let c' : Y → OpenPartialHomeomorph Y ℂ := fun y =>
    if h : ∃ p, Ψ.symm (pt p) = y then Ψ.toOpenPartialHomeomorph.trans (c h.choose)
    else chartAt ℂ y
  have hc' : ∀ p, c' (Ψ.symm (pt p)) = Ψ.toOpenPartialHomeomorph.trans (c p) := fun p => by
    have h : ∃ q, Ψ.symm (pt q) = Ψ.symm (pt p) := ⟨p, rfl⟩
    simp only [c', dif_pos h, show h.choose = p from hpt (Ψ.symm.injective h.choose_spec)]
  have hmem : ∀ y, y ∈ (⋃ i, range (Ψ.symm ∘ a i)) ↔ Ψ y ∈ ⋃ i, range (a i) := fun y => by
    simp only [mem_iUnion, mem_range, comp_apply, Ψ.symm_apply_eq]
  obtain ⟨T, -, -, hP, hline⟩ := Surface.exists_isotopy_straight (X := Y)
    (a := fun i => Ψ.symm ∘ a i) (fun i => Ψ.symm.isEmbedding.comp (ha i))
    (P := range (Ψ.symm ∘ pt)) (finite_range _)
    (fun i k hik => by
      rw [range_comp, range_comp, ← image_inter Ψ.symm.injective, range_comp]
      exact image_mono (hmeet i k hik))
    c' (fun y hy => by
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨h1, h2, h3⟩ := hc p
      rw [show (Ψ.symm ∘ pt) p = Ψ.symm (pt p) from rfl, hc']
      refine ⟨⟨mem_univ _, by simpa using h1⟩, by simpa using h2, fun z hz => ?_⟩
      rw [hmem]
      simpa using h3 z hz.1)
  choose φ hφm hφ using fun p => hP (Ψ.symm (pt p)) (mem_range_self p)
  -- a small disc about the distinguished crossing
  have hT0 : φ p₀ (T 1 (Ψ.symm (pt p₀))) = 0 := by
    rw [(hφ p₀ _ (hφm p₀)).2, (T 1).symm_apply_apply, hc']
    simpa using (hc p₀).2.1
  obtain ⟨δ', hδ'0, hδ'⟩ := Metric.mem_nhds_iff.1
    ((φ p₀).open_target.mem_nhds (hT0 ▸ (φ p₀).map_source (hφm p₀)))
  set δ := min δ' 1
  have hδ : 0 < δ := lt_min hδ'0 one_pos
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hδu : (δ : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hδ.ne') hu0
  let L := dilate (Units.mk0 _ hδu)
  have hball : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ L z ∈ ball (0 : ℂ) δ := fun z => by
    simp [L, dilate_apply, hu, abs_of_pos hδ, mul_comm δ,
      mul_lt_iff_lt_one_left hδ]
  let e : OpenPartialHomeomorph Y ℂ :=
    ((φ p₀).toOpenPartialHomeomorph.symm.restrOpen (ball 0 δ) isOpen_ball).symm.trans
      L.symm.toHomeomorph.toOpenPartialHomeomorph
  have het : e.target = ball 0 1 := by
    ext z
    refine ⟨fun h => (hball z).2 h.2.2, fun h => ⟨mem_univ _, ?_, (hball z).1 h⟩⟩
    exact hδ' (ball_subset_ball (min_le_left _ _) ((hball z).1 h))
  have he : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    (L.symm.restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
      ((φ p₀).contMDiffOn_toFun.mono fun y hy => hy.1.1)
  have he' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
    (φ p₀).contMDiffOn_invFun.comp (L.restrictScalars ℝ).contDiff.contMDiff.contMDiffOn
      fun z hz => hz.2.1
  obtain ⟨X, _, _, _, Θ, f, hΘ, hΘ', hft, hfe, hfs, hfs'⟩ :=
    exists_riemannSurface_holomorphic_disc he he' het (r := 1 / 2) (by norm_num)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
  have : CompactSpace X := Θ.symm.compactSpace
  have : ConnectedSpace X := Θ.symm.surjective.connectedSpace Θ.symm.continuous
  let Φ : X ≃ₜ S := Θ.trans ((T 1).symm.trans Ψ)
  let M := dilate (Units.mk0 (2 : ℂ) two_ne_zero)
  have hM : ∀ z : ℂ, M.symm z = z / 2 := fun z => by
    simp [M, dilate_symm_apply, div_eq_inv_mul]
  let f' : OpenPartialHomeomorph X ℂ := f.trans M.toHomeomorph.toOpenPartialHomeomorph
  have hhalf : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 ↔ M.symm z ∈ ball (0 : ℂ) (1 / 2) := fun z => by
    rw [hM, mem_ball_zero_iff, mem_ball_zero_iff, norm_div, Complex.norm_two]
    constructor <;> intro h <;> linarith
  have hf't : f'.target = ball 0 1 := by
    ext z
    show z ∈ univ ∧ M.symm z ∈ f.target ↔ z ∈ ball 0 1
    rw [hft, hhalf]
    simp
  let χ : Fin m → OpenPartialHomeomorph X ℂ := fun p =>
    Θ.toOpenPartialHomeomorph.trans (φ p).toOpenPartialHomeomorph
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Φ, f',
    δ / 2, χ, ⟨Φ.trans hS⟩, ⟨by linarith, by linarith [min_le_right δ' 1]⟩, hf't, fun z hz => ?_,
    ?_, ?_, fun p => ?_, fun x hx hxP => ?_⟩
  · have hz2 := (hhalf z).1 hz
    have hLz : L (M.symm z) ∈ ball (0 : ℂ) δ :=
      (hball _).1 (ball_subset_ball (by norm_num) hz2)
    have hin := hδ' (ball_subset_ball (min_le_left _ _) hLz)
    show Ψ ((T 1).symm (Θ (f.symm (M.symm z)))) = _
    rw [hfe _ hz2]
    obtain ⟨h1, h2⟩ := hφ p₀ _ ((φ p₀).map_target hin)
    replace h2 := ((φ p₀).right_inv hin).symm.trans h2
    rw [hc'] at h2
    rw [hc'] at h1
    have hsrc : Ψ ((T 1).symm (e.symm (M.symm z))) ∈ (c p₀).source := h1.2
    have h2' : c p₀ (Ψ ((T 1).symm (e.symm (M.symm z)))) = L (M.symm z) := h2.symm
    rw [← (c p₀).left_inv hsrc, h2']
    simp [L, dilate_apply, hM]
    ring_nf
  · exact M.differentiable.mdifferentiable.comp_mdifferentiableOn (hfs.mono fun y hy => hy.1)
  · exact hfs'.comp M.symm.differentiable.mdifferentiable.mdifferentiableOn fun z hz => hz.2
  · refine ⟨⟨mem_univ _, ?_⟩, (φ p).contMDiffOn_toFun.comp hΘ.contMDiffOn fun y hy => hy.2,
      hΘ'.comp_contMDiffOn ((φ p).contMDiffOn_invFun.mono fun y hy => hy.1), fun x hx => ?_⟩
    · show Θ (Φ.symm (pt p)) ∈ (φ p).source
      simpa [Φ] using hφm p
    · obtain ⟨h1, h2⟩ := hφ p (Θ x) hx.2
      rw [hc'] at h1 h2
      exact ⟨h1.2, h2⟩
  · set q := (T 1).symm (Θ x)
    have hq : q ∈ ⋃ i, range (Ψ.symm ∘ a i) := (hmem q).2 hx
    obtain ⟨κ, hκ, hev⟩ := hline q hq fun ⟨p, hp⟩ => hxP ⟨p, by
      show pt p = Ψ q
      rw [← hp, comp_apply, Ψ.apply_symm_apply]⟩
    rw [show T 1 q = Θ x from (T 1).apply_symm_apply _] at hκ hev
    let Θd : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y :=
      { toEquiv := Θ.toEquiv
        contMDiff_toFun := hΘ
        contMDiff_invFun := hΘ' }
    refine ⟨Θd.toPartialDiffeomorph.trans κ, ⟨mem_univ _, hκ⟩, ?_⟩
    filter_upwards [Θ.continuous.continuousAt.eventually hev] with y hy
    refine Iff.trans ?_ hy
    show Ψ ((T 1).symm (Θ y)) ∈ _ ↔ _
    rw [← hmem]
    exact ⟨fun h => ⟨_, h, (T 1).apply_symm_apply _⟩,
      fun ⟨w, hw, e⟩ => by rwa [← e, (T 1).symm_apply_apply]⟩

end FloerTheory.BorderedUniqueness
