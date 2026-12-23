/-
Conical bifolds of the two sides of an excision are isomorphic off the tori, up to isotopy.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedLinkAtlas.Boxes
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Carried
import Canon.Lemmas.FurtherProofs.ConicalBifolds.ConicalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Unique
import Canon.Lemmas.FurtherProofs.Excision.FoldedField
import Canon.Lemmas.FurtherProofs.Excision.NonIntegral

/-!
# Bifolds of the two sides of an excision

Let both sides of an excision have bifolds in normal coordinates along their links.  Then after an
isotopy, which keeps the link, the curve and the points near the tori, the identification of the
complements of the tori is an isomorphism of the bifolds.

## Main result

* `FarTopology.Excision.TorusExcision.exists_isotopy_isIsoAt`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.TwistedLinkAtlas FoamBifolds

noncomputable section

namespace FarTopology.Excision

/-- Near each of its points the link has an equation which is real on the curve. -/
theorem TwistedLink.exists_equation (X : TwistedLink) {p : X.Y} (hp : p ∈ X.link) :
    ∃ v : X.Y → ℂ, (∀ᶠ x in 𝓝 p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ X.link) ∧
      (x ∈ X.curve → (v x).im = 0)) ∧ Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) v p) := by
  obtain ⟨φ, hpφ, h1, h2, h3⟩ : ∃ φ : OpenPartialHomeomorph X.Y (Coord 3), p ∈ φ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target ∧
        ∀ᶠ x in 𝓝 p, (x ∈ X.link ↔ φ x 1 = 0 ∧ φ x 2 = 0) ∧ (x ∈ X.curve → φ x 2 = 0) := by
    by_cases hpc : p ∈ X.curve
    · obtain ⟨φ, hφ, hpφ, h⟩ := X.isLinkLocus.2.2 p ⟨hpc, hp⟩
      exact ⟨φ, hpφ, contMDiffOn_of_mem_maximalAtlas hφ, contMDiffOn_symm_of_mem_maximalAtlas hφ,
        eventually_of_mem (φ.open_source.mem_nhds hpφ) fun x hx =>
          ⟨(h x hx).1, fun hc => ((h x hx).2.1 hc).2.1⟩⟩
    · obtain ⟨_, _, -, h⟩ := exists_straightCharts (o := X.orientation) X.isSmoothLink
      obtain ⟨φ, hφ, hpφ⟩ := h p hp
      refine ⟨φ, hpφ, hφ.smooth, hφ.smooth_symm, ?_⟩
      filter_upwards [φ.open_source.mem_nhds hpφ, X.isLinkLocus.1.isOpen_compl.mem_nhds hpc]
        with x hx hxc using ⟨hφ.mem_iff x hx, fun hc => (hxc hc).elim⟩
  have h4 {x} (hx : x ∈ φ.source) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x :=
    ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, h1, h2⟩, hx, eqOn_refl _ _⟩
  refine ⟨wCoord ∘ φ, ?_, ?_⟩
  · filter_upwards [φ.open_source.mem_nhds hpφ, h3] with x hx h5
    exact ⟨wCoord.contDiff.contMDiff.contMDiffAt.comp x (h4 hx).contMDiffAt,
      Complex.ext_iff.trans h5.1.symm, h5.2⟩
  · rw [mfderiv_comp p wCoord.differentiableAt.mdifferentiableAt
      ((h4 hpφ).mdifferentiableAt (by simp)), mfderiv_eq_fderiv, wCoord.fderiv,
      ← (h4 hpφ).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (Prod.snd_surjective.comp (GaugeAnalysis.WebAtlas.split).surjective).comp
      ((h4 hpφ).mfderivToContinuousLinearEquiv (by simp)).surjective

namespace TorusExcision

variable {X X' : TwistedLink}

/-- **Bifolds in normal coordinates of the two sides of an excision** are isomorphic off the tori,
up to an isotopy which keeps the link, the curve and the points near the tori. -/
theorem exists_isotopy_isIsoAt (D : TorusExcision X X') {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link} (hA : ∀ p ∈ X.link, A.IsConicalAt p)
    (hA' : ∀ p ∈ X'.link, A'.IsConicalAt p) :
    ∃ (h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y) (U : Set X.Y),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × X.Y => h q.1 q.2) ∧
        IsOpen U ∧ D.tori ⊆ U ∧ (∀ t, ∀ p ∈ X.link ∪ X.curve ∪ U, h t p = p) ∧
        (∀ t ≤ 0, ∀ p, h t p = p) ∧ (∀ t, 1 ≤ t → h t = h 1) ∧
        ∀ y ∉ D.symm.tori, A'.IsIsoAt A (fun y => h 1 (D.uncut y)) y := by
  have h1 {y} (hy : y ∉ D.symm.tori) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.uncut y :=
    D.symm.isLocalDiffeomorphAt_cut hy
  have h2 {p} (hp : p ∈ X.link) : D.cut p ∉ D.symm.tori ∧ D.uncut (D.cut p) = p ∧
      D.cut p ∈ X'.link := by
    have h3 := D.isCollarPair.notMem_coreTori_of_mem_link hp
    exact ⟨D.mapsTo_cut h3, D.uncut_cut p h3, (cut_mem_link_iff D h3).2 hp⟩
  obtain ⟨B, hB⟩ := exists_isIsoAt_of_injOn A A' (f := D.uncut) (W := D.symm.toriᶜ)
    (isClosed_tori D.symm).isOpen_compl
    (fun y hy z hz e => (D.cut_uncut y hy).symm.trans ((congrArg D.cut e).trans (D.cut_uncut z hz)))
    (fun y hy => h1 hy) (fun y hy => cut_mem_link_iff D.symm hy)
    fun p hp => ⟨D.cut p, (h2 hp).1, (h2 hp).2.1⟩
  have hK : IsClosed X.link := isOpen_compl_iff.1 (FurtherProofs.BifoldPart.regularPart A).isOpen
  obtain ⟨U, hU, hTU, hUK⟩ := normal_exists_closure_subset (isClosed_tori D) hK.isOpen_compl
    fun p hp h => D.isCollarPair.notMem_coreTori_of_mem_link h hp
  have hBK {p} (hp : p ∈ X.link) : B.IsConicalAt p := by
    obtain ⟨h3, h4, h5⟩ := h2 hp
    exact h4 ▸ (hB _ h3).isConicalAt (h1 h3) h5 (hA' _ h5)
  obtain ⟨ψ, hψ, hψp, h⟩ := B.exists_isotopy_isIsoAt (A' := A) (C := closure U) (O := univ)
    (w := X.curve) (fun p hp => X.exists_equation hp.1) (fun p hp => hBK hp.1)
    (fun p hp => hA p hp.1) isClosed_closure isOpen_univ (subset_univ _) isClosed_closure.isCompact
    fun p hp => (BifoldAtlas.isIsoAt_iff_of_notMem (hUK hp) (hUK hp)).2
      ((Diffeomorph.refl _ _ _).isLocalDiffeomorph p)
  refine ⟨fun t => ψ (Real.smoothTransition t), U, ?_, hU, hTU, fun t p hp => hψp _ p ?_,
    fun t ht p => ?_, fun t ht => ?_, fun y hy => ?_⟩
  · exact hψ.1.comp ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  · obtain (hp | hp) | hp := hp
    exacts [.inl (.inl (.inr hp)), .inr hp, .inl (.inl (.inl (subset_closure hp)))]
  · simp [Real.smoothTransition.zero_of_nonpos ht, hψ.2.1]
  · simp [Real.smoothTransition.one_of_one_le ht]
  · simp only [Real.smoothTransition.one]
    exact (hB y hy).trans (h _)

end TorusExcision

end FarTopology.Excision
