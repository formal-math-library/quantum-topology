/-
Isotopies that fix a point split into one at rest near it and one keeping a side.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Turning.KeepSide

/-!
# Splitting an isotopy that fixes a point

An isotopy of a closed manifold of dimension at least three which fixes a point, and whose end keeps
near the point the side of a hypersurface, ends in the composite of the end of an isotopy at rest
near the point and of the end of an isotopy supported near the point which keeps the side.

## Main results

* `FurtherTheory.FloerNaturality.IsIsotopyOn.exists_factor`.
-/

noncomputable section

open Set Filter Function Module Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {φ : OpenPartialHomeomorph M E} {w : M}

/-- **Splitting an isotopy.** An isotopy whose end keeps the side `⟪e, φ⟫ < 0` near a fixed point
ends in the composite of the ends of an isotopy at rest near the point and of an isotopy supported
near the point which keeps the sides. -/
theorem IsIsotopyOn.exists_factor (hE : 2 < finrank ℝ E)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hw : w ∈ φ.source) (hφw : φ w = 0) {e : E}
    (he : ‖e‖ = 1) {P : Set M} (hwP : w ∈ P) (hP : ∀ᶠ x in 𝓝 w, x ∈ P → x = w)
    {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hΨ : IsIsotopyOn univ P Ψ)
    (hΨ1 : ∀ᶠ x in 𝓝 w, ⟪e, φ (Ψ 1 x)⟫ < 0 ↔ ⟪e, φ x⟫ < 0) {O : Set M} (hO : O ∈ 𝓝 w) :
    ∃ A B : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsIsotopyOn univ P A ∧
      (∀ᶠ x in 𝓝 w, ∀ t, A t x = x) ∧ (∃ L ⊆ O, IsCompact L ∧ IsIsotopyOn L P B) ∧
      (∀ t, ∀ x ∈ φ.source, SignType.sign ⟪e, φ (B t x)⟫ = SignType.sign ⟪e, φ x⟫) ∧
      ∀ x, Ψ 1 x = B 1 (A 1 x) := by
  obtain ⟨Φ, hΦ, hΦΨ, hkeep⟩ := hΨ.exists_keeping_side hE hφ hw hφw he hwP hP hΨ1
  have h0t : (0 : E) ∈ φ.target := hφw ▸ φ.map_source hw
  have hφ0 : φ.symm 0 = w := by rw [← hφw, φ.left_inv hw]
  have hφc : Tendsto φ.symm (𝓝 0) (𝓝 w) := hφ0 ▸ (φ.symm.continuousAt h0t).tendsto
  have hσ : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hΦw : ∀ s, Φ s w = w := fun s => hΦ.eq_of_mem s w hwP
  -- the isotopy in the chart
  obtain ⟨W, hWφ, hW, h0W⟩ := exists_chart_domain hw hφw hΦ.contMDiff.continuous hΦw
    (hφc.eventually hkeep)
  let f : ℝ → E → E := fun t y => φ (Φ (Real.smoothTransition t) (φ.symm y))
  obtain ⟨V, hVφ, hV, h0V⟩ : ∃ V : Set E, (∀ y ∈ V, y ∈ φ.target ∧ φ.symm y ∈ O ∧
      (φ.symm y ∈ P → φ.symm y = w)) ∧ IsOpen V ∧ 0 ∈ V :=
    eventually_nhds_iff.1 ((φ.open_target.eventually_mem h0t).and
      ((hφc.eventually hO).and (hφc.eventually hP)))
  have hf0 : ∀ t, f t 0 = 0 := fun t => by simp [f, hφ0, hΦw, hφw]
  obtain ⟨Θ, τ, hΘ, hside, hτ, hτ0, hτ1, hτI, hnear⟩ :=
    exists_supportedFamily_extending (K := {(0 : E)}) (f := f) isCompact_singleton hW
      (singleton_subset_iff.2 h0W)
      (contDiffOn_chart_family hφ hΦ.contMDiff Real.smoothTransition.contDiff fun y hy =>
        ⟨(hWφ y hy).1, fun t => (hWφ y hy).2.1 _ (hσ t)⟩)
      (fun y hy => by
        simp only [f, Real.smoothTransition.zero, hΦ.apply_zero]
        exact φ.right_inv (hWφ y hy).1)
      hV isOpen_empty (fun _ _ h => h.1.elim)
      (fun s _ y hy z hz _ => (mem_singleton_iff.1 hy).trans (mem_singleton_iff.1 hz).symm)
      (fun s _ y hy => by
        obtain rfl := mem_singleton_iff.1 hy
        exact bijective_fderiv_chart hφ hw hφw (Φ (Real.smoothTransition s)) (hΦw _))
      (fun s _ y hy => by
        obtain rfl := mem_singleton_iff.1 hy
        rw [hf0]
        exact .inl h0V)
  have hkeeps : KeepsSides (innerSL ℝ e) 0 Θ := by
    refine hside (innerSL ℝ e) 0 e (by simp [he]) (by simp [he]) fun r hr y hy => ?_
    have h := (hWφ y hy).2.2 _ (hσ r)
    rw [φ.right_inv (hWφ y hy).1] at h
    show ⟪e, f r y⟫ = 0 ↔ ⟪e, y⟫ = 0
    rw [← sign_eq_zero_iff, ← sign_eq_zero_iff (a := ⟪e, y⟫)]
    simp only [f, h]
  obtain ⟨B, L, hLV, hL, hB, hBΘ⟩ := exists_isIsotopyOn_implant hφ hΘ hV fun y hy => (hVφ y hy).1
  rw [nhdsSet_singleton] at hnear
  have hBP : ∀ t, ∀ x ∈ P, B t x = x := fun t x hx => by
    by_cases hxV : x ∈ φ.symm '' V
    · obtain ⟨z, hz, rfl⟩ := hxV
      have h1 : z = 0 := by rw [← φ.right_inv (hVφ z hz).1, (hVφ z hz).2.2 hx, hφw]
      rw [hBΘ t z hz, h1, hnear.self_of_nhds t, hf0]
    · exact hB.eq_of_notMem t x fun h => hxV (hLV h)
  have hB' : IsIsotopyOn L P B := ⟨hB.contMDiff, hB.apply_zero, hB.eq_of_notMem, hBP⟩
  have hBs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M => (B p.1).symm p.2 :=
    fun p => contMDiffAt_symm_family hB.contMDiff BoundarylessManifold.isInteriorPoint
  have hστ : ContDiff ℝ ∞ fun t => Real.smoothTransition (τ t) :=
    Real.smoothTransition.contDiff.comp hτ
  refine ⟨fun t => (Φ (Real.smoothTransition (τ t))).trans (B t).symm, B, ⟨?_, fun x => ?_,
    fun _ _ h => (h trivial).elim, fun t x hx => ?_⟩, ?_, ⟨L, ?_, hL, hB'⟩, fun t x hx => ?_,
    fun x => ?_⟩
  · exact hBs.comp (contMDiff_fst.prodMk (hΦ.contMDiff.comp
      ((hστ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  · show (B 0).symm (Φ (Real.smoothTransition (τ 0)) x) = x
    rw [hτ0, Real.smoothTransition.zero, hΦ.apply_zero]
    exact (B 0).symm_apply_eq.2 (hB.apply_zero x).symm
  · show (B t).symm (Φ (Real.smoothTransition (τ t)) x) = x
    rw [hΦ.eq_of_mem _ x hx]
    exact (B t).symm_apply_eq.2 (hBP t x hx).symm
  · have hc : Tendsto φ (𝓝 w) (𝓝 0) := hφw ▸ (φ.continuousAt hw).tendsto
    filter_upwards [φ.open_source.mem_nhds hw, hc.eventually (hV.eventually_mem h0V),
      hc.eventually (hW.eventually_mem h0W), hc.eventually hnear] with x h1 h2 h3 h4 t
    show (B t).symm (Φ (Real.smoothTransition (τ t)) x) = x
    refine (B t).symm_apply_eq.2 ?_
    show Φ (Real.smoothTransition (τ t)) x = B t x
    have h5 := hBΘ t _ h2
    have h6 := (hWφ _ h3).2.1 _ (hσ (τ t))
    rw [φ.left_inv h1] at h5 h6
    rw [h5, h4 t]
    simp only [f, φ.left_inv h1, φ.left_inv h6]
  · exact fun x hx => by
      obtain ⟨z, hz, rfl⟩ := hLV hx
      exact (hVφ z hz).2.1
  · by_cases h : φ x ∈ V
    · have h1 := hBΘ t _ h
      have h2 := hkeeps t (φ x)
      rw [φ.left_inv hx] at h1
      rw [h1, φ.right_inv (hVφ _ (hΘ.mapsTo t h)).1]
      simpa using h2
    · rw [hB.eq_of_notMem t x fun hxL => h (by
        obtain ⟨z, hz, rfl⟩ := hLV hxL
        rwa [φ.right_inv (hVφ z hz).1])]
  · show Ψ 1 x = B 1 ((B 1).symm (Φ (Real.smoothTransition (τ 1)) x))
    rw [Diffeomorph.apply_symm_apply, hτ1, Real.smoothTransition.one, hΦΨ]

end FurtherTheory.FloerNaturality

end
