/-
Elementary bordisms: the proofs' version and the official one.
-/
import Canon.Bordism.ElementaryCobordism
import Canon.Lemmas.Links3.Proofs.Bordism.Translation
import Canon.Lemmas.Manifold.MorsePostcomp
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.TQFT.Elementary

/-!
# Elementary bordisms

`Canon.Bordism.IsElementary` asks for a Morse function with values in `[0, 1]`, the official
`BordismB.IsElementaryCobordism` for one with values in some `[a, b]`; both allow at most one
critical point.  An affine change of the values turns one function into the other.

## Main results

* `Published3.Links.isNondegenerateCriticalPoint_iff`: non-degenerate critical points of a `C²`
  function are the same in the two versions.
* `Published3.Links.OrientedBordism.isElementary_iff_isElementaryCobordism`: a bordism of the
  proofs is elementary exactly when the official bordism on the same points is.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Published3.Links

section Critical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {f : P → ℝ} {x : P}

/-- At an interior point the second derivative in the chart is the same, taken within the range of
the model or not. -/
theorem chartHessianB_eq_chartHessian (hx : I.IsInteriorPoint x) :
    Manifold.chartHessianB I f x = Canon.chartHessian I f x := by
  have hp : ∀ᶠ y in 𝓝 (extChartAt I x x), range I ∈ 𝓝 y :=
    eventually_mem_nhds_iff.2 (mem_interior_iff_mem_nhds.1 hx)
  unfold Manifold.chartHessianB Canon.chartHessian
  rw [fderivWithin_of_mem_nhds hp.self_of_nhds]
  exact EventuallyEq.fderiv_eq (hp.mono fun y hy => fderivWithin_of_mem_nhds hy)

/-- Critical points are the same in the two versions. -/
theorem isCriticalPoint_iff : Canon.IsCriticalPoint I f x ↔ Manifold.IsCriticalPoint I f x :=
  Iff.rfl

/-- Non-degenerate critical points of a `C²` function are the same in the two versions. -/
theorem isNondegenerateCriticalPoint_iff [FiniteDimensional ℝ E] [IsManifold I 2 P] :
    Canon.IsNondegenerateCriticalPoint I f x ↔
      ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x ∧ Manifold.IsNondegenerateCriticalPointB I f x := by
  constructor
  · rintro ⟨hx, hf, hc, hn⟩
    refine ⟨hf, hx, hc, fun u hu => ?_⟩
    by_contra! h
    exact hu (hn u fun v => by rw [← chartHessianB_eq_chartHessian hx]; exact h v)
  · rintro ⟨hf, hx, hc, hn⟩
    refine ⟨hx, hf, hc, fun u hu => ?_⟩
    by_contra h
    obtain ⟨v, hv⟩ := hn u h
    exact hv (by rw [chartHessianB_eq_chartHessian hx]; exact hu v)

end Critical

namespace OrientedBordism

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d}

/-- The zero section of a collar, with the factors exchanged. -/
theorem image_swap_zeroSection {Z : Canon.ClosedOrientedManifold d} {P : Type} (c : Z.Collar → P) :
    (c ∘ Prod.swap) '' {p : EuclideanHalfSpace 1 × Z.carrier | p.1.1 0 = 0} =
      range fun z => c (z, 0) := by
  ext q
  constructor
  · rintro ⟨⟨t, z⟩, ht, rfl⟩
    obtain rfl : t = 0 := Subtype.ext (by ext i; rw [Fin.fin_one_eq_zero i]; exact ht)
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(0, z), rfl, rfl⟩

/-- The incoming boundary is the same set of points. -/
theorem image_inBoundary (W : Canon.Bordism X Y) : officialDiffeomorph W '' W.inBoundary =
    (official W).inCollar '' {p | p.1.1 0 = 0} := by
  rw [Canon.Bordism.inBoundary, ← image_swap_zeroSection, ← image_comp]
  rfl

/-- The outgoing boundary is the same set of points. -/
theorem image_outBoundary (W : Canon.Bordism X Y) : officialDiffeomorph W '' W.outBoundary =
    (official W).outCollar '' {p | p.1.1 0 = 0} := by
  rw [Canon.Bordism.outBoundary, ← image_swap_zeroSection, ← image_comp]
  rfl

/-- **Elementary bordisms.**  A bordism of the proofs is elementary exactly when the official
bordism on the same points is an elementary cobordism. -/
theorem isElementary_iff_isElementaryCobordism (W : Canon.Bordism X Y) :
    W.IsElementary ↔ (official W).IsElementaryCobordism := by
  constructor
  · rintro ⟨f, hf, hs⟩
    have h := hf.comp_diffeomorph (officialDiffeomorph W).symm
    refine ⟨0, 1, f ∘ (officialDiffeomorph W).symm, one_pos, h.isMorse.1, h.mem_Icc, ?_, ?_,
      fun x hx => ?_, fun x hx y hy => ?_⟩
    · rw [h.preimage_zero, ← image_inBoundary]
      exact ((officialDiffeomorph W).toEquiv.image_eq_preimage_symm _).symm
    · rw [h.preimage_one, ← image_outBoundary]
      exact ((officialDiffeomorph W).toEquiv.image_eq_preimage_symm _).symm
    · have hn := (isNondegenerateCriticalPoint_iff.1 (h.isMorse.2 x hx)).2
      exact ⟨hn.1, hn⟩
    · exact (officialDiffeomorph W).symm.injective
        (hs ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hx)
          ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hy))
  · rintro ⟨a, b, f, hab, hf, hI, ha, hb, hc, hs⟩
    obtain ⟨A, hAdef⟩ : ∃ A : ℝ → ℝ, A = fun t => (t - a) / (b - a) := ⟨_, rfl⟩
    have hba : 0 < b - a := sub_pos.2 hab
    have hA : ContDiff ℝ ∞ A := by rw [hAdef]; fun_prop
    have hA' : ∀ t : ℝ, deriv A t ≠ 0 := fun t => by
      rw [hAdef, deriv_div_const, deriv_sub_const, deriv_id'']
      exact (div_pos one_pos hba).ne'
    have hA0 : ∀ t, A t = 0 ↔ t = a := fun t => by
      rw [hAdef, div_eq_zero_iff, or_iff_left hba.ne', sub_eq_zero]
    have hA1 : ∀ t, A t = 1 ↔ t = b := fun t => by
      rw [hAdef, div_eq_one_iff_eq hba.ne', sub_left_inj]
    have hcrit : ∀ x, Canon.IsCriticalPoint (𝓡∂ (d + 1)) (A ∘ f) x ↔
        Manifold.IsCriticalPoint (𝓡∂ (d + 1)) f x := fun x =>
      Manifold.isCriticalPoint_postcomp_iff (hf.mdifferentiableAt (by simp))
        (hA.differentiable (by simp) _) (hA' _)
    have h0 : (A ∘ f) ⁻¹' {0} = officialDiffeomorph W '' W.inBoundary := by
      rw [image_inBoundary, ← ha]
      ext x
      exact hA0 (f x)
    have h1 : (A ∘ f) ⁻¹' {1} = officialDiffeomorph W '' W.outBoundary := by
      rw [image_outBoundary, ← hb]
      ext x
      exact hA1 (f x)
    have hbd : (𝓡∂ (d + 1)).boundary (official W).carrier =
        officialDiffeomorph W '' W.inBoundary ∪ officialDiffeomorph W '' W.outBoundary := by
      rw [image_inBoundary, image_outBoundary]
      exact (official W).boundary_eq
    have hmem : ∀ x, (A ∘ f) x ∈ Icc (0 : ℝ) 1 := fun x => by
      rw [hAdef]
      exact ⟨div_nonneg (sub_nonneg.2 (hI x).1) hba.le,
        (div_le_one hba).2 (sub_le_sub_right (hI x).2 a)⟩
    have hint : ∀ x, Canon.IsCriticalPoint (𝓡∂ (d + 1)) (A ∘ f) x →
        x ∉ (𝓡∂ (d + 1)).boundary (official W).carrier := fun x hx h =>
      ((𝓡∂ (d + 1)).isBoundaryPoint_iff_not_isInteriorPoint x).1 h (hc x ((hcrit x).1 hx)).1
    have hg : Canon.IsAdaptedMorseFunction (𝓡∂ (d + 1)) (A ∘ f)
        (officialDiffeomorph W '' W.inBoundary) (officialDiffeomorph W '' W.outBoundary) :=
      { isMorse := ⟨hA.contMDiff.comp hf, fun x hx => isNondegenerateCriticalPoint_iff.2
        ⟨((hA.contMDiff.comp hf).of_le (by norm_cast)).contMDiffAt,
          (Manifold.isNondegenerateCriticalPointB_postcomp_iff
            ((hf.of_le (by norm_cast)).contMDiffAt) ((hA.of_le (by norm_cast)).contDiffAt)
            (hA' _)).2 (hc x ((hcrit x).1 hx)).2⟩⟩
        mem_Icc := hmem
        preimage_zero := h0
        preimage_one := h1
        boundary_eq := hbd
        finite_criticalPoints := hs.finite.subset fun x hx => (hcrit x).1 hx
        injOn_criticalPoints := fun x hx y hy _ => hs ((hcrit x).1 hx) ((hcrit y).1 hy)
        criticalValue_mem_Ioo := fun {x} hx =>
          ⟨lt_of_le_of_ne (hmem x).1 fun h => hint x hx (hbd ▸ Or.inl (h0 ▸ h.symm)),
            lt_of_le_of_ne (hmem x).2 fun h => hint x hx (hbd ▸ Or.inr (h1 ▸ h))⟩ }
    have hinj : Injective (officialDiffeomorph W) := (officialDiffeomorph W).injective
    have h := hg.comp_diffeomorph (officialDiffeomorph W)
    rw [preimage_image_eq _ hinj, preimage_image_eq _ hinj] at h
    exact ⟨_, h, fun x hx y hy => hinj
      (hs ((hcrit _).1 ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hx))
        ((hcrit _).1 ((Canon.isCriticalPoint_comp_diffeomorph_iff _).1 hy)))⟩

end OrientedBordism

end Published3.Links
