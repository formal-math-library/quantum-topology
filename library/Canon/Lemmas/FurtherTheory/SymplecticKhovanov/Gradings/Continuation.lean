import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images

/-!
# Gradings continue along isotopies

A grading of a submanifold continues along every family of immersions of it on whose images the
volume forms do not vanish, if the derivatives carry its tangent spaces to those of the images.  For
a compact submanifold it is enough that the immersions are injective.

## Main results

* `FurtherTheory.SymplecticKhovanov.exists_continued_grading_of_tangent`
* `FurtherTheory.SymplecticKhovanov.exists_continued_grading`: for compact submanifolds.
-/

open Set Module EmbeddedKahler Filter Topology
open scoped ContDiff unitInterval

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}

/-- A grading of a submanifold `L` continues along the maps `f s`, for `s` in `[0, T]`, if their
derivatives carry its tangent spaces to those of the images, and if the volume forms are continuous
on a set `S` of tuples of vectors that contains the bases of the tangent spaces of all images, and
do not vanish on these bases. -/
theorem exists_continued_grading_of_tangent {L : Set E} (hL : HigherBord.IsSubmanifold d L)
    {f : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T)
    (him : ∀ s ∈ Icc 0 T, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (f s) y v = 0 → v = 0)
    (ht : ∀ s ∈ Icc 0 T, ∀ y ∈ L, tangent (f s '' L) (f s y) =
      (tangent L y).map (fderiv ℝ (f s) y : E →ₗ[ℝ] E))
    (hfc : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc 0 T ×ˢ L))
    (hfd : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (Icc 0 T ×ˢ L))
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {S : Set (E × (Fin d → E))}
    (hη : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2) S)
    (hS : ∀ s ∈ Icc 0 T, ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent (f s '' L) (f s y)) → (f s y, v) ∈ S ∧ η (f s y) v ≠ 0)
    {θ : E → ℝ} (hθ : ContinuousOn θ L)
    (hθ0 : ∀ y ∈ L, HasSquaredPhase (η (f 0 y)) (tangent (f 0 '' L) (f 0 y))
      (Circle.exp (2 * Real.pi * θ y))) :
    ∃ Θ : E → ℝ → ℝ, ContinuousOn (Function.uncurry Θ) (L ×ˢ Icc 0 T) ∧
      (∀ y ∈ L, Θ y 0 = θ y) ∧ ∀ y ∈ L, ∀ s ∈ Icc 0 T,
        HasSquaredPhase (η (f s y)) (tangent (f s '' L) (f s y))
          (Circle.exp (2 * Real.pi * Θ y s)) := by
  classical
  have hmem : ∀ t : I, T * t ∈ Icc 0 T := fun t =>
    ⟨mul_nonneg hT t.2.1, mul_le_of_le_one_right hT t.2.2⟩
  let j : I × L → ℝ × E := fun p => (T * p.1, p.2)
  have hj : Continuous j := by fun_prop
  have hjm : ∀ p, j p ∈ Icc 0 T ×ˢ L := fun p => ⟨hmem p.1, p.2.2⟩
  obtain ⟨F, hF⟩ := exists_continuousMap_phase (X := I × L)
    (Λ := fun p => tangent (f (T * p.1) '' L) (f (T * p.1) p.2)) (η := fun p => η (f (T * p.1) p.2))
    fun p => by
    obtain ⟨v, hv, h⟩ := exists_frame_tangent hL p.2
    let w : I × L → Fin d → E := fun q i => fderiv ℝ (f (T * q.1)) q.2 (v q.2 i)
    have hw : ContinuousAt w p := continuousAt_pi.2 fun i =>
      (hfd.comp_continuous hj hjm).continuousAt.clm_apply
        ((continuousAt_pi.1 (hv.comp continuousAt_snd)) i)
    have h1 : ∀ᶠ q : I × L in 𝓝 p, LinearIndependent ℝ (w q) ∧
        Submodule.span ℝ (range (w q)) = tangent (f (T * q.1) '' L) (f (T * q.1) q.2) := by
      filter_upwards [continuousAt_snd.eventually h] with q hq
      have h2 := ht _ (hmem q.1) q.2 q.2.2
      refine ⟨hq.1.map_injOn (fderiv ℝ (f (T * q.1)) q.2 : E →ₗ[ℝ] E) fun a ha b hb hab => ?_, ?_⟩
      · rw [hq.2] at ha hb
        exact sub_eq_zero.1 (him _ (hmem q.1) q.2 q.2.2 _ (sub_mem ha hb) (by
          rw [map_sub, sub_eq_zero]
          exact hab))
      · rw [h2, ← hq.2, Submodule.map_span, ← range_comp]
        rfl
    have h3 : ∀ᶠ q : I × L in 𝓝 p, (f (T * q.1) q.2, w q) ∈ S ∧ η (f (T * q.1) q.2) (w q) ≠ 0 :=
      h1.mono fun q hq => hS _ (hmem q.1) q.2 q.2.2 _ hq.1 fun i =>
        hq.2 ▸ Submodule.subset_span (mem_range_self i)
    refine ⟨w, ?_, (h3.and h1).mono fun q hq => ⟨hq.1.2, hq.2⟩⟩
    exact (hη _ h3.self_of_nhds.1).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨((hfc.comp_continuous hj hjm).continuousAt.prodMk hw).tendsto, h3.mono fun q hq => hq.1⟩)
  obtain ⟨Θ, ⟨h1, h2⟩, -⟩ := exists_lift_homotopy F
    ⟨L.domRestrict θ, continuousOn_iff_continuous_domRestrict.1 hθ⟩ fun y => by
      have h3 := hF (0, y)
      simp only [Icc.coe_zero, mul_zero] at h3
      exact phase_unique (hθ0 y y.2) h3
  have h3 : ∀ s ∈ Icc 0 T, T * (projIcc 0 1 zero_le_one (s / T) : I) = s := fun s hs => by
    rcases hT.eq_or_lt with rfl | hT'
    · rw [zero_mul]
      exact (le_antisymm hs.2 hs.1).symm
    · rw [projIcc_of_mem zero_le_one ⟨div_nonneg hs.1 hT, div_le_one_of_le₀ hs.2 hT⟩]
      exact mul_div_cancel₀ s hT'.ne'
  refine ⟨fun y s => if h : y ∈ L then Θ (projIcc 0 1 zero_le_one (s / T), ⟨y, h⟩) else 0, ?_,
    fun y hy => ?_, fun y hy s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h4 : Continuous fun p : ↥(L ×ˢ Icc 0 T) =>
        Θ (projIcc 0 1 zero_le_one (p.1.2 / T), ⟨p.1.1, p.2.1⟩) := by
      refine Θ.continuous.comp (Continuous.prodMk (continuous_projIcc.comp ?_) ?_) <;> fun_prop
    exact h4.congr fun p => by simp [Function.uncurry, p.2.1]
  · simp only [hy, dite_true, zero_div]
    rw [projIcc_left]
    exact h2 ⟨y, hy⟩
  · have h4 := hF (projIcc 0 1 zero_le_one (s / T), ⟨y, hy⟩)
    rw [← h1] at h4
    simp only [h3 s hs] at h4
    simpa only [hy, dite_true] using h4

/-- A grading of a compact submanifold `L` continues along the injective maps `f s`, for `s` in
`[0, T]`, if the volume forms are continuous on a set `S` of tuples of vectors that contains the
bases of the tangent spaces of all images, and do not vanish on these bases. -/
theorem exists_continued_grading {L : Set E} (hc : IsCompact L) (hL : HigherBord.IsSubmanifold d L)
    {f : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T) (hf : ∀ s ∈ Icc 0 T, ContDiff ℝ ∞ (f s))
    (hi : ∀ s ∈ Icc 0 T, InjOn (f s) L)
    (him : ∀ s ∈ Icc 0 T, ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ (f s) y v = 0 → v = 0)
    (hfc : ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc 0 T ×ˢ L))
    (hfd : ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (Icc 0 T ×ˢ L))
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {S : Set (E × (Fin d → E))}
    (hη : ContinuousOn (fun p : E × (Fin d → E) => η p.1 p.2) S)
    (hS : ∀ s ∈ Icc 0 T, ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent (f s '' L) (f s y)) → (f s y, v) ∈ S ∧ η (f s y) v ≠ 0)
    {θ : E → ℝ} (hθ : ContinuousOn θ L)
    (hθ0 : ∀ y ∈ L, HasSquaredPhase (η (f 0 y)) (tangent (f 0 '' L) (f 0 y))
      (Circle.exp (2 * Real.pi * θ y))) :
    ∃ Θ : E → ℝ → ℝ, ContinuousOn (Function.uncurry Θ) (L ×ˢ Icc 0 T) ∧
      (∀ y ∈ L, Θ y 0 = θ y) ∧ ∀ y ∈ L, ∀ s ∈ Icc 0 T,
        HasSquaredPhase (η (f s y)) (tangent (f s '' L) (f s y))
          (Circle.exp (2 * Real.pi * Θ y s)) :=
  exists_continued_grading_of_tangent hL hT him
    (fun s hs => (isSubmanifold_image hc hL (hf s hs) (hi s hs) (him s hs)).2) hfc hfd hη hS hθ hθ0

end FurtherTheory.SymplecticKhovanov
