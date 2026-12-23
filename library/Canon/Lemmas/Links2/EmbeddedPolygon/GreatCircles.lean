import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleComplement
import Canon.Lemmas.FloerAnalysis.Diagram.GreatCircleCrossings
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# The corners of the bigons of two great circles

The real circle and the unit circle cut the Riemann sphere into four bigons.  At both crossings
every bigon has one quarter, and the complement of a bigon has three.
-/

noncomputable section

open Set Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.GreatCircles
open HeegaardFloer.SphereMaslov Canon.Models.RiemannSphereOnePoint

namespace Published2.EmbeddedPolygon

section General

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Set S} {f : S → ℤ}

/-- The middle of a quarter of a crossing chart lies in the quarter. -/
theorem quadrantPoint_mem (c : OpenPartialHomeomorph (univ : Set S) ℂ) (j : ZMod 4) :
    quadrantPoint c j ∈ cornerSet c j := by
  refine ⟨(1 + Complex.I) / 2 * Complex.I ^ j.val, ?_, rfl⟩
  have hI : Complex.I ^ j.val * (-Complex.I) ^ j.val = 1 := by
    rw [← mul_pow]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one, Complex.norm_def,
      Real.sqrt_lt' one_pos]
    norm_num [Complex.normSq_apply]
  · rw [mul_assoc, hI]; norm_num
  · rw [mul_assoc, hI]; norm_num

/-- The middle of a quarter of a crossing chart lies off the curves. -/
theorem quadrantPoint_mem_offCurves {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) (j : ZMod 4) :
    quadrantPoint c j ∈ offCurves a b := by
  rw [offCurves, Set.compl_eq_univ_sdiff]
  exact hc.cornerSet_subset j (quadrantPoint_mem c j)

/-- For a function that is constant on the regions the mean of the coefficients at a crossing can be
read in any crossing chart. -/
theorem pointMeasureAt_eq {p : S} {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c)
    (hf : ∀ R ∈ regions a b, ∀ q ∈ R, ∀ q' ∈ R, f q = f q') :
    pointMeasureAt a b f p = (∑ j, (f (quadrantPoint c j) : ℚ)) / 4 := by
  have hoff : offCurves a b = univ \ (curveUnion a ∪ curveUnion b) := Set.compl_eq_univ_sdiff _
  have h : IsCrossing a b p := ⟨c, hc⟩
  have hc₀ : IsCrossingChart univ (curveUnion a) (curveUnion b) p (crossingChart h) :=
    Classical.choose_spec h
  obtain ⟨σ, hσ⟩ := hc₀.exists_perm hc
  have key : ∀ j, f (quadrantPoint (crossingChart h) j) = f (quadrantPoint c (σ j)) := fun j => by
    have hy := quadrantPoint_mem_offCurves hc (σ j)
    refine hf _ ⟨_, hy, rfl⟩ _ ?_ _ (mem_connectedComponentIn hy)
    rw [hoff] at hy ⊢
    exact (hσ j _).2 ((hc.cornerSet_subset_iff _ _).2
      ⟨_, quadrantPoint_mem c _, mem_connectedComponentIn hy⟩) (quadrantPoint_mem _ _)
  rw [pointMeasureAt, dif_pos h]
  simp only [key]
  rw [Equiv.sum_comp σ fun j => (f (quadrantPoint c j) : ℚ)]

end General

/-- The union of a family of one set. -/
theorem curveUnion_one {T : Type*} (γ : Fin 1 → Set T) : curveUnion γ = γ 0 := by
  ext x
  simp [curveUnion, Fin.exists_fin_one]

/-- The complement of the two great circles. -/
theorem offCurves_greatCircles : offCurves realCircle unitCircle = offCircles := by
  rw [offCurves, offCircles, curveUnion_one, curveUnion_one, Set.compl_eq_univ_sdiff]

/-- The regions of the two great circles are the four bigons. -/
theorem exists_eq_sphereRegion {R : Set (OnePoint ℂ)} (hR : R ∈ regions realCircle unitCircle) :
    ∃ i, R = sphereRegion i := by
  obtain ⟨x, hx, rfl⟩ := hR
  rw [offCurves_greatCircles] at hx ⊢
  obtain ⟨i, hi⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hx)
  exact ⟨i, connectedComponentIn_offCircles hi⟩

/-- The crossing charts at the two common points `1` and `-1` of the circles. -/
theorem isCrossingChart_greatCircles {s : ℂ} (hs : s = 1 ∨ s = -1) :
    IsCrossingChart univ (curveUnion realCircle) (curveUnion unitCircle) (s : OnePoint ℂ)
      (crossingChartAt s (by rcases hs with rfl | rfl <;> simp)) := by
  rw [curveUnion_one, curveUnion_one]
  exact isCrossingChart_crossingMap hs

/-- The crossings of the two great circles are `1` and `-1`. -/
theorem isCrossing_greatCircles_iff {x : OnePoint ℂ} :
    IsCrossing realCircle unitCircle x ↔ ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ x = s := by
  constructor
  · rintro ⟨c, hc⟩
    have h0 := hc.2.2 0 (by simp)
    rw [hc.2.1, curveUnion_one, curveUnion_one] at h0
    exact (mem_both_iff.1 ⟨h0.1.2 rfl, h0.2.2 rfl⟩).elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, isCrossingChart_greatCircles hs⟩

/-- The indicator of a bigon is constant on the regions. -/
theorem indicator_constant (i : Fin 4) :
    ∀ R ∈ regions realCircle unitCircle, ∀ q ∈ R, ∀ q' ∈ R,
      (sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) q = (sphereRegion i).indicator 1 q' := by
  intro R hR q hq q' hq'
  obtain ⟨j, rfl⟩ := exists_eq_sphereRegion hR
  by_cases h : j = i
  · subst h; simp [indicator, hq, hq']
  · simp [indicator, disjoint_left.1 (disjoint_sphereRegion h) hq,
      disjoint_left.1 (disjoint_sphereRegion h) hq']

/-- At both crossings every bigon has one of the four quarters. -/
theorem pointMeasureAt_indicator (i : Fin 4) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt realCircle unitCircle ((sphereRegion i).indicator 1) (s : OnePoint ℂ) =
      1 / 4 := by
  rw [pointMeasureAt_eq (isCrossingChart_greatCircles hs) (indicator_constant i)]
  have key : ∀ (t : ZMod 4 → Fin 4), Function.Injective t → ∀ q : ZMod 4 → OnePoint ℂ,
      (∀ j, q j ∈ sphereRegion (t j)) →
      ∑ j, (((sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) (q j) : ℤ) : ℚ) = 1 := by
    intro t ht q hq
    obtain ⟨j₀, hj₀⟩ := (Finite.injective_iff_surjective_of_equiv
      (ZMod.finEquiv 4).toEquiv.symm).1 ht i
    rw [Finset.sum_eq_single j₀]
    · simp [indicator, hj₀ ▸ hq j₀]
    · intro j _ hj
      have : t j ≠ i := fun h => hj (ht (h.trans hj₀.symm))
      simp [indicator, disjoint_left.1 (disjoint_sphereRegion this) (hq j)]
    · exact fun h => absurd (Finset.mem_univ _) h
  rcases hs with rfl | rfl
  · rw [key quarterRegionOne (by decide) (quadrantPoint (crossingChartAt 1 (by simp)))
      fun j => (crossingMap_quarter_mem j).1]
  · rw [key quarterRegionNegOne (by decide) (quadrantPoint (crossingChartAt (-1) (by simp)))
      fun j => (crossingMap_quarter_mem j).2]

/-- At both crossings the complement of a bigon has three of the four quarters. -/
theorem pointMeasureAt_complement {s : ℂ} (hs : s = 1 ∨ s = -1) :
    pointMeasureAt realCircle unitCircle complementWeight (s : OnePoint ℂ) = 3 / 4 := by
  have h := pointMeasureAt_indicator 0 hs
  have hc : IsCrossing realCircle unitCircle (s : OnePoint ℂ) :=
    ⟨_, isCrossingChart_greatCircles hs⟩
  rw [pointMeasureAt, dif_pos hc] at h ⊢
  simp only [complementWeight, bigonWeight, Int.cast_sub, Int.cast_one, Finset.sum_sub_distrib]
  have h4 : ∑ _j : ZMod 4, (1 : ℚ) = 4 := by simp [ZMod.card]
  rw [h4]
  linarith

/-- The support of a bigon. -/
theorem support_bigonWeight :
    {q ∈ offCurves realCircle unitCircle | bigonWeight q = 1} = sphereRegion 0 := by
  rw [offCurves_greatCircles]
  ext q
  constructor
  · rintro ⟨-, h⟩
    by_contra hq
    simp [bigonWeight, indicator, hq] at h
  · intro h
    exact ⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨0, h⟩, by simp [bigonWeight, indicator, h]⟩

end Published2.EmbeddedPolygon
