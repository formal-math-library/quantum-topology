/-
The coordinates of sign one orient a curve of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Orders
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Regular
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds

/-!
# The orientation of the rectangles of index zero

In a space of rectangles that is a curve, let the linearisation in the height and the section be
onto with a kernel of dimension one at some reading of every rectangle.  Then an equation at an
interior point whose border has the sign one is a coordinate near the rectangle, and these
coordinates orient the space.

## Main results

* `FloerTheory.RectangleSigns.exists_interior_sign_one`: an equation of sign one.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_positiveRectangleCoordinate_of_sign`: its
  coordinate.
* `FloerTheory.RectangleSigns.IsRectangleSpace.isOrientingFamily_positiveRectangleCoordinates`:
  the orientation.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o : RectangleSignFunction S d} {h : ℝ} {hh : 1 / 5 ≤ h}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ : ℝ} {ξ : RectangleW d hh} {u : M}

/-- A point inside the strip is one of the strip of a rectangle. -/
theorem mem_rectangleStrip_of_interior {k : ℝ} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ interior strip) :
    p₀ ∈ rectangleStrip k :=
  openStrip_subset_rectangleStrip k (Punctured.interior_strip_eq_openStrip ▸ hp₀)

/-- A section with no value inside the strip is zero. -/
theorem eq_zero_of_rep_interior {w : RectangleW d hh}
    (hw : ∀ p₀ ∈ interior strip, Punctured.rep w p₀ = 0) : w = 0 := by
  refine Punctured.eq_zero_of_rep_ae (by norm_num) (by norm_num) ?_
  filter_upwards [Punctured.ae_mem_interior ({0, h} : Finset ℝ)] with p₀ hp₀
  exact hw p₀ hp₀

/-- **An equation at an interior point with the sign one**, where the linearisation is onto with a
kernel spanned by one vector. -/
theorem exists_interior_sign_one (ho : IsRectangleOrientation a b c e J M o)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ)
    (hD : Function.Surjective (heightLinearization J hh Φ δ ξ)) {k : ℝ × RectangleW d hh}
    (hk : heightLinearization J hh Φ δ ξ k = 0) (hne : k ≠ 0)
    (hspan : ∀ w, heightLinearization J hh Φ δ ξ w = 0 → ∃ s : ℝ, s • k = w) :
    ∃ (α : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p₀ ∈ interior strip ∧
      IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ) ∧
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) = 1 := by
  obtain ⟨α, p₀, ℓ, hp₀, hval⟩ : ∃ (α : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
      p₀ ∈ interior strip ∧ α * k.1 + ℓ (Punctured.rep k.2 p₀) ≠ 0 := by
    have hint : ((1 : ℝ) / 2, (0 : ℝ)) ∈ interior strip := by
      rw [Punctured.interior_strip_eq_openStrip]
      exact ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
    by_cases ht : k.1 = 0
    · have hk2 : k.2 ≠ 0 := fun h0 => hne (Prod.ext ht h0)
      obtain ⟨q₁, hq₁, hnz⟩ : ∃ q₁ ∈ interior strip, Punctured.rep k.2 q₁ ≠ 0 := by
        by_contra h
        push Not at h
        exact hk2 (eq_zero_of_rep_interior h)
      obtain ⟨ℓ, hℓ⟩ := exists_dual_vector ℝ (Punctured.rep k.2 q₁) (norm_ne_zero_iff.2 hnz)
      exact ⟨0, q₁, ℓ, hq₁, by simpa [hℓ.2] using hnz⟩
    · exact ⟨1, _, 0, hint, by simpa using ht⟩
  have hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ) :=
    isFraming_coordinateBorder_of_kernel _ hD hk hspan (by simpa using hval)
  rcases ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr hf with e | e
  · exact ⟨α, p₀, ℓ, hp₀, hf, e⟩
  · refine ⟨-α, p₀, -ℓ, hp₀, ?_, ?_⟩
    · rw [ContinuousLinearMap.neg_comp]
      exact isFraming_coordinateBorder_neg hf
    · rw [ContinuousLinearMap.neg_comp, ho.sign_neg hr hf, e, neg_neg]

/-- An equation that frames gives one at an interior point with the sign one. -/
theorem exists_interior_sign_one_of_framing (ho : IsRectangleOrientation a b c e J M o)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {α : ℝ} {g : RectangleW d hh →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ)) :
    ∃ (α : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p₀ ∈ interior strip ∧
      IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ) ∧
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
          (ℓ.comp (rectangleEval hh p₀))) = 1 := by
  obtain ⟨⟨t, η⟩, hk, h1⟩ := exists_kernel_of_isFraming _ hf
  have hb := (isFraming_coordinateBorder_iff _).1 hf
  refine exists_interior_sign_one ho hr (fun f => ?_) hk (fun h0 => ?_) fun w hw =>
    ⟨α * w.1 + g w.2, hb.1 ?_⟩
  · obtain ⟨w, hw⟩ := hb.2 (f, 0)
    exact ⟨w, congrArg Prod.fst hw⟩
  · simp [Prod.mk_eq_zero.1 h0] at h1
  · refine Prod.ext (by simp [hw, map_smul, hk, -Prod.smul_mk]) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
    linear_combination (α * w.1 + g w.2) * h1

variable [CompactSpace S] (hS : IsRectangleSpace a b c e J x y z v M)
  (ho : IsRectangleOrientation a b c e J M o)
include hS ho

/-- **The coordinate of an equation of sign one.** -/
theorem IsRectangleSpace.exists_positiveRectangleCoordinate_of_sign
    (φ : OpenPartialHomeomorph M ℝ) (hu : u ∈ φ.source)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {α : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interior strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ))
    (hs : o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) = 1) :
    ∃ f ∈ positiveRectangleCoordinates a b c e J M o, u ∈ f.1 ∧
      f.2 = fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1 := by
  obtain ⟨N, hN, hi⟩ := hS.exists_nhds_injOn hr (mem_rectangleStrip_of_interior hp₀) hf
  obtain ⟨U, hU, hUo, huU⟩ := eventually_nhds_iff.1 ((Filter.eventually_mem_set.2 hN).and
    (hS.eventually_sign_eq hr ho φ hu (mem_rectangleStrip_of_interior hp₀) hf))
  refine ⟨(U, fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1), ⟨hUo, fun w hw => ?_,
    hi.mono fun w hw => (hU w hw).1, fun w hw => ?_⟩, huU, rfl⟩
  · obtain ⟨δ', ξ', hr', -, -⟩ := (hU w hw).2
    exact (IsRectangleSpace.continuousAt_coordinate hr' α
      (mem_rectangleStrip_of_interior hp₀) ℓ).continuousWithinAt
  · obtain ⟨δ', ξ', hr', hf', hs'⟩ := (hU w hw).2
    exact ⟨h, hh, Φ, Ψ, δ', ξ', α, p₀, ℓ, hr', hp₀, hf', hs'.trans hs, .rfl⟩

/-- **The coordinates of sign one orient the space.** -/
theorem IsRectangleSpace.isOrientingFamily_positiveRectangleCoordinates
    (hM : ∀ w : M, ∃ φ : OpenPartialHomeomorph M ℝ, w ∈ φ.source)
    (hreg : ∀ w : M, ∃ (h : ℝ) (hh : 1 / 5 ≤ h)
      (Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ) (δ : ℝ) (ξ : RectangleW d hh),
      IsRectangleReading a b c e J w.1 hh Φ Ψ δ ξ ∧
      Function.Surjective (heightLinearization J hh Φ δ ξ) ∧
      Module.finrank ℝ (heightLinearization J hh Φ δ ξ).ker = 1) :
    GLUB.IsOrientingFamily (positiveRectangleCoordinates a b c e J M o) := by
  refine ⟨fun f hf => hf.1, fun f hf => hf.2.1, fun f hf => hf.2.2.1, fun w => ?_,
    fun f hf g hg w hw => ?_⟩
  · obtain ⟨h, hh, Φ, Ψ, δ, ξ, hr, hsurj, hker⟩ := hreg w
    have : Module.Free ℝ (heightLinearization J hh Φ δ ξ).ker :=
      Module.Free.of_divisionRing ℝ _
    obtain ⟨⟨k, hk⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
    obtain ⟨α, p₀, ℓ, hp₀, hf, hs⟩ := exists_interior_sign_one ho hr hsurj hk
      (fun h0 => hne (Subtype.ext h0))
      fun w' hw' => (hspan ⟨w', hw'⟩).imp fun _ h => congrArg Subtype.val h
    obtain ⟨φ, hφ⟩ := hM w
    obtain ⟨f, hfm, hwf, -⟩ :=
      hS.exists_positiveRectangleCoordinate_of_sign ho φ hφ hr hp₀ hf hs
    exact ⟨f, hfm, hwf⟩
  obtain ⟨h, hh, Φ, Ψ, δ, ξ, α, p₀, ℓ, hr, hp₀, hfr, hs, he⟩ := hf.2.2.2 w hw.1
  obtain ⟨h', hh', Φ', Ψ', δ', ξ', α', p₁, ℓ', hr', hp₁, hfr', hs', he'⟩ := hg.2.2.2 w hw.2
  obtain ⟨φ, hφ⟩ := hM w
  obtain ⟨V, hV, hord⟩ := hS.order_iff_of_interior ho φ hφ hr hr' hp₀ hp₁ hfr hfr'
    (hs'.trans hs.symm)
  refine ⟨_, inter_mem hV (he.and he'), fun p hp q hq => ?_⟩
  rw [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  exact hord p hp.1 q hq.1

end FloerTheory.RectangleSigns

end
