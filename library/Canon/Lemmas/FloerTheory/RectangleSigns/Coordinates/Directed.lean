/-
Coordinates of sign one that move with a falling evaluation or with the height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Positive

/-!
# Directed coordinates

At a rectangle of a curve let the height column and an equation at a point frame, with the sign
`s`.  Then near it a coordinate of sign one, times `-s`, grows where the value of the equation
falls.  Where the linearisation at a fixed height is a bijection of sign `s`, the height is such
an equation, and `s` times a coordinate of sign one grows with the height.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_positiveRectangleCoordinate_order`: the order
  of an equation.
* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_positiveRectangleCoordinate_height`: the
  height.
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

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The coordinate of the opposite equation is the opposite one. -/
theorem rectangleCoordinate_neg (α : ℝ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    rectangleCoordinate h Ψ (-α) p₀ (-ℓ) q = -rectangleCoordinate h Ψ α p₀ ℓ q := by
  simp [rectangleCoordinate]
  ring

/-- A bijection in the sections is framed by the height as the equation. -/
theorem isFraming_coordinateBorder_height {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ × W →L[ℝ] E}
    (hb : Function.Bijective (D.comp (ContinuousLinearMap.inr ℝ ℝ W))) :
    (coordinateBorder D 1 0).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
        ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) ∧
      (emptyColumns : Border W E).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
        ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  constructor
  · refine (isFraming_coordinateBorder_iff D).2 ⟨fun p q hpq => ?_, fun f => ?_⟩
    · simp only [Prod.mk.injEq, zero_apply, add_zero, one_mul] at hpq
      obtain ⟨hD, ht⟩ := hpq
      have e₁ := apply_height_add D p.1 p.2
      have e₂ := apply_height_add D q.1 q.2
      rw [Prod.mk.eta] at e₁ e₂
      rw [e₁, e₂, ht, add_left_inj] at hD
      exact Prod.ext ht (hb.1 hD)
    · obtain ⟨w, hw⟩ := hb.2 (f.1 - f.2 • D (1, 0))
      exact ⟨(f.2, w), Prod.ext (by simp [apply_height_add D f.2 w, hw]) (by simp)⟩
  · refine ⟨fun j => j.elim0, fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
      fun _ _ _ => funext fun i => i.elim0, ?_⟩
    show ∀ f ∈ ((⊤ : Submodule ℝ E) : Set E), ∀ y : Fin 0 → ℝ,
      ∃! p : W × (Fin 0 → ℝ), p.1 ∈ ((⊤ : Submodule ℝ W) : Set W) ∧
        Border.extend (D.comp (ContinuousLinearMap.inr ℝ ℝ W)) (Fin.elim0 : Fin 0 → E)
          (fun _ => Fin.elim0) (0 : Matrix (Fin 0) (Fin 0) ℝ) p = (f, y)
    intro f _ y
    obtain ⟨w, hw⟩ := hb.2 f
    refine ⟨(w, Fin.elim0), ⟨trivial, Prod.ext (by simpa [Border.extend] using hw)
      (funext fun i => i.elim0)⟩, fun p hp => Prod.ext (hb.1 ?_) (funext fun i => i.elim0)⟩
    exact ((by simpa [Border.extend] using congrArg Prod.fst hp.2 : _ = f)).trans hw.symm

variable [CompactSpace S] (hS : IsRectangleSpace a b c e J x y z v M)
  (ho : IsRectangleOrientation a b c e J M o) (φ : OpenPartialHomeomorph M ℝ)
  (hu : u ∈ φ.source) (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ)
include hS ho hu hr

/-- **The order of an equation.**  A coordinate of sign one, times minus the sign of the equation,
grows where the value of the equation falls. -/
theorem IsRectangleSpace.exists_positiveRectangleCoordinate_order {α : ℝ} {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ rectangleStrip h) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh q₀))) (sliceLinearization J hh Φ δ ξ)) :
    ∃ f ∈ positiveRectangleCoordinates a b c e J M o, u ∈ f.1 ∧ ∃ V ∈ 𝓝 u,
      ContinuousOn (fun w : M => rectangleCoordinate h Ψ α q₀ ℓ w.1) V ∧
      InjOn (fun w : M => rectangleCoordinate h Ψ α q₀ ℓ w.1) V ∧
      ∀ p ∈ V, ∀ q ∈ V,
        rectangleCoordinate h Ψ α q₀ ℓ q.1 < rectangleCoordinate h Ψ α q₀ ℓ p.1 ↔
          ((-o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
              (ℓ.comp (rectangleEval hh q₀))) : ℤ) : ℝ) * f.2 p <
            ((-o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
              (ℓ.comp (rectangleEval hh q₀))) : ℤ) : ℝ) * f.2 q := by
  obtain ⟨β, p₁, ℓ₁, hp₁, hf₁, hs₁⟩ := exists_interior_sign_one_of_framing ho hr hf
  obtain ⟨f, hfm, huf, hfe⟩ :=
    hS.exists_positiveRectangleCoordinate_of_sign ho φ hu hr hp₁ hf₁ hs₁
  obtain ⟨N, hN, hi⟩ := hS.exists_nhds_injOn hr hq₀ hf
  obtain ⟨γ, -, -, -, -, -, -, -, hread⟩ := hS.exists_inverse hr hq₀ hf
  obtain ⟨V, hV, hcont, hord⟩ : ∃ V ∈ 𝓝 u,
      ContinuousOn (fun w : M => rectangleCoordinate h Ψ α q₀ ℓ w.1) V ∧ ∀ p ∈ V, ∀ q ∈ V,
        rectangleCoordinate h Ψ α q₀ ℓ q.1 < rectangleCoordinate h Ψ α q₀ ℓ p.1 ↔
          ((-o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
              (ℓ.comp (rectangleEval hh q₀))) : ℤ) : ℝ) * f.2 p <
            ((-o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
              (ℓ.comp (rectangleEval hh q₀))) : ℤ) : ℝ) * f.2 q := by
    rcases ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr hf with hs | hs
    · obtain ⟨V, hV, hVord⟩ := hS.order_iff_same_reading ho φ hu hr hq₀
        (mem_rectangleStrip_of_interior hp₁) hf hf₁ (hs₁.trans hs.symm)
      refine ⟨_, inter_mem hV (hread univ univ_mem), fun w hw =>
        (IsRectangleSpace.continuousAt_coordinate hw.2.2 α hq₀ ℓ).continuousWithinAt,
        fun p hp q hq => (hVord q hq.1 p hp.1).trans ?_⟩
      rw [hs, hfe]
      push_cast
      constructor <;> intro <;> linarith
    · obtain ⟨V, hV, hVord⟩ := hS.order_iff_same_reading (α := -α) (ℓ := -ℓ) ho φ hu hr hq₀
        (mem_rectangleStrip_of_interior hp₁)
        (by rw [ContinuousLinearMap.neg_comp]; exact isFraming_coordinateBorder_neg hf) hf₁
        (by rw [hs₁, ContinuousLinearMap.neg_comp, ho.sign_neg hr hf, hs, neg_neg])
      refine ⟨_, inter_mem hV (hread univ univ_mem), fun w hw =>
        (IsRectangleSpace.continuousAt_coordinate hw.2.2 α hq₀ ℓ).continuousWithinAt,
        fun p hp q hq => ?_⟩
      have key := hVord p hp.1 q hq.1
      simp only [rectangleCoordinate_neg, neg_lt_neg_iff] at key
      rw [key, hs, hfe]
      push_cast
      constructor <;> intro <;> linarith
  exact ⟨f, hfm, huf, V ∩ N, inter_mem hV hN, hcont.mono inter_subset_left,
    hi.mono inter_subset_right, fun p hp q hq => hord p hp.1 q hq.1⟩

/-- **The height.**  Where the linearisation at a fixed height is a bijection, a coordinate of sign
one is its sign times the height. -/
theorem IsRectangleSpace.exists_positiveRectangleCoordinate_height
    (hb : Function.Bijective (sliceLinearization J hh Φ δ ξ)) :
    (o h hh Φ δ ξ emptyColumns = 1 ∨ o h hh Φ δ ξ emptyColumns = -1) ∧
    ∃ f ∈ positiveRectangleCoordinates a b c e J M o, u ∈ f.1 ∧ ∀ p q : M, p.1.1 < q.1.1 →
      (o h hh Φ δ ξ emptyColumns : ℝ) * f.2 p < (o h hh Φ δ ξ emptyColumns : ℝ) * f.2 q := by
  obtain ⟨hf, he⟩ := isFraming_coordinateBorder_height (D := heightLinearization J hh Φ δ ξ) hb
  refine ⟨ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr he, ?_⟩
  have hint : ((1 : ℝ) / 2, (0 : ℝ)) ∈ interior strip := by
    rw [Punctured.interior_strip_eq_openStrip]
    exact ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  have h0 : (0 : (Fin d → ℂ) →L[ℝ] ℝ).comp (rectangleEval hh ((1 : ℝ) / 2, (0 : ℝ))) = 0 :=
    ContinuousLinearMap.zero_comp _
  have hsign : o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) 1 0) =
      o h hh Φ δ ξ emptyColumns :=
    (ho.mul_relSign u.1 u.2 h hh Φ Ψ δ ξ _ _ hr he hf).trans
      ((congrArg _ (relSign_empty_coordinateBorder _ he hf)).trans (mul_one _))
  rcases ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr he with hs | hs
  · obtain ⟨f, hfm, huf, hfe⟩ := hS.exists_positiveRectangleCoordinate_of_sign ho φ hu hr hint
      (α := 1) (ℓ := 0) (by rw [h0]; exact hf) (by rw [h0, hsign, hs])
    refine ⟨f, hfm, huf, fun p q hpq => ?_⟩
    simp [hfe, hs, rectangleCoordinate, hpq]
  · obtain ⟨f, hfm, huf, hfe⟩ := hS.exists_positiveRectangleCoordinate_of_sign ho φ hu hr hint
      (α := -1) (ℓ := -0)
      (by rw [ContinuousLinearMap.neg_comp, h0]; exact isFraming_coordinateBorder_neg hf)
      (by rw [ContinuousLinearMap.neg_comp, h0, ho.sign_neg hr hf, hsign, hs, neg_neg])
    refine ⟨f, hfm, huf, fun p q hpq => ?_⟩
    simp [hfe, hs, rectangleCoordinate, hpq]

end FloerTheory.RectangleSigns

end
