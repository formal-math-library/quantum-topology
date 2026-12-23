/-
The orders that two coordinates of rectangles give near a common point.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Inverse
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Transition

/-!
# Orders of coordinates

Two coordinates at one rectangle of a curve of rectangles order the nearby rectangles alike
exactly when the borders of their equations have one sign: in one chart family by the comparison
on the kernel, and between two chart families, at interior points, by the tangent of the curve.

## Main results

* `FloerTheory.RectangleSigns.exists_nhds_order_iff`: an order from positive slopes.
* `FloerTheory.RectangleSigns.IsRectangleOrientation.sign_neg`: the opposite equation.
* `FloerTheory.RectangleSigns.IsRectangleSpace.order_iff_same_reading`: in one chart family.
* `FloerTheory.RectangleSigns.IsRectangleSpace.order_iff_of_interior`: between two of them.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

/-- Near a point of a curve two continuous injective functions that move alike from it give one
order. -/
theorem exists_nhds_order_iff {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M ℝ)
    {u : M} (hu : u ∈ φ.source) {f g : M → ℝ} {N : Set M} (hN : N ∈ 𝓝 u)
    (hf : ∀ w ∈ N, ContinuousAt f w) (hg : ∀ w ∈ N, ContinuousAt g w) (hfi : InjOn f N)
    (hgi : InjOn g N) (hs : ∀ w ∈ N, w ≠ u → 0 < (g w - g u) * (f w - f u)) :
    ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V, f a < f b ↔ g a < g b := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hu))
    ((φ.continuousAt_symm (φ.map_source hu)).eventually_mem
      (show N ∈ 𝓝 (φ.symm (φ u)) from (φ.left_inv hu).symm ▸ hN)))
  set x₀ := φ u
  have hI : Ioo (x₀ - r) (x₀ + r) = Metric.ball x₀ r := (Real.ball_eq_Ioo x₀ r).symm
  have hlt : x₀ - r < x₀ + r := by linarith
  have hmem : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), x ∈ φ.target ∧ φ.symm x ∈ N := fun x hx =>
    hball (hI ▸ hx)
  have hcont : ∀ F : M → ℝ, (∀ w ∈ N, ContinuousAt F w) →
      ContinuousOn (F ∘ φ.symm) (Ioo (x₀ - r) (x₀ + r)) := fun F hF x hx =>
    ((hF _ (hmem x hx).2).comp (φ.continuousAt_symm (hmem x hx).1)).continuousWithinAt
  have hinj : ∀ F : M → ℝ, InjOn F N → InjOn (F ∘ φ.symm) (Ioo (x₀ - r) (x₀ + r)) :=
    fun F hF x hx y hy e => by
      have := hF (hmem x hx).2 (hmem y hy).2 e
      rw [← φ.right_inv (hmem x hx).1, ← φ.right_inv (hmem y hy).1, this]
  have hx₁ : x₀ + r / 2 ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hx₀ : x₀ ∈ Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hne : φ.symm (x₀ + r / 2) ≠ u := fun h => by
    have := φ.right_inv (hmem _ hx₁).1
    rw [h] at this
    linarith
  have hpos := hs _ (hmem _ hx₁).2 hne
  have e₀ : ∀ F : M → ℝ, (F ∘ φ.symm) x₀ = F u := fun F => by simp [x₀, φ.left_inv hu]
  have key : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), ∀ y ∈ Ioo (x₀ - r) (x₀ + r),
      f (φ.symm x) < f (φ.symm y) ↔ g (φ.symm x) < g (φ.symm y) := by
    rcases (hcont f hf).strictMonoOn_of_injOn_Ioo hlt (hinj f hfi) with m | m <;>
      rcases (hcont g hg).strictMonoOn_of_injOn_Ioo hlt (hinj g hgi) with m' | m'
    · exact fun x hx y hy => (m.lt_iff_lt hx hy).trans (m'.lt_iff_lt hx hy).symm
    · have h1 := m hx₀ hx₁ (by linarith)
      have h2 := m' hx₀ hx₁ (by linarith)
      rw [e₀] at h1 h2
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
        (by simp only [Function.comp_apply] at h2; linarith)
        (by simp only [Function.comp_apply] at h1; linarith)))
    · have h1 := m hx₀ hx₁ (by linarith)
      have h2 := m' hx₀ hx₁ (by linarith)
      rw [e₀] at h1 h2
      exact absurd hpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos
        (by simp only [Function.comp_apply] at h2; linarith)
        (by simp only [Function.comp_apply] at h1; linarith)))
    · exact fun x hx y hy => (m.lt_iff_gt hx hy).trans (m'.lt_iff_gt hx hy).symm
  refine ⟨_, inter_mem (φ.open_source.mem_nhds hu)
    ((φ.continuousAt hu).eventually_mem (isOpen_Ioo.mem_nhds hx₀)), fun a ha b hb => ?_⟩
  simpa [φ.left_inv ha.1, φ.left_inv hb.1] using key _ ha.2 _ hb.2

/-- Values attained near a point of a curve by a function injective there. -/
theorem eventually_exists_eq {M : Type*} [TopologicalSpace M] (φ : OpenPartialHomeomorph M ℝ)
    {u : M} (hu : u ∈ φ.source) {f : M → ℝ} {N : Set M} (hN : N ∈ 𝓝 u)
    (hf : ∀ w ∈ N, ContinuousAt f w) (hfi : InjOn f N) :
    ∀ᶠ s in 𝓝 (f u), ∃ w ∈ N, f w = s := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hu))
    ((φ.continuousAt_symm (φ.map_source hu)).eventually_mem
      (show N ∈ 𝓝 (φ.symm (φ u)) from (φ.left_inv hu).symm ▸ hN)))
  set x₀ := φ u
  have hmem : ∀ x ∈ Ioo (x₀ - r) (x₀ + r), x ∈ φ.target ∧ φ.symm x ∈ N := fun x hx =>
    hball ((Real.ball_eq_Ioo x₀ r).symm ▸ hx)
  have hc : ContinuousOn (f ∘ φ.symm) (Ioo (x₀ - r) (x₀ + r)) := fun x hx =>
    ((hf _ (hmem x hx).2).comp (φ.continuousAt_symm (hmem x hx).1)).continuousWithinAt
  have hi : InjOn (f ∘ φ.symm) (Ioo (x₀ - r) (x₀ + r)) := fun x hx y hy e => by
    have := hfi (hmem x hx).2 (hmem y hy).2 e
    rw [← φ.right_inv (hmem x hx).1, ← φ.right_inv (hmem y hy).1, this]
  have hsub : Icc (x₀ - r / 2) (x₀ + r / 2) ⊆ Ioo (x₀ - r) (x₀ + r) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hle : x₀ - r / 2 ≤ x₀ + r / 2 := by linarith
  have hlo : x₀ - r / 2 ∈ Icc (x₀ - r / 2) (x₀ + r / 2) := left_mem_Icc.2 hle
  have hup : x₀ + r / 2 ∈ Icc (x₀ - r / 2) (x₀ + r / 2) := right_mem_Icc.2 hle
  have hmid : x₀ ∈ Icc (x₀ - r / 2) (x₀ + r / 2) := ⟨by linarith, by linarith⟩
  have e₀ : (f ∘ φ.symm) x₀ = f u := by simp [x₀, φ.left_inv hu]
  rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hi with m | m
  · have h1 := m (hsub hlo) (hsub hmid) (by linarith)
    have h2 := m (hsub hmid) (hsub hup) (by linarith)
    rw [e₀] at h1 h2
    filter_upwards [Icc_mem_nhds h1 h2] with s hs
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hle (hc.mono hsub) hs
    exact ⟨_, (hmem x (hsub hx)).2, he⟩
  · have h1 := m (hsub hlo) (hsub hmid) (by linarith)
    have h2 := m (hsub hmid) (hsub hup) (by linarith)
    rw [e₀] at h1 h2
    filter_upwards [Icc_mem_nhds h2 h1] with s hs
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hle (hc.mono hsub) hs
    exact ⟨_, (hmem x (hsub hx)).2, he⟩

/-- A positive derivative gives positive slopes along a function. -/
theorem eventually_slope_pos {M : Type*} [TopologicalSpace M] {u : M} {f g : M → ℝ} {G : ℝ → ℝ}
    {m : ℝ} (hG : HasDerivAt G m (f u)) (hm : 0 < m) (hf : ContinuousAt f u)
    (he : ∀ᶠ w in 𝓝 u, g w = G (f w)) (hinj : ∀ᶠ w in 𝓝 u, f w = f u → w = u) :
    ∀ᶠ w in 𝓝 u, w ≠ u → 0 < (g w - g u) * (f w - f u) := by
  have h1 : ∀ᶠ s in 𝓝 (f u), s ≠ f u → 0 < slope G (f u) s :=
    eventually_nhdsWithin_iff.1
      ((hasDerivAt_iff_tendsto_slope.1 hG).eventually (eventually_gt_nhds hm))
  filter_upwards [hf.eventually h1, he, hinj] with w hw hgw hwi hne
  have hne' : f w ≠ f u := fun h => hne (hwi h)
  have := hw hne'
  rw [slope_def_field] at this
  rw [hgw, he.self_of_nhds]
  have h2 : 0 < (f w - f u) * (f w - f u) := mul_self_pos.2 (sub_ne_zero.2 hne')
  calc 0 < (G (f w) - G (f u)) / (f w - f u) * ((f w - f u) * (f w - f u)) := mul_pos this h2
    _ = (G (f w) - G (f u)) * (f w - f u) := by field_simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {x y z v : SymmetricProductSpace S d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o : RectangleSignFunction S d}
  {h h' : ℝ} {hh : 1 / 5 ≤ h} {hh' : 1 / 5 ≤ h'}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {δ δ' : ℝ}
  {ξ : RectangleW d hh} {ξ' : RectangleW d hh'} {u : M} {α α' : ℝ}

/-- The sign of one equation from that of another and its value on the tangent. -/
theorem IsRectangleOrientation.sign_eq_mul (ho : IsRectangleOrientation a b c e J M o)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {g g' : RectangleW d hh →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ))
    (hf' : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α' g')
      (sliceLinearization J hh Φ δ ξ))
    {t : ℝ} {η : RectangleW d hh} (hk : heightLinearization J hh Φ δ ξ (t, η) = 0)
    (h1 : α * t + g η = 1) :
    α' * t + g' η ≠ 0 ∧
    o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α' g') =
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α g) *
        (SignType.sign (α' * t + g' η) : ℤ) := by
  have hne : α' * t + g' η ≠ 0 := fun h0 => by
    have e := ((isFraming_coordinateBorder_iff _).1 hf').1 (a₁ := (t, η)) (a₂ := 0)
      (by simp [hk, h0])
    rw [Prod.mk_eq_zero] at e
    rw [e.1, e.2, map_zero, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  refine ⟨hne, (ho.mul_relSign u.1 u.2 h hh Φ Ψ δ ξ _ _ hr hf hf').trans (congrArg _ ?_)⟩
  refine (relSign_coordinateBorder (heightLinearization J hh Φ δ ξ) hf hf' hk hne).trans ?_
  rw [h1, mul_one]
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [sign_neg hn, sign_neg (inv_lt_zero.2 hn)]
  · rw [sign_pos hp, sign_pos (inv_pos.2 hp)]

/-- The opposite equation frames as well. -/
theorem isFraming_coordinateBorder_neg {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : ℝ × W →L[ℝ] E} {g : W →L[ℝ] ℝ}
    (hf : (coordinateBorder D α g).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W)) :
    (coordinateBorder D (-α) (-g)).IsFraming (D.comp (ContinuousLinearMap.inr ℝ ℝ W))
      ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) := by
  refine (isFraming_coordinateBorder_iff D).2 ?_
  convert Function.Bijective.comp (g := fun w : E × ℝ => (w.1, -w.2))
    ((Equiv.refl _).prodCongr (Equiv.neg ℝ)).bijective ((isFraming_coordinateBorder_iff D).1 hf)
    using 1
  funext z
  simp [add_comm]

/-- **The opposite equation has the opposite sign.** -/
theorem IsRectangleOrientation.sign_neg (ho : IsRectangleOrientation a b c e J M o)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {g : RectangleW d hh →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α g)
      (sliceLinearization J hh Φ δ ξ)) :
    o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) (-α) (-g)) =
      -o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α g) := by
  obtain ⟨⟨t, η⟩, hk, h1⟩ := exists_kernel_of_isFraming _ hf
  have hv : -α * t + (-g) η = -1 := by simp only [neg_apply]; linarith [h1]
  rw [(ho.sign_eq_mul hr hf (isFraming_coordinateBorder_neg hf) hk h1).2, hv, _root_.sign_neg (by norm_num)]
  simp

variable [CompactSpace S]

/-- **Two coordinates in one chart family** with equations of one sign give one order. -/
theorem IsRectangleSpace.order_iff_same_reading (hS : IsRectangleSpace a b c e J x y z v M)
    (ho : IsRectangleOrientation a b c e J M o) (φ : OpenPartialHomeomorph M ℝ)
    (hu : u ∈ φ.source) (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ rectangleStrip h) (hp₁ : p₁ ∈ rectangleStrip h) {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ))
    (hf' : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α'
      (ℓ'.comp (rectangleEval hh p₁))) (sliceLinearization J hh Φ δ ξ))
    (hsign : o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α'
        (ℓ'.comp (rectangleEval hh p₁))) =
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
        (ℓ.comp (rectangleEval hh p₀)))) :
    ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
      rectangleCoordinate h Ψ α p₀ ℓ a.1 < rectangleCoordinate h Ψ α p₀ ℓ b.1 ↔
        rectangleCoordinate h Ψ α' p₁ ℓ' a.1 < rectangleCoordinate h Ψ α' p₁ ℓ' b.1 := by
  obtain ⟨γ, t, η, hγ, -, -, hk, h1, hread⟩ := hS.exists_inverse hr hp₀ hf
  obtain ⟨hne, hs⟩ := ho.sign_eq_mul hr hf hf' hk
    (show α * t + (ℓ.comp (rectangleEval hh p₀)) η = 1 by simpa using h1)
  set m := α' * t + (ℓ'.comp (rectangleEval hh p₁)) η
  have hm : 0 < m := by
    refine (lt_or_gt_of_ne hne).resolve_left fun hn => ?_
    rw [hsign, sign_neg hn] at hs
    rcases ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr hf with e | e <;> simp [e] at hs
  set q : ℝ × RectangleW d hh →L[ℝ] ℝ := α' • ContinuousLinearMap.fst ℝ ℝ (RectangleW d hh) +
    (ℓ'.comp (rectangleEval hh p₁)).comp (ContinuousLinearMap.snd ℝ ℝ (RectangleW d hh))
  have hG : HasDerivAt (fun s => α' * h + q (γ s)) m
      (rectangleCoordinate h Ψ α p₀ ℓ u.1) := by
    have h2 := (q.hasFDerivAt.comp_hasDerivAt _ hγ.hasDerivAt).const_add (α' * h)
    simpa [q, m, Function.comp_def] using h2
  obtain ⟨N₀, hN₀, hi₀⟩ := hS.exists_nhds_injOn hr hp₀ hf
  obtain ⟨N₁, hN₁, hi₁⟩ := hS.exists_nhds_injOn hr hp₁ hf'
  have hsl := eventually_slope_pos (f := fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1)
    (g := fun w : M => rectangleCoordinate h Ψ α' p₁ ℓ' w.1) hG hm
    (IsRectangleSpace.continuousAt_coordinate hr α hp₀ ℓ)
    (by
      filter_upwards [hread univ univ_mem] with w hw
      rw [hw.2.coordinate_eq α' hp₁ ℓ']
      simp [q]
      ring)
    (by filter_upwards [hN₀] with w hw using fun he => hi₀ hw (mem_of_mem_nhds hN₀) he)
  refine exists_nhds_order_iff φ hu (inter_mem (inter_mem hN₀ hN₁)
      (inter_mem hsl (hread univ univ_mem)))
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.2.2.2 α hp₀ ℓ)
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.2.2.2 α' hp₁ ℓ')
    (hi₀.mono fun w hw => hw.1.1) (hi₁.mono fun w hw => hw.1.2) fun w hw => hw.2.1

/-- **Two coordinates at interior points of two chart families** with equations of one sign give
one order. -/
theorem IsRectangleSpace.order_iff_of_interior (hS : IsRectangleSpace a b c e J x y z v M)
    (ho : IsRectangleOrientation a b c e J M o) (φ : OpenPartialHomeomorph M ℝ)
    (hu : u ∈ φ.source) (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ δ ξ)
    (hr' : IsRectangleReading a b c e J u.1 hh' Φ' Ψ' δ' ξ') {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ interior strip) (hp₁ : p₁ ∈ interior strip) {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hf : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ δ ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ δ ξ))
    (hf' : IsRectangleFraming (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α'
      (ℓ'.comp (rectangleEval hh' p₁))) (sliceLinearization J hh' Φ' δ' ξ'))
    (hsign : o h' hh' Φ' δ' ξ' (coordinateBorder (heightLinearization J hh' Φ' δ' ξ') α'
        (ℓ'.comp (rectangleEval hh' p₁))) =
      o h hh Φ δ ξ (coordinateBorder (heightLinearization J hh Φ δ ξ) α
        (ℓ.comp (rectangleEval hh p₀)))) :
    ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
      rectangleCoordinate h Ψ α p₀ ℓ a.1 < rectangleCoordinate h Ψ α p₀ ℓ b.1 ↔
        rectangleCoordinate h' Ψ' α' p₁ ℓ' a.1 < rectangleCoordinate h' Ψ' α' p₁ ℓ' b.1 := by
  have hi : ∀ {k : ℝ} {p : ℝ × ℝ}, p ∈ interior strip → p ∈ rectangleStrip k := fun {k p} hp =>
    openStrip_subset_rectangleStrip k (Punctured.interior_strip_eq_openStrip ▸ hp)
  obtain ⟨γ, t, η, hγ, -, hγ₀, -, h1, hread⟩ := hS.exists_inverse hr (hi hp₀) hf
  obtain ⟨γ', t', η', hγ', -, hγ₀', -, h1', hread'⟩ := hS.exists_inverse hr' (hi hp₁) hf'
  set f := fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1
  set g := fun w : M => rectangleCoordinate h' Ψ' α' p₁ ℓ' w.1
  obtain ⟨G, m, hG, hGeq⟩ :=
    exists_hasDerivAt_coordinate hr hr' hγ.hasDerivAt hγ₀ α' hp₁ ℓ'
  obtain ⟨G', m', hG', hGeq'⟩ :=
    exists_hasDerivAt_coordinate hr' hr hγ'.hasDerivAt hγ₀' α hp₀ ℓ
  obtain ⟨N₀, hN₀, hi₀⟩ := hS.exists_nhds_injOn hr (hi hp₀) hf
  obtain ⟨N₁, hN₁, hi₁⟩ := hS.exists_nhds_injOn hr' (hi hp₁) hf'
  have hfc : ContinuousAt f u := IsRectangleSpace.continuousAt_coordinate hr α (hi hp₀) ℓ
  have hgc : ContinuousAt g u := IsRectangleSpace.continuousAt_coordinate hr' α' (hi hp₁) ℓ'
  have hall : ∀ᶠ w in 𝓝 u, ((w ∈ N₀ ∧ w ∈ N₁) ∧
      (IsRectangleReading a b c e J w.1 hh Φ Ψ (γ (f w)).1 (γ (f w)).2 ∧
        IsRectangleReading a b c e J w.1 hh' Φ' Ψ' (γ' (g w)).1 (γ' (g w)).2)) ∧
      g w = G (f w) ∧ f w = G' (g w) := by
    filter_upwards [hN₀, hN₁, hread univ univ_mem, hread' univ univ_mem,
      hfc.eventually hGeq, hgc.eventually hGeq'] with w a₀ a₁ a₂ a₃ a₄ a₅
    exact ⟨⟨⟨a₀, a₁⟩, a₂.2, a₃.2⟩, a₄ w a₂.2, a₅ w a₃.2⟩
  have hval := eventually_exists_eq φ hu hall
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.1.2.1 α (hi hp₀) ℓ)
    (hi₀.mono fun w hw => hw.1.1.1)
  have hGu : G (f u) = g u := hall.self_of_nhds.2.1.symm
  have hmm : m' * m = 1 := by
    have h2 : HasDerivAt (fun s => G' (G s)) (m' * m) (f u) :=
      (hG'.congr_of_eventuallyEq .rfl).comp_of_eq (f u) hG hGu.symm
    have h3 : (fun s => G' (G s)) =ᶠ[𝓝 (f u)] fun s => s := by
      filter_upwards [hval] with s ⟨w, hw, hws⟩
      rw [← hws, ← hw.2.1, ← hw.2.2]
    exact ((hasDerivAt_id (f u)).congr_of_eventuallyEq h3).unique h2 |>.symm
  have hmne : m ≠ 0 := fun h0 => by simp [h0] at hmm
  -- the two curves of readings
  have hsh : Tendsto (fun σ => f u + σ) (𝓝 0) (𝓝 (f u)) := by
    simpa using (continuous_const_add (f u)).tendsto (0 : ℝ)
  have hγ₁ : HasDerivAt (fun σ => γ (f u + σ)) (t, η) 0 := by
    have := hγ.hasDerivAt
    exact HasDerivAt.comp_const_add (f u) 0 (by simpa using this)
  have hγ₂ : HasDerivAt (fun σ => γ' (G (f u + σ))) (m • (t', η')) 0 := by
    have h2 : HasDerivAt (fun s => γ' (G s)) (m • (t', η')) (f u) :=
      hγ'.hasDerivAt.scomp_of_eq (f u) hG hGu.symm
    exact HasDerivAt.comp_const_add (f u) 0 (by simpa using h2)
  have hcurves : ∀ᶠ σ in 𝓝 (0 : ℝ), ∃ w ∈ M,
      IsRectangleReading a b c e J w hh Φ Ψ (γ (f u + σ)).1 (γ (f u + σ)).2 ∧
        IsRectangleReading a b c e J w hh' Φ' Ψ' (γ' (G (f u + σ))).1 (γ' (G (f u + σ))).2 := by
    filter_upwards [hsh.eventually hval] with σ ⟨w, hw, hws⟩
    rw [← hws, ← hw.2.1]
    exact ⟨w.1, w.2, hw.1.2.1, hw.1.2.2⟩
  have ht : t = m * t' := by
    have e1 : HasDerivAt (fun σ => h + (γ (f u + σ)).1) t 0 := hγ₁.fst.const_add h
    have e2 : HasDerivAt (fun σ => h' + (γ' (G (f u + σ))).1) (m * t') 0 :=
      hγ₂.fst.const_add h'
    refine (e1.congr_of_eventuallyEq ?_).unique e2
    filter_upwards [hcurves] with σ hσ
    obtain ⟨w, -, ⟨_, _, _, _, _, _, _, _, -, -, ha, -⟩,
      ⟨_, _, _, _, _, _, _, _, -, -, hb, -⟩⟩ := hσ
    exact hb.symm.trans ha
  have hγ₂' : HasDerivAt (fun σ => γ' (G (f u + σ))) (t, m • η') 0 := by
    simpa [Prod.smul_mk, ← ht] using hγ₂
  have hb₁ : (fun σ => γ (f u + σ)) 0 = (δ, ξ) := by simpa using hγ₀
  have hb₂ : (fun σ => γ' (G (f u + σ))) 0 = (δ', ξ') := by simp [hGu]; exact hγ₀'
  have hm : 0 < m := by
    refine (lt_or_gt_of_ne hmne).resolve_left fun hn => ?_
    have e := ho.tangent_eq u.1 u.2 h h' hh hh' Φ Φ' Ψ Ψ' δ δ' ξ ξ' _ _ t η (m • η') α (-α')
      (ℓ.comp (rectangleEval hh p₀)) (-(ℓ'.comp (rectangleEval hh' p₁))) hr hr' hb₁ hb₂ hγ₁
      hγ₂' hcurves hf (isFraming_coordinateBorder_neg hf') (by simp [h1])
      (by
        simp only [neg_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
          rectangleEval_apply, ht]
        nlinarith [h1'])
    rw [ho.sign_neg hr' hf', hsign] at e
    rcases ho.eq_one_or u.1 u.2 h hh Φ Ψ δ ξ _ hr hf with e' | e' <;> simp [e'] at e
  have hsl := eventually_slope_pos (g := g) hG hm hfc (hall.mono fun w hw => hw.2.1)
    (hall.mono fun w hw he => hi₀ hw.1.1.1 (mem_of_mem_nhds hN₀) he)
  exact exists_nhds_order_iff φ hu (inter_mem hall hsl)
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.1.1.2.1 α (hi hp₀) ℓ)
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.1.1.2.2 α' (hi hp₁) ℓ')
    (hi₀.mono fun w hw => hw.1.1.1.1) (hi₁.mono fun w hw => hw.1.1.1.2) fun w hw => hw.2

end FloerTheory.RectangleSigns

end
