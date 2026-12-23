/-
The orders of two coordinates under a correspondence of two spaces of rectangles.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Positive
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence

/-!
# The order under a correspondence

Let a map of a space of rectangles to another change the heights by a function with derivative
`κ`, and at a rectangle let the derivatives in the height and the section correspond with that
factor.  If the orientations differ by `σ` on the borders carried along, coordinates of sign one on
the two sides run together up to the sign `σ` times that of `κ`.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleSpace.exists_nhds_order_of_correspondence`: **the order**.
-/

open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {a b c e a' b' c' e' : Fin d → Circle → S} {J J' : RectangleFields S d}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {o o' : RectangleSignFunction S d} {h h' : ℝ} {hh : 1 / 5 ≤ h} {hh' : 1 / 5 ≤ h'}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {ξ : RectangleW d hh} {ξ' : RectangleW d hh'}

/-- The tangents of two corresponding curves correspond: the coordinate changes along them with
the rate of the image of the tangent. -/
theorem tangent_rate_eq {W' E' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {D' : ℝ × W' →L[ℝ] E'} {g' : W' →L[ℝ] ℝ}
    {α' : ℝ} (hb : Function.Injective fun z : ℝ × W' => (D' z, α' * z.1 + g' z.2))
    {κ t t' m : ℝ} {η' w : W'} (hz' : D' (t', η') = 0) (h1 : α' * t' + g' η' = 1)
    (hz : D' (κ * t, w) = 0) (ht : m * t' = κ * t)
    (hzero : κ * t = 0 → m = g' w) : α' * (κ * t) + g' w = m := by
  set m₁ := α' * (κ * t) + g' w
  have e : (κ * t, w) = m₁ • (t', η') := hb (Prod.ext (by simp [hz, map_smul, hz', -Prod.smul_mk])
    (by simp [m₁]; linear_combination (-(α' * (κ * t) + g' w)) * h1))
  by_cases h0 : κ * t = 0
  · rw [hzero h0]
    simp [m₁, h0]
  · have e₁ : κ * t = m₁ * t' := congrArg Prod.fst e
    have ht' : t' ≠ 0 := fun hh => h0 (by rw [e₁, hh, mul_zero])
    exact mul_right_cancel₀ ht' (e₁.symm.trans ht.symm)

/-- A coordinate that changes along another with a rate `m` runs with it up to the sign of the
rate. -/
theorem exists_nhds_order_of_rate {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    (χ : OpenPartialHomeomorph M ℝ) {u : M} (hu : u ∈ χ.source) {f : M → M'}
    (hfi : Function.Injective f) {σ : ℤ} {κ m : ℝ}
    (hκ : κ ≠ 0) (hm : m ≠ 0) (key : (SignType.sign (κ * m) : ℤ) = σ) {F : M → ℝ} {g : M' → ℝ}
    {G : ℝ → ℝ} (hG : HasDerivAt G m (F u)) {N₀ : Set M} {N₁ : Set M'} (hi₀ : InjOn F N₀)
    (hi₁ : InjOn g N₁) (hN₀ : N₀ ∈ 𝓝 u)
    (hall : ∀ᶠ w in 𝓝 u, (w ∈ N₀ ∧ f w ∈ N₁) ∧ ContinuousAt F w ∧ ContinuousAt (g ∘ f) w ∧
      g (f w) = G (F w)) :
    ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V, g (f a) < g (f b) ↔
      ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * F a <
        ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * F b := by
  set ε : ℝ := ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) with hε
  have hcase : (ε = 1 ∧ 0 < m) ∨ (ε = -1 ∧ m < 0) := by
    rcases lt_or_gt_of_ne hκ with hk0 | hk0 <;> rcases lt_or_gt_of_ne hm with hm0 | hm0 <;>
      [rw [sign_pos (mul_pos_of_neg_of_neg hk0 hm0)] at key;
       rw [sign_neg (mul_neg_of_neg_of_pos hk0 hm0)] at key;
       rw [sign_neg (mul_neg_of_pos_of_neg hk0 hm0)] at key;
       rw [sign_pos (mul_pos hk0 hm0)] at key] <;>
      simp [hε, ← key, sign_neg, sign_pos, hk0, hm0]
  have hεm : 0 < ε * m := by rcases hcase with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] <;> linarith
  have hεne : ε ≠ 0 := by rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  have hu' := hall.self_of_nhds
  have hsl := eventually_slope_pos (f := F) (g := fun w => ε * g (f w)) (hG.const_mul ε) hεm
    hu'.2.1 (hall.mono fun w hw => congrArg (ε * ·) hw.2.2.2)
    (by filter_upwards [hN₀] with w hw using fun he => hi₀ hw (mem_of_mem_nhds hN₀) he)
  obtain ⟨V, hV, hord⟩ := exists_nhds_order_iff χ hu (f := F) (g := fun w => ε * g (f w))
    (inter_mem hall hsl) (fun w hw => hw.1.2.1) (fun w hw => hw.1.2.2.1.const_mul ε)
    (hi₀.mono fun w hw => hw.1.1.1)
    (fun w hw w' hw' he => hfi (hi₁ hw.1.1.2 hw'.1.1.2 (mul_left_cancel₀ hεne he)))
    fun w hw => hw.2
  refine ⟨V, hV, fun a ha b hb => ?_⟩
  rcases hcase with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hord ⊢
  · simpa using (hord a ha b hb).symm
  · simpa using (hord b hb a ha).symm

/-- **The order under a correspondence.** -/
theorem IsRectangleSpace.exists_nhds_order_of_correspondence
    (hS : IsRectangleSpace a b c e J x y z v M)
    (hS' : IsRectangleSpace a' b' c' e' J' x' y' z' v' M')
    (ho' : IsRectangleOrientation a' b' c' e' J' M' o')
    (f : M → M') (hf : Continuous f) (hfi : Function.Injective f) {φ : ℝ → ℝ} {κ : ℝ}
    (hκ : κ ≠ 0) (hφ : HasDerivAt φ κ h) (hheight : ∀ w : M, (f w).1.1 = φ w.1.1)
    (χ : OpenPartialHomeomorph M ℝ) {u : M} (hu : u ∈ χ.source)
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading a' b' c' e' J' (f u).1 hh' Φ' Ψ' 0 ξ')
    (P : RectangleW d hh ≃L[ℝ] RectangleW d hh') (Q : RectangleE d h ≃L[ℝ] RectangleE d h')
    {Δ : RectangleW d hh'}
    (hcor : ∀ t η, Q (heightLinearization J hh Φ 0 ξ (t, η)) =
      heightLinearization J' hh' Φ' 0 ξ' (κ * t, P η + t • Δ))
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hturn : ∀ g : RectangleBorder d hh,
      IsRectangleFraming g (sliceLinearization J hh Φ 0 ξ) →
      o' h' hh' Φ' 0 ξ' ((operatorEquiv P Q).push g) = σ * o h hh Φ 0 ξ g)
    {α α' : ℝ} {p₀ p₁ : ℝ × ℝ} (hp₀ : p₀ ∈ rectangleStrip h) (hp₁ : p₁ ∈ rectangleStrip h')
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hcoord : ∀ (γ : ℝ → ℝ × RectangleW d hh) (t : ℝ) (η : RectangleW d hh) (s₀ : ℝ),
      HasDerivAt γ (t, η) s₀ → γ s₀ = (0, ξ) →
      ∃ (G : ℝ → ℝ) (m : ℝ), HasDerivAt G m s₀ ∧
        (∀ᶠ s in 𝓝 s₀, ∀ w : M, IsRectangleReading a b c e J w.1 hh Φ Ψ (γ s).1 (γ s).2 →
          rectangleCoordinate h' Ψ' α' p₁ ℓ' (f w).1 = G s) ∧
        (t = 0 → m = ℓ' (Punctured.rep (P η) p₁)))
    (hfr : IsRectangleFraming (coordinateBorder (heightLinearization J hh Φ 0 ξ) α
      (ℓ.comp (rectangleEval hh p₀))) (sliceLinearization J hh Φ 0 ξ))
    (hfr' : IsRectangleFraming (coordinateBorder (heightLinearization J' hh' Φ' 0 ξ') α'
      (ℓ'.comp (rectangleEval hh' p₁))) (sliceLinearization J' hh' Φ' 0 ξ'))
    (hs : o h hh Φ 0 ξ (coordinateBorder (heightLinearization J hh Φ 0 ξ) α
      (ℓ.comp (rectangleEval hh p₀))) = 1)
    (hs' : o' h' hh' Φ' 0 ξ' (coordinateBorder (heightLinearization J' hh' Φ' 0 ξ') α'
      (ℓ'.comp (rectangleEval hh' p₁))) = 1) :
    ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
      rectangleCoordinate h' Ψ' α' p₁ ℓ' (f a).1 < rectangleCoordinate h' Ψ' α' p₁ ℓ' (f b).1 ↔
        ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * rectangleCoordinate h Ψ α p₀ ℓ a.1 <
          ((σ * (SignType.sign κ : ℤ) : ℤ) : ℝ) * rectangleCoordinate h Ψ α p₀ ℓ b.1 := by
  obtain ⟨γ, t, η, hγ, -, hγ₀, hk, h1, hread⟩ := hS.exists_inverse hr hp₀ hfr
  obtain ⟨γ', t', η', hγ', -, hγ₀', hk', h1', hread'⟩ := hS'.exists_inverse hr' hp₁ hfr'
  set F := fun w : M => rectangleCoordinate h Ψ α p₀ ℓ w.1
  set g := fun w : M => rectangleCoordinate h' Ψ' α' p₁ ℓ' (f w).1
  obtain ⟨G, m, hG, hGeq, hG0⟩ := hcoord γ t η (F u) hγ.hasDerivAt hγ₀
  obtain ⟨N₀, hN₀, hi₀⟩ := hS.exists_nhds_injOn hr hp₀ hfr
  obtain ⟨N₁, hN₁, hi₁⟩ := hS'.exists_nhds_injOn hr' hp₁ hfr'
  have hFc : ContinuousAt F u := IsRectangleSpace.continuousAt_coordinate hr α hp₀ ℓ
  have hall : ∀ᶠ w in 𝓝 u, ((w ∈ N₀ ∧ f w ∈ N₁) ∧
      (IsRectangleReading a b c e J w.1 hh Φ Ψ (γ (F w)).1 (γ (F w)).2 ∧
        IsRectangleReading a' b' c' e' J' (f w).1 hh' Φ' Ψ' (γ' (g w)).1 (γ' (g w)).2)) ∧
      g w = G (F w) := by
    filter_upwards [hN₀, hf.continuousAt.eventually_mem hN₁, hread univ univ_mem,
      hf.continuousAt.eventually (hread' univ univ_mem), hFc.eventually hGeq]
      with w a₀ a₁ a₂ a₃ a₄
    exact ⟨⟨⟨a₀, a₁⟩, a₂.2, a₃.2⟩, a₄ w a₂.2⟩
  have hval := eventually_exists_eq χ hu hall
    (fun w hw => IsRectangleSpace.continuousAt_coordinate hw.1.2.1 α hp₀ ℓ)
    (hi₀.mono fun w hw => hw.1.1.1)
  have hGu : G (F u) = g u := hall.self_of_nhds.2.symm
  have ht : m * t' = κ * t := by
    have e₁ : HasDerivAt (fun s => φ (h + (γ s).1)) (κ * t) (F u) :=
      hφ.comp_of_eq (F u) (hγ.hasDerivAt.fst.const_add h) (by simp [F, hγ₀])
    have e₂ : HasDerivAt (fun s => h' + (γ' (G s)).1) (m * t') (F u) := by
      have h2 : HasDerivAt (fun s => (γ' (G s)).1) (m * t') (F u) := by
        rw [mul_comm]
        have h3 : HasDerivAt (fun s => (γ' s).1) t' (g u) := hγ'.hasDerivAt.fst
        exact h3.comp_of_eq (F u) hG hGu.symm
      exact h2.const_add h'
    refine e₂.unique (e₁.congr_of_eventuallyEq ?_)
    filter_upwards [hval] with s ⟨w, hw, hws⟩
    rw [← hws, ← hw.2]
    obtain ⟨⟨_, _, _, _, _, _, _, _, -, -, e₁, -⟩, ⟨_, _, _, _, _, _, _, _, -, -, e₂, -⟩⟩ := hw.1.2
    rw [← e₁, ← hheight, e₂]
  have hz : heightLinearization J' hh' Φ' 0 ξ' (κ * t, P η + t • Δ) = 0 := by
    rw [← hcor, hk, map_zero]
  have hm₁ : α' * (κ * t) + (ℓ'.comp (rectangleEval hh' p₁)) (P η + t • Δ) = m := by
    refine tangent_rate_eq ((isFraming_coordinateBorder_iff _).1 hfr').1 hk' h1' hz ht fun h0 => ?_
    obtain rfl : t = 0 := (mul_eq_zero.1 h0).resolve_left hκ
    simpa using hG0 rfl
  have hne : α * t + (ℓ.comp (rectangleEval hh p₀)) η ≠ 0 := by
    simp only [ContinuousLinearMap.comp_apply, rectangleEval_apply]
    rw [h1]
    exact one_ne_zero
  have key := sign_coordinateBorder_of_correspondence (s := o' h' hh' Φ' 0 ξ') (s' := o h hh Φ 0 ξ)
    hcor (fun b₁ b₂ hb₁ hb₂ => ho'.mul_relSign (f u).1 (f u).2 h' hh' Φ' Ψ' 0 ξ' b₁ b₂ hr' hb₁ hb₂)
    hturn hκ hfr' hfr hk hne
  rw [hs', hs, mul_one, one_mul, hm₁] at key
  simp only [ContinuousLinearMap.comp_apply, rectangleEval_apply, h1, mul_one] at key
  have hmne : m ≠ 0 := fun h0 => by rcases hσ with rfl | rfl <;> simp [h0] at key
  exact exists_nhds_order_of_rate χ hu hfi hκ hmne key hG hi₀ hi₁ hN₀
    (hall.mono fun w hw => ⟨hw.1.1, IsRectangleSpace.continuousAt_coordinate hw.1.2.1 α hp₀ ℓ,
      (IsRectangleSpace.continuousAt_coordinate hw.1.2.2 α' hp₁ ℓ').comp hf.continuousAt, hw.2⟩)

end FloerTheory.RectangleSigns

end
