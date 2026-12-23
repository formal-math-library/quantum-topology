/-
The map to the circle and its field next to a side are exchanged for others.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.Proofs.Change
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.HalfAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.LocalFields

/-!
# Exchange at a side

A map `E` that turns outside a side turns along a field that crosses the edge with the sign `-Im E`.
Next to the side and on it the map and the field can be exchanged for any others that cross the edge
with the same sign, where the new map is given by a small multiple of the tangent of half its angle.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_field`
* `FurtherProofs.PropertyP.TurnsOutside.exists_halfAngle`
* `FurtherProofs.PropertyP.TurnsOutside.exists_exchange`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {X : N → EuclideanSpace ℝ (Fin 3)} {h w : N → ℝ} {E : N → ℂ} {x : N}

/-- The rate at which a map given by the tangent of half its angle turns. -/
theorem turnRate_ofHalfAngle (hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) w x) :
    turnRate X (fun y => ofHalfAngle (w y)) x = 2 * rateAlong X w x / (1 + w x ^ 2) := by
  have h0 : (1 + w x ^ 2) ≠ 0 := by positivity
  have hp : HasDerivAt (fun p : ℝ => 1 + p ^ 2) (2 * w x) (w x) := by
    simpa using ((hasDerivAt_id' (w x)).pow 2).const_add 1
  have h1 : HasDerivAt (fun p : ℝ => (p ^ 2 - 1) / (1 + p ^ 2))
      ((2 * w x * (1 + w x ^ 2) - (w x ^ 2 - 1) * (2 * w x)) / (1 + w x ^ 2) ^ 2) (w x) := by
    have h2 : HasDerivAt (fun p : ℝ => p ^ 2 - 1) (2 * w x) (w x) := by
      simpa using ((hasDerivAt_id' (w x)).pow 2).sub_const 1
    exact h2.div hp h0
  have h2 : HasDerivAt (fun p : ℝ => -(2 * p) / (1 + p ^ 2))
      ((-2 * (1 + w x ^ 2) - -(2 * w x) * (2 * w x)) / (1 + w x ^ 2) ^ 2) (w x) := by
    have h3 : HasDerivAt (fun p : ℝ => -(2 * p)) (-2) (w x) := by
      simpa using ((hasDerivAt_id' (w x)).const_mul 2).fun_neg
    exact h3.div hp h0
  show (w x ^ 2 - 1) / (1 + w x ^ 2) * rateAlong X (fun y => -(2 * w y) / (1 + w y ^ 2)) x -
    -(2 * w x) / (1 + w x ^ 2) * rateAlong X (fun y => (w y ^ 2 - 1) / (1 + w y ^ 2)) x = _
  rw [rateAlong_real_comp X (f := fun p : ℝ => -(2 * p) / (1 + p ^ 2)) h2.differentiableAt hw,
    rateAlong_real_comp X (f := fun p : ℝ => (p ^ 2 - 1) / (1 + p ^ 2)) h1.differentiableAt hw,
    h1.deriv, h2.deriv]
  field_simp
  ring

/-- Maps equal near a point turn alike there. -/
theorem turnRate_congr {E' : N → ℂ} (he : E =ᶠ[𝓝 x] E') : turnRate X E x = turnRate X E' x := by
  have h1 : ∀ {u v : N → ℝ}, u =ᶠ[𝓝 x] v → rateAlong X u x = rateAlong X v x := fun h => by
    rw [rateAlong, h.mfderiv_eq]
    rfl
  rw [turnRate, turnRate, h1 (u := fun y => (E y).im) (v := fun y => (E' y).im)
    (he.fun_comp Complex.im), h1 (u := fun y => (E y).re) (v := fun y => (E' y).re)
    (he.fun_comp Complex.re), he.self_of_nhds]

/-- The rate of the tangent of half the angle. -/
theorem rateAlong_halfAngle (hE : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ E x)
    (hn : ∀ᶠ y in 𝓝 x, ‖E y‖ = 1) (h1 : E x ≠ 1) :
    rateAlong X (fun y => halfAngle (E y)) x = turnRate X E x / (1 - (E x).re) := by
  have h2 := re_lt_one hn.self_of_nhds h1
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => halfAngle (E y)) x :=
    ((contDiffAt_halfAngle h2.ne).contMDiffAt.comp x hE).mdifferentiableAt (by simp)
  have he : E =ᶠ[𝓝 x] fun y => ofHalfAngle (halfAngle (E y)) := by
    filter_upwards [hn, hE.continuousAt.eventually_ne h1] with y hy hy1
    exact (ofHalfAngle_halfAngle hy hy1).symm
  have h3 : 1 + halfAngle (E x) ^ 2 = 2 / (1 - (E x).re) := by
    have h4 : (E x).re * (E x).re + (E x).im * (E x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn.self_of_nhds, one_pow]
    have h5 : 1 - (E x).re ≠ 0 := (sub_pos.2 h2).ne'
    rw [halfAngle]
    field_simp
    linear_combination h4
  rw [turnRate_congr he, turnRate_ofHalfAngle hd, h3]
  have h5 : 1 - (E x).re ≠ 0 := (sub_pos.2 h2).ne'
  field_simp

variable [IsManifold (𝓡 3) ∞ N]

variable [T2Space N] [CompactSpace N]

/-- A map that turns outside a side turns there along a field that crosses the edge with the
sign `-Im E`. -/
theorem TurnsOutside.exists_field (H : TurnsOutside h E) :
    ∃ V : N → EuclideanSpace ℝ (Fin 3), ∃ d > 0,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ y, (h y ≤ d → 0 < turnRate V E y) ∧ (|h y| ≤ d → rateAlong V h y = (E y).im) := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨V, d₁, hd₁, hV, hV1, hV2⟩ := exists_field_of_vectors hh
    (Complex.imCLM.contDiff.contMDiff.comp H.contMDiff) H.contMDiff
    (isClosed_le hh.continuous continuous_const : IsClosed {x | h x ≤ 0})
    H.isCompactSide.regular H.exists_turn
  obtain ⟨d₂, hd₂, h2⟩ := exists_subset_of_le hh.continuous
    (isOpen_lt continuous_const (continuous_turnRate H.contMDiff hV)) hV1
  exact ⟨V, min d₁ d₂, lt_min hd₁ hd₂, hV, fun y => ⟨fun h3 => h2 y (h3.trans (min_le_right _ _)),
    fun h3 => hV2 y (h3.trans (min_le_left _ _))⟩⟩

/-- Near the side the map is given by the tangent of half its angle, which extends to the manifold
with values less than one. -/
theorem TurnsOutside.exists_halfAngle (H : TurnsOutside h E) :
    ∃ u : N → ℝ, ∃ η > 0, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧ (∀ x, |u x| < 1) ∧
      ∀ x, -η ≤ h x → (E x).re < 0 ∧ u =ᶠ[𝓝 x] fun y => halfAngle (E y) := by
  have hh := H.isCompactSide.contMDiff
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).re :=
    Complex.reCLM.contDiff.contMDiff.comp H.contMDiff
  obtain ⟨η, hη, hre₀⟩ := exists_subset_of_le (f := fun x => -h x) hh.continuous.neg
    (isOpen_lt hre.continuous continuous_const : IsOpen {x | (E x).re < 0})
    fun x hx => H.re_neg x (neg_nonpos.1 hx)
  have hre₁ : ∀ x, -η ≤ h x → (E x).re < 0 := fun x hx => hre₀ x (neg_le.1 hx)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    (isClosed_le continuous_const hre.continuous : IsClosed {x | 0 ≤ (E x).re})
    (isClosed_le continuous_const hh.continuous : IsClosed {x | -η ≤ h x})
    (disjoint_left.2 fun x hx hx1 => (hre₁ x hx1).not_ge hx)
  refine ⟨fun x => χ x * halfAngle (E x), η, hη, fun x => ?_, fun x => ?_, fun x hx =>
    ⟨hre₁ x hx, ?_⟩⟩
  · by_cases hx : 0 ≤ (E x).re
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
      simp [hy]
    · exact (χ.contMDiff x).mul
        ((contDiffAt_halfAngle (by linarith)).contMDiffAt.comp x (H.contMDiff x))
  · by_cases hx : 0 ≤ (E x).re
    · simp [(eventually_nhdsSet_iff_forall.1 hχ0 x hx).self_of_nhds]
    · rw [abs_mul, abs_of_nonneg (hχ x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans_lt
        (abs_halfAngle_lt_one (H.norm_eq_one x) (not_le.1 hx))
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [hy]

/-- **Exchange at a side.**  Let `ψ` have the sign `-Im E` on the edge and increase there along a
field `V` that crosses the edge at the rate `-ψ`.  Then the map `E` is joined to the map that is
given by a small multiple of `ψ`, and the field along which it turns to `V`, so that the new map
turns along the new field outside the side.  The change takes place in a given neighbourhood of the
side, and `Im E` keeps its sign where `-ψ` has it. -/
theorem TurnsOutside.exists_exchange (H : TurnsOutside h E) {V : N → EuclideanSpace ℝ (Fin 3)}
    {ψ : N → ℝ} (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ)
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) N))
    (hVh : ∀ x, h x = 0 → rateAlong V h x = -ψ x) (hVψ : ∀ x, h x = 0 → 0 < rateAlong V ψ x)
    (hsψ : ∀ x, h x = 0 → ((E x).im < 0 ↔ 0 < ψ x) ∧ ((E x).im = 0 ↔ ψ x = 0))
    {O : Set N} (hO : O ∈ 𝓝ˢ {x | h x = 0}) :
    ∃ (E₁ : N → ℂ) (W : N → EuclideanSpace ℝ (Fin 3)) (κ η δ : ℝ), 0 < κ ∧ 0 < η ∧ 0 < δ ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E₁ ∧ (∀ x, ‖E₁ x‖ = 1) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ x, h x ≤ -η → E₁ x = E x) ∧ (∀ x, -η ≤ h x → h x ≤ 0 → x ∈ O) ∧
      (∀ x, -η ≤ h x → (E x).re < 0 ∧ (E₁ x).re < 0) ∧
      (∀ x, h x ≤ 0 → 0 < turnRate W E₁ x) ∧
      (∀ x, -δ ≤ h x → E₁ x = ofHalfAngle (κ * ψ x) ∧ W x = V x) ∧
      ∀ x, (∃ r > 0, ψ x = r * -(E x).im) → ∃ r > 0, (E₁ x).im = r * (E x).im := by
  have hh := H.isCompactSide.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    Complex.imCLM.contDiff.contMDiff.comp H.contMDiff
  obtain ⟨X, d, hd, hX, hXr⟩ := H.exists_field
  have h0d : ∀ {x}, h x = 0 → |h x| ≤ d := fun hx => by rw [hx, abs_zero]; exact hd.le
  have hne : ∀ {x}, (E x).re < 0 → E x ≠ 1 := fun hx h1 => by norm_num [h1] at hx
  -- the tangent of half the angle, cut off
  obtain ⟨u, η₀, hη₀, hu, hub, hu0⟩ := H.exists_halfAngle
  have hre₀' : ∀ x, -η₀ ≤ h x → (E x).re < 0 := fun x hx => (hu0 x hx).1
  have hu1 : ∀ x, -η₀ ≤ h x → u =ᶠ[𝓝 x] fun y => halfAngle (E y) := fun x hx => (hu0 x hx).2
  have h0η : ∀ {x}, h x = 0 → -η₀ ≤ h x := fun hx => by rw [hx]; linarith
  have HX : CrossesEdge X h fun x => -(E x).im :=
    ⟨⟨fun _ => 1, continuous_const, fun x hx => ⟨one_pos, by
      rw [(hXr x).2 (h0d hx), one_mul, neg_neg]⟩⟩, fun x hx hs => by
        have h1 := (hXr x).1 (hx.trans_le hd.le)
        have h2 : (E x).im = 0 := neg_eq_zero.1 hs
        rw [turnRate, h2, zero_mul, sub_zero] at h1
        rw [rateAlong_real_comp X (f := fun t : ℝ => -t) differentiable_neg.differentiableAt
          (him.mdifferentiableAt (by simp)), deriv_neg]
        have := hre₀' x (h0η hx)
        nlinarith⟩
  have hsψ' : ∀ x, h x = 0 → (0 < -(E x).im ↔ 0 < ψ x) ∧ (-(E x).im = 0 ↔ ψ x = 0) :=
    fun x hx => by
      rw [neg_pos, neg_eq_zero]
      exact hsψ x hx
  have HV₀ : CrossesEdge V h ψ := ⟨⟨fun _ => 1, continuous_const, fun x hx => ⟨one_pos, by
    rw [hVh x hx, one_mul]⟩⟩, fun x hx _ => hVψ x hx⟩
  have HV : CrossesEdge V h fun x => -(E x).im := HV₀.congr_sign H.isCompactSide
    (fun x hx => ⟨(hsψ' x hx).1.symm, (hsψ' x hx).2.symm⟩) hψ him.neg
    (fun x hx h0 => HV₀.surjective_mfderiv H.isCompactSide hψ hx h0 (hVψ x hx))
    (fun x hx h0 => HX.surjective_mfderiv H.isCompactSide him.neg hx h0 (HX.rate_sign x hx h0))
  -- the change
  obtain ⟨w, W, κ, η, hκ, hη, hw, hW, hmid, hout, ⟨δ, hδ, hin⟩, hwb, hsame⟩ :=
    HX.exists_change HV H.isCompactSide him.neg hu hψ hX hV
      (fun x hx => by
        rw [rateAlong, (hu1 x (h0η hx)).mfderiv_eq]
        change 0 < rateAlong X (fun y => halfAngle (E y)) x
        have h1 := hre₀' x (h0η hx)
        rw [rateAlong_halfAngle (H.contMDiff x) (Eventually.of_forall H.norm_eq_one) (hne h1)]
        exact div_pos ((hXr x).1 (hx.trans_le hd.le)) (by linarith))
      hVψ (fun x hx => by
        have h1 := hre₀' x (h0η hx)
        rw [show u x = -(E x).im / (1 - (E x).re) from (hu1 x (h0η hx)).self_of_nhds]
        have h2 : 0 < 1 - (E x).re := by linarith
        exact ⟨(div_pos_iff_of_pos_right h2).symm, by simp [h2.ne']⟩)
      hsψ' one_half_pos
      (inter_mem hO ((isOpen_lt continuous_const hh.continuous).mem_nhdsSet.2
        fun x hx => (by rw [show h x = 0 from hx]; linarith : -η₀ < h x)))
  -- the new map
  classical
  set E₁ : N → ℂ := fun x => if -η₀ < h x then ofHalfAngle (w x) else E x
  have hE₁x : ∀ x, -η₀ < h x → E₁ x = ofHalfAngle (w x) := fun x hx => if_pos hx
  have hE₁ : ∀ x, -η₀ < h x → E₁ =ᶠ[𝓝 x] fun y => ofHalfAngle (w y) := fun x hx =>
    (hh.continuous.continuousAt.eventually_const_lt hx).mono hE₁x
  have hold : ∀ x, h x ≤ -η → E₁ x = E x := fun x hx => by
    by_cases h1 : -η₀ < h x
    · rw [hE₁x x h1, (hout x hx).1,
        show u x = halfAngle (E x) from (hu1 x h1.le).self_of_nhds]
      exact ofHalfAngle_halfAngle (H.norm_eq_one x) (hne (hre₀' x h1.le))
    · exact if_neg h1
  have hlow : ∀ x, h x ≤ -η₀ → h x < -η := fun x hx => by
    by_contra! h1
    exact ((hmid x h1 (by linarith)).1.2 : -η₀ < h x).not_ge hx
  have hold' : ∀ x, h x < -η → E₁ =ᶠ[𝓝 x] E := fun x hx => by
    filter_upwards [hh.continuous.continuousAt.eventually_lt_const hx] with y hy
    exact hold y hy.le
  have hηη : ∀ x, -η ≤ h x → -η₀ < h x := fun x hx => by
    by_contra! h1
    exact (hlow x h1).not_ge hx
  have hw1 : ∀ x, |w x| < 1 := fun x => (hwb x).trans_lt (max_lt (hub x) one_half_lt_one)
  refine ⟨E₁, W, κ, η, min δ η₀ / 2, hκ, hη, by positivity, fun x => ?_, fun x => ?_, hW, hold,
    fun x h1 h2 => (hmid x h1 h2).1.1, fun x hx => ⟨hre₀' x (hηη x hx).le, ?_⟩, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge (-η₀) (h x) with h1 | h1
    · exact (contDiff_ofHalfAngle.contMDiff.comp hw x).congr_of_eventuallyEq (hE₁ x h1)
    · exact (H.contMDiff x).congr_of_eventuallyEq (hold' x (hlow x h1))
  · by_cases h1 : -η₀ < h x
    · rw [hE₁x x h1, norm_ofHalfAngle]
    · exact (congrArg norm (if_neg h1)).trans (H.norm_eq_one x)
  · rw [hE₁x x (hηη x hx)]
    exact re_ofHalfAngle_neg (hw1 x)
  · rcases lt_or_ge (h x) (-η) with h1 | h1
    · rw [turnRate_congr (hold' x h1)]
      have h2 : turnRate W E x = turnRate X E x := by
        simp only [turnRate, rateAlong, (hout x h1.le).2]
      rw [h2]
      exact (hXr x).1 (hx.trans hd.le)
    · rw [turnRate_congr (hE₁ x (hηη x h1)), turnRate_ofHalfAngle (hw.mdifferentiableAt (by simp))]
      have := (hmid x h1 hx).2
      positivity
  · have h1 : min δ η₀ / 2 < min δ η₀ := half_lt_self (by positivity)
    have h2 := min_le_left δ η₀
    have h3 := min_le_right δ η₀
    obtain ⟨h4, h5⟩ := hin x (by linarith)
    exact ⟨by rw [hE₁x x (by linarith), h4], h5⟩
  · rcases le_total (h x) (-η) with h1 | h1
    · exact ⟨1, one_pos, by rw [hold x h1, one_mul]⟩
    have h2 := hηη x h1
    have h3 : 0 < 1 - (E x).re := by linarith [hre₀' x h2.le]
    obtain ⟨r, hr, hwr⟩ := hsame x (-(E x).im) ⟨(1 - (E x).re)⁻¹, inv_pos.2 h3, by
      rw [show u x = halfAngle (E x) from (hu1 x h2.le).self_of_nhds, halfAngle, div_eq_inv_mul]⟩
      ⟨1, one_pos, (one_mul _).symm⟩ hx
    refine ⟨2 * r / (1 + w x ^ 2), by positivity, ?_⟩
    rw [hE₁x x h2, ofHalfAngle]
    show -(2 * w x) / (1 + w x ^ 2) = _
    rw [div_mul_eq_mul_div, hwr]
    ring

end FurtherProofs.PropertyP

end
