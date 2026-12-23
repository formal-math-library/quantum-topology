/-
A function and a field that increases it are exchanged for others next to the edge of a side.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.Proofs.Transition
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.EdgeRates

/-!
# Changes at an edge

Let two fields cross the edge of a side where the sign `s` tells, and let each increase a function
with the signs of `s` on the edge.  Then the first function and the first field, outside the side,
can be joined to a small multiple of the second function and the second field, on the side, so that
the function increases along the field everywhere between.  In the middle both fields increase
`s exp (-L h)` for large `L`.

## Main results

* `FurtherProofs.PropertyP.CrossesEdge.exists_change`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h s u ψ : N → ℝ} {X V : N → EuclideanSpace ℝ (Fin 3)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Points of small height below the edge are near the edge. -/
theorem exists_mem_of_height [CompactSpace N] (hh : Continuous h) {O : Set N}
    (hO : O ∈ 𝓝ˢ {x | h x = 0}) : ∃ η > 0, ∀ x, -η ≤ h x → h x ≤ 0 → x ∈ O := by
  obtain ⟨W, hW, hKW, hWO⟩ := mem_nhdsSet_iff_exists.1 hO
  obtain ⟨η, hη, h1⟩ := ((isClosed_le hh continuous_const).inter
    hW.isClosed_compl).isCompact.exists_forall_le' (f := fun x => -h x) (a := 0)
    hh.neg.continuousOn fun x (hx : h x ≤ 0 ∧ x ∈ Wᶜ) =>
      neg_pos.2 (hx.1.lt_of_ne fun h0 => hx.2 (hKW h0))
  refine ⟨η / 2, half_pos hη, fun x h2 h3 => hWO (not_not.1 fun h4 => ?_)⟩
  linarith [h1 x ⟨h3, h4⟩]

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where a field crosses the edge of a side at a zero of the sign, the height and a function that
it increases are independent. -/
theorem CrossesEdge.surjective_mfderiv (H : CrossesEdge X h s) (hh : Chartwise.IsCompactSide h)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {x : N} (hx : h x = 0) (hs : s x = 0)
    (hXu : 0 < rateAlong X u x) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, u y)) x) := by
  obtain ⟨c, -, hc⟩ := H.rate_height
  refine surjective_mfderiv_pair (hh.contMDiff.mdifferentiableAt (by simp))
    (hu.mdifferentiableAt (by simp)) (hh.regular x hx) (v := X x) ?_ hXu.ne'
  exact (hc x hx).2.trans (by rw [hs, mul_zero, neg_zero])

/-- The middle function `s exp (-L h)` increases on the edge along every field that crosses it. -/
theorem CrossesEdge.exists_rate_pos (H : CrossesEdge X h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    ∃ L₀, ∀ L, L₀ ≤ L → ∀ x, h x = 0 →
      0 < rateAlong X (fun y => s y * Real.exp (-L * h y)) x := by
  obtain ⟨c, hc, hcr⟩ := H.rate_height
  obtain ⟨L₀, -, hL₀⟩ := exists_pos_add_mul hh.isCompact_zeros
    (p := rateAlong X s) (q := fun x => c x * s x ^ 2)
    (contMDiff_rateAlong hs hX).continuous.continuousOn
    (hc.mul (hs.continuous.pow 2)).continuousOn (fun x hx => by
      have := (hcr x hx).1
      positivity) fun x hx h0 => H.rate_sign x hx <| by
      have := (hcr x hx).1.ne'
      simpa [this] using h0
  refine ⟨L₀, fun L hL x hx => ?_⟩
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := hh.contMDiff.mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun t : ℝ => Real.exp (-L * t)) (h x) := by fun_prop
  have h3 : rateAlong X (fun y => Real.exp (-L * h y)) x = L * (c x * s x) := by
    rw [rateAlong_real_comp X (f := fun t : ℝ => Real.exp (-L * t)) h2 h1, (hcr x hx).2, hx]
    have h4 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (Real.exp (-L * 0) * (-L * 1)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul (-L)).exp
    rw [h4.deriv]
    simp
  rw [rateAlong_mul X (v := fun y => Real.exp (-L * h y)) (hs.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt.comp x h1), h3, hx, mul_zero, Real.exp_zero, one_mul]
  have h5 := hL₀ x hx
  have h6 := (hcr x hx).1
  nlinarith [mul_nonneg (mul_nonneg h6.le (sq_nonneg (s x))) (sub_nonneg.2 hL)]

/-- The quotient of the sign by a function with the same signs that a field increases is bounded on
the edge, from both sides. -/
theorem CrossesEdge.exists_ratio_bounds (H : CrossesEdge X h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hXu : ∀ x, h x = 0 → 0 < rateAlong X u x)
    (hsu : ∀ x, h x = 0 → (0 < s x ↔ 0 < u x) ∧ (s x = 0 ↔ u x = 0)) :
    ∃ m B : ℝ, 0 < m ∧ 0 < B ∧ ∀ x, h x = 0 → ∃ v, m ≤ v ∧ v ≤ B ∧ s x = v * u x := by
  obtain ⟨v, hv, hvs, -⟩ := exists_edge_ratio hh hs hu hsu
    (fun x hx h0 => H.surjective_mfderiv hh hs hx h0 (H.rate_sign x hx h0))
    (fun x hx h0 => H.surjective_mfderiv hh hu hx ((hsu x hx).2.2 h0) (hXu x hx))
  have : CompactSpace {x // h x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  obtain ⟨m, hm, hmv⟩ := isCompact_univ.exists_forall_le' v.continuous.continuousOn fun z _ => hv z
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn v.continuous.continuousOn
  exact ⟨m, max B 1, hm, by positivity, fun x hx => ⟨v ⟨x, hx⟩, hmv _ (mem_univ _),
    ((le_abs_self _).trans (hB _ (mem_univ _))).trans (le_max_left _ _), hvs ⟨x, hx⟩⟩⟩

/-- **Changes at an edge.** A function `u` that increases along a field `X` across the edge of a
side is joined to a small multiple of a function `ψ` that increases along a field `V` across the
same edge: the new function and the new field are the old ones off a given neighbourhood of the side
and the second ones on the side, and between the new function increases along the new field.  It has
the signs that `u`, `s` and `ψ` have in common. -/
theorem CrossesEdge.exists_change [T2Space N] [CompactSpace N] (H : CrossesEdge X h s)
    (HV : CrossesEdge V h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hV : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) N))
    (hXu : ∀ x, h x = 0 → 0 < rateAlong X u x) (hVψ : ∀ x, h x = 0 → 0 < rateAlong V ψ x)
    (hsu : ∀ x, h x = 0 → (0 < s x ↔ 0 < u x) ∧ (s x = 0 ↔ u x = 0))
    (hsψ : ∀ x, h x = 0 → (0 < s x ↔ 0 < ψ x) ∧ (s x = 0 ↔ ψ x = 0))
    {b : ℝ} (hb : 0 < b) {O : Set N} (hO : O ∈ 𝓝ˢ {x | h x = 0}) :
    ∃ (w : N → ℝ) (W : N → EuclideanSpace ℝ (Fin 3)) (κ η : ℝ), 0 < κ ∧ 0 < η ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ x, -η ≤ h x → h x ≤ 0 → x ∈ O ∧ 0 < rateAlong W w x) ∧
      (∀ x, h x ≤ -η → w x = u x ∧ W x = X x) ∧
      (∃ δ > 0, ∀ x, -δ ≤ h x → w x = κ * ψ x ∧ W x = V x) ∧ (∀ x, |w x| ≤ max |u x| b) ∧
      ∀ x t, (∃ r > 0, u x = r * t) → (∃ r > 0, s x = r * t) → (∃ r > 0, ψ x = r * t) →
        ∃ r > 0, w x = r * t := by
  -- the middle function
  obtain ⟨L₁, hL₁⟩ := H.exists_rate_pos hh hs hX
  obtain ⟨L₂, hL₂⟩ := HV.exists_rate_pos hh hs hV
  set L := max L₁ L₂
  set q : N → ℝ := fun y => s y * Real.exp (-L * h y)
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q :=
    hs.mul ((by fun_prop : ContDiff ℝ ∞ fun t : ℝ => Real.exp (-L * t)).contMDiff.comp hh.contMDiff)
  have hq0 : ∀ x, h x = 0 → q x = s x := fun x hx => by simp [q, hx]
  obtain ⟨m₁, B₁, hm₁, hB₁, hr₁⟩ := H.exists_ratio_bounds hh hs hu hXu hsu
  obtain ⟨m₂, B₂, hm₂, -, hr₂⟩ := HV.exists_ratio_bounds hh hs hψ hVψ hsψ
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨c₁, -, hc₁⟩ := H.rate_height
  obtain ⟨c₂, -, hc₂⟩ := HV.rate_height
  -- the factors
  set κ₀ : ℝ := min B₁⁻¹ (b / (|M₁| + 1))
  have hκ₀ : 0 < κ₀ := by positivity
  set κ : ℝ := min (κ₀ * m₂) (b / (|M₂| + 1))
  have hκ : 0 < κ := by positivity
  have hle : ∀ {k M t : ℝ}, 0 < k → k ≤ b / (|M| + 1) → |t| ≤ M → |k * t| ≤ b := by
    intro k M t hk hkb ht
    have h1 : |t| ≤ |M| + 1 := by linarith [le_abs_self M]
    rw [abs_mul, abs_of_pos hk]
    calc k * |t| ≤ b / (|M| + 1) * (|M| + 1) := by gcongr
      _ = b := div_mul_cancel₀ _ (by positivity)
  have hqb : ∀ x, |κ₀ * q x| ≤ b := fun x => hle hκ₀ (min_le_right _ _) (hM₁ x (mem_univ x))
  have hψb : ∀ x, |κ * ψ x| ≤ b := fun x => hle hκ (min_le_right _ _) (hM₂ x (mem_univ x))
  have hκq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => κ₀ * q x := contMDiff_const.mul hq
  have hκψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => κ * ψ x := contMDiff_const.mul hψ
  have hmul : ∀ {f : N → ℝ} (Z : N → EuclideanSpace ℝ (Fin 3)) {k : ℝ} {x : N},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → 0 < k → 0 < rateAlong Z f x →
        0 < rateAlong Z (fun y => k * f y) x := fun {f} Z {k x} hf hk h0 => by
    rw [rateAlong_mul Z (u := fun _ => k) mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
      rateAlong_const, mul_zero, add_zero]
    exact mul_pos hk h0
  have hXq : ∀ x, h x = 0 → 0 < rateAlong X (fun y => κ₀ * q y) x := fun x hx =>
    hmul X hq hκ₀ (hL₁ L (le_max_left _ _) x hx)
  have hVq : ∀ x, h x = 0 → 0 < rateAlong V (fun y => κ₀ * q y) x := fun x hx =>
    hmul V hq hκ₀ (hL₂ L (le_max_right _ _) x hx)
  -- the two transitions
  obtain ⟨O₁, hO₁, ht₁⟩ := exists_transition hh hX hu hκq hXu hXq fun x hx => by
    obtain ⟨v, hmv, hv, hsv⟩ := hr₁ x hx
    have hv0 : 0 < v := hm₁.trans_le hmv
    have h1 : κ₀ * v ≤ 1 :=
      calc κ₀ * v ≤ B₁⁻¹ * B₁ := mul_le_mul (min_le_left _ _) hv hv0.le (inv_nonneg.2 hB₁.le)
        _ = 1 := inv_mul_cancel₀ hB₁.ne'
    have h2 := (hc₁ x hx).1
    rw [(hc₁ x hx).2, hq0 x hx, hsv]
    have h3 : 0 ≤ c₁ x * v * (u x) ^ 2 * (1 - κ₀ * v) := by
      have := sub_nonneg.2 h1
      positivity
    linarith
  obtain ⟨O₃, hO₃, ht₃⟩ := exists_transition hh hV hκq hκψ hVq
    (fun x hx => hmul V hψ hκ (hVψ x hx)) fun x hx => by
    obtain ⟨v, hv, -, hsv⟩ := hr₂ x hx
    have h1 : κ ≤ κ₀ * v := (min_le_left _ _).trans (by gcongr)
    have h2 := (hc₂ x hx).1
    rw [(hc₂ x hx).2, hq0 x hx, hsv]
    have h3 : 0 ≤ c₂ x * v * (ψ x) ^ 2 * (κ₀ * v - κ) := by
      have := hm₂.trans_le hv
      have := sub_nonneg.2 h1
      positivity
    linarith
  have hO₂ : {x | 0 < rateAlong X (fun y => κ₀ * q y) x ∧ 0 < rateAlong V (fun y => κ₀ * q y) x} ∈
      𝓝ˢ {x | h x = 0} :=
    inter_mem
      ((isOpen_lt continuous_const (contMDiff_rateAlong hκq hX).continuous).mem_nhdsSet.2 hXq)
      ((isOpen_lt continuous_const (contMDiff_rateAlong hκq hV).continuous).mem_nhdsSet.2 hVq)
  obtain ⟨η, hη, hnear⟩ := exists_mem_of_height hh.contMDiff.continuous
    (inter_mem hO (inter_mem hO₁ (inter_mem hO₂ hO₃)))
  obtain ⟨χ₁, hχ₁, hI₁, hz₁, ⟨δ₁, hδ₁, ho₁⟩, hp₁⟩ := ht₁ η hη
  obtain ⟨χ₂, hχ₂, hI₂, hz₂, ⟨δ₂, hδ₂, ho₂⟩, -⟩ := exists_slowStep one_pos (half_pos hδ₁)
  obtain ⟨χ₃, hχ₃, hI₃, hz₃, ⟨δ₃, hδ₃, ho₃⟩, hp₃⟩ := ht₃ (δ₂ / 2) (half_pos hδ₂)
  have hord : ∀ {χ : ℝ → ℝ} {a b : ℝ}, (∀ t ≤ -a, χ t = 0) → (∀ t, -b ≤ t → χ t = 1) → b < a := by
    intro χ a b h0 h1
    by_contra! hab
    exact zero_ne_one ((h0 (-a) le_rfl).symm.trans (h1 (-a) (neg_le_neg hab)))
  have h12 : δ₂ < δ₁ / 2 := hord hz₂ ho₂
  have h23 : δ₃ < δ₂ / 2 := hord hz₃ ho₃
  have h01 : δ₁ < η := hord hz₁ ho₁
  -- the new function and the new field
  set w : N → ℝ := fun x => u x + χ₁ (h x) * (κ₀ * q x - u x) + χ₃ (h x) * (κ * ψ x - κ₀ * q x)
  set W : N → EuclideanSpace ℝ (Fin 3) := fun x => X x + χ₂ (h x) • (V x - X x)
  have hcomp : ∀ {χ : ℝ → ℝ}, ContDiff ℝ ∞ χ → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => χ (h x) :=
    fun hχ => hχ.contMDiff.comp hh.contMDiff
  have hrate : ∀ {g : N → ℝ} {x : N}, w =ᶠ[𝓝 x] g → ∀ Z : N → EuclideanSpace ℝ (Fin 3),
      W x = Z x → rateAlong W w x = rateAlong Z g x := fun {g x} hg Z hZ => by
    rw [rateAlong, hg.mfderiv_eq, hZ]
    rfl
  have hfield : ∀ (g : N → ℝ) (x : N), rateAlong W g x =
      (1 - χ₂ (h x)) * rateAlong X g x + χ₂ (h x) * rateAlong V g x := fun g x => by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
    show A (X x + χ₂ (h x) • (V x - X x)) = (1 - χ₂ (h x)) * A (X x) + χ₂ (h x) * A (V x)
    rw [map_add, map_smul, map_sub, smul_eq_mul]
    ring
  have hcombo : ∀ {t a c B : ℝ}, t ∈ Icc (0 : ℝ) 1 → |a| ≤ B → |c| ≤ B → |a + t * (c - a)| ≤ B := by
    intro t a c B ⟨h0, h1⟩ ha hc
    rw [abs_le] at ha hc ⊢
    constructor <;> nlinarith
  have hhc := hh.contMDiff.continuous
  refine ⟨w, W, κ, η, hκ, hη, ?_, ?_, fun x h1 h2 => ?_, fun x hx => ?_, ⟨δ₃, hδ₃, fun x hx => ?_⟩,
    fun x => ?_, ?_⟩
  · exact (hu.add ((hcomp hχ₁).mul (hκq.sub hu))).add ((hcomp hχ₃).mul (hκψ.sub hκq))
  · exact hX.add_section ((hcomp hχ₂).smul_section (hV.sub_section hX))
  · obtain ⟨hxO, hx1, hx2, hx3⟩ := hnear x h1 h2
    refine ⟨hxO, ?_⟩
    rcases lt_or_ge (h x) (-(δ₁ / 2)) with h3 | h3
    · rw [hrate (g := fun y => u y + χ₁ (h y) * (κ₀ * q y - u y)) ?_ X ?_]
      · exact hp₁ x hx1 h2
      · filter_upwards [hhc.continuousAt.eventually_lt_const h3] with y hy
        simp [w, hz₃ (h y) (by linarith)]
      · simp [W, hz₂ (h x) h3.le]
    rcases lt_or_ge (h x) (-(δ₂ / 2)) with h4 | h4
    · rw [hrate (g := fun y => κ₀ * q y) ?_ W rfl, hfield]
      · obtain ⟨h5, h6⟩ := hI₂ (h x)
        exact (lt_min hx2.1 hx2.2).trans_le
          (Convex.min_le_combo _ _ (sub_nonneg.2 h6) h5 (sub_add_cancel _ _))
      · filter_upwards [hhc.continuousAt.eventually_lt_const h4,
          hhc.continuousAt.eventually_const_lt (show -δ₁ < h x by linarith)] with y hy hy'
        simp [w, hz₃ (h y) hy.le, ho₁ (h y) hy'.le]
    · rw [hrate (g := fun y => κ₀ * q y + χ₃ (h y) * (κ * ψ y - κ₀ * q y)) ?_ V ?_]
      · exact hp₃ x hx3 h2
      · filter_upwards [hhc.continuousAt.eventually_const_lt (show -δ₁ < h x by linarith)] with y hy
        simp [w, ho₁ (h y) hy.le]
      · simp [W, ho₂ (h x) (by linarith)]
  · simp [w, W, hz₁ (h x) hx, hz₂ (h x) (by linarith), hz₃ (h x) (by linarith)]
  · simp [w, W, ho₁ (h x) (by linarith), ho₂ (h x) (by linarith), ho₃ (h x) hx]
  · rcases le_total (h x) (-(δ₂ / 2)) with h1 | h1
    · simpa [w, hz₃ (h x) h1] using
        hcombo (hI₁ (h x)) (le_max_left |u x| b) ((hqb x).trans (le_max_right _ _))
    · simpa [w, ho₁ (h x) (by linarith)] using
        (hcombo (hI₃ (h x)) (hqb x) (hψb x)).trans (le_max_right |u x| b)
  · rintro x t ⟨r₁, hr₁, h1⟩ ⟨r₂, hr₂, h2⟩ ⟨r₃, hr₃, h3⟩
    have h4 : χ₃ (h x) ≤ χ₁ (h x) := by
      rcases le_total (h x) (-(δ₂ / 2)) with h5 | h5
      · rw [hz₃ (h x) h5]
        exact (hI₁ (h x)).1
      · rw [ho₁ (h x) (by linarith)]
        exact (hI₃ (h x)).2
    set e := Real.exp (-L * h x)
    have he : 0 < e := Real.exp_pos _
    have hm : 0 < min r₁ (min (κ₀ * e * r₂) (κ * r₃)) := by positivity
    refine ⟨(1 - χ₁ (h x)) * r₁ + (χ₁ (h x) - χ₃ (h x)) * (κ₀ * e * r₂) + χ₃ (h x) * (κ * r₃),
      hm.trans_le ?_, ?_⟩
    · have h5 := mul_le_mul_of_nonneg_left (min_le_left r₁ (min (κ₀ * e * r₂) (κ * r₃)))
        (sub_nonneg.2 (hI₁ (h x)).2)
      have h6 := mul_le_mul_of_nonneg_left ((min_le_right r₁ (min (κ₀ * e * r₂) (κ * r₃))).trans
        (min_le_left _ _)) (sub_nonneg.2 h4)
      have h7 := mul_le_mul_of_nonneg_left ((min_le_right r₁ (min (κ₀ * e * r₂) (κ * r₃))).trans
        (min_le_right _ _)) (hI₃ (h x)).1
      linarith
    · simp only [w, q, h1, h2, h3]
      ring

end FurtherProofs.PropertyP

end
