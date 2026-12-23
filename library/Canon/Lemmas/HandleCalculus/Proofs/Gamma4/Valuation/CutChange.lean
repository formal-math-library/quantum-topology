/-
Changing the unit and the chart of a cut inside its box.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Move

/-!
# Changing a cut in its box

The unit of a cut is shrunk, and its chart is turned by an isotopy of the plane which keeps the
circle, by paths of diffeomorphisms of space supported in the box which keep the ball. The sides
move along with the path.

## Main definitions and results

* `HandleCalculus.Gamma4.Cut.shrink`, `HandleCalculus.Gamma4.det_slice_pos`
* `HandleCalculus.Gamma4.Cut.Sides.exists_shrink_path`
* `HandleCalculus.Gamma4.Cut.Sides.exists_turn_path`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder cutBox)

/-- A positive map of space which near a height moves all heights alike moves that plane
positively. -/
theorem det_slice_pos {f : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hf : IsPositive f) {q : ℂ → ℂ}
    (hq : Differentiable ℝ q) {a : ℝ} {x : ℂ}
    (h : ∀ᶠ p : ℂ × ℝ in 𝓝 (x, a), f p = (q p.1, p.2)) :
    0 < LinearMap.det ((fderiv ℝ q x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) := by
  have hd : HasFDerivAt (fun p : ℂ × ℝ => (q p.1, p.2))
      (((fderiv ℝ q x).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℝ)) (x, a) :=
    ((hq x).hasFDerivAt.comp (x, a) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h' := hf (x, a)
  rw [Filter.EventuallyEq.fderiv_eq h, hd.fderiv] at h'
  have e : ((((fderiv ℝ q x).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℂ ℝ) : (ℂ × ℝ) →L[ℝ] ℂ × ℝ) : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) =
      LinearMap.prodMap ((fderiv ℝ q x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) LinearMap.id := by
    ext v <;> simp
  rwa [e, LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h'

namespace Cut

/-- The cut with its unit multiplied by a positive number. -/
def shrink (c : Cut) {l : ℝ} (hl : 0 < l) : Cut where
  chart := c.chart
  height := c.height
  scale := l * c.scale
  scale_ne_zero := mul_ne_zero hl.ne' c.scale_ne_zero
  positive x := by
    rw [show LinearMap.det ((fderiv ℝ c.chart x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * (l * c.scale) =
      l * (LinearMap.det ((fderiv ℝ c.chart x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) * c.scale) by ring]
    exact mul_pos hl (c.positive x)

/-- The chart of a shrunk cut. -/
theorem map_shrink (c : Cut) {l : ℝ} (hl : 0 < l) (p : ℂ × ℝ) :
    (c.shrink hl).map p = c.map (p.1, l * p.2) :=
  Prod.ext rfl (by simp [shrink]; ring)

/-- A shrunk cut is at the level. -/
theorem IsAt.shrink {A : Finset ℝ} {c : Cut} (hc : c.IsAt A) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    (c.shrink hl).IsAt A := by
  refine ⟨hc.1, fun a ha hne => lt_of_le_of_lt ?_ (hc.2 a ha hne)⟩
  show 10 * |l * c.scale| ≤ _
  rw [abs_mul, abs_of_pos hl]
  nlinarith [abs_nonneg c.scale]

/-- The cut with its chart turned by a positive map of the plane. -/
def turn (c : Cut) (q : ℂ ≃ₘ[ℝ] ℂ)
    (hq : ∀ x, 0 < LinearMap.det ((fderiv ℝ q x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) : Cut where
  chart := q.trans c.chart
  height := c.height
  scale := c.scale
  scale_ne_zero := c.scale_ne_zero
  positive x := by
    rw [Diffeomorph.coe_trans, fderiv_comp x (c.chart.contDiff.differentiable (by simp) _)
      (q.contDiff.differentiable (by simp) _), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, mul_right_comm]
    exact mul_pos (c.positive _) (hq x)

/-- The chart of a turned cut. -/
theorem map_turn (c : Cut) (q : ℂ ≃ₘ[ℝ] ℂ)
    (hq : ∀ x, 0 < LinearMap.det ((fderiv ℝ q x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) (p : ℂ × ℝ) :
    (c.turn q hq).map p = c.map (q p.1, p.2) := rfl

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} {κ : ℝ} {P Q : Set (ℂ × ℝ)}

/-- A map supported in the box and keeping the cylinder keeps the ball. -/
theorem Sides.image_eq_of_box (h : c.Sides B B₁ B₂ κ P Q) (k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ))
    (hout : ∀ p ∉ cutBox κ, k p = p) (hwall : ∀ p ∈ cutBox κ, ‖(k p).1‖ = 1 ↔ ‖p.1‖ = 1) :
    ((c.map.symm.trans k).trans c.map) '' B = B := by
  set K := (c.map.symm.trans k).trans c.map
  refine (isBall_image_of_isBall h.isBall K).eq_of_frontier_eq h.isBall ?_
  rw [show frontier (K '' B) = K '' frontier B from (K.toHomeomorph.image_frontier B).symm]
  have hin : ∀ q ∈ cutBox κ, k q ∈ cutBox κ := fun q hq => by
    by_contra hk
    have e : k q = q := k.injective (hout _ hk)
    rw [e] at hk
    exact hk hq
  have hmem : ∀ q, c.map (k q) ∈ frontier B ↔ c.map q ∈ frontier B := fun q => by
    by_cases hq : q ∈ cutBox κ
    · have e : ∀ q ∈ cutBox κ, c.map q ∈ frontier B ↔ ‖q.1‖ = 1 := fun q hq => by
        refine ⟨fun hB => ?_, fun h1 => (h.frontier_inter_box.symm.subset ⟨q, ⟨h1, hq.2⟩, rfl⟩).1⟩
        obtain ⟨q', hq', e⟩ := h.frontier_inter_box.subset ⟨hB, q, hq, rfl⟩
        exact c.map.injective e ▸ hq'.1
      rw [e q hq, e _ (hin q hq), hwall q hq]
    · rw [hout q hq]
  have happ : ∀ q, K (c.map q) = c.map (k q) := fun q => by
    show c.map (k (c.map.symm (c.map q))) = _
    rw [c.map.symm_apply_apply]
  ext p
  obtain ⟨q₀, rfl⟩ : ∃ q, c.map (k q) = p :=
    ⟨k.symm (c.map.symm p), by rw [k.apply_symm_apply, c.map.apply_symm_apply]⟩
  rw [← happ, (EquivLike.injective K).mem_set_image, happ, hmem]

/-- **Shrinking a cut.** A path of maps which keep the ball, starting at the identity, carries
the sides to those of the cuts with smaller units. -/
theorem Sides.exists_shrink_path (h : c.Sides B B₁ B₂ κ P Q) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ (K : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (s : ℝ → ℝ) (hs : ∀ t, 0 < s t) (κ' : ℝ),
      IsDiffeoPath K ∧ (∀ p, K 0 p = p) ∧ (∀ t, K t '' B = B) ∧ (∀ t, l ≤ s t ∧ s t ≤ 1) ∧
      s 1 = l ∧ 0 < κ' ∧ (∀ t, ∀ p ∈ core κ', K t (c.map p) = (c.shrink (hs t)).map p) ∧
      ∀ t, (c.shrink (hs t)).Sides B (K t '' B₁) (K t '' B₂) κ' (K t '' P) (K t '' Q) := by
  have hκ := h.pos
  let β : ℝ → ℝ := fun z => Real.smoothTransition ((20 - z ^ 2) / 4)
  let η : ℂ → ℝ := fun x => Real.smoothTransition
    (((1 + 2 * κ / 3) ^ 2 - ‖x‖ ^ 2) / ((1 + 2 * κ / 3) ^ 2 - (1 + κ / 3) ^ 2))
  let ν : ℝ → ℝ := fun t => (1 - l) * Real.smoothTransition t
  have hden : 0 < (1 + 2 * κ / 3) ^ 2 - (1 + κ / 3) ^ 2 := by nlinarith
  have hν0 : ∀ t, 0 ≤ ν t ∧ ν t ≤ 1 - l := fun t =>
    ⟨mul_nonneg (by linarith) (Real.smoothTransition.nonneg t),
      mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one t)⟩
  have hβd : ∀ z, β z + z * deriv β z ≤ 1 := fun z => by
    have hd : HasDerivAt β (deriv Real.smoothTransition ((20 - z ^ 2) / 4) * (-(2 * z) / 4)) z := by
      have h1 : HasDerivAt (fun z : ℝ => (20 - z ^ 2) / 4) (-(2 * z) / 4) z := by
        simpa using ((hasDerivAt_pow 2 z).const_sub 20).div_const 4
      exact ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0))
        _).hasDerivAt.comp z h1
    rw [hd.deriv]
    have h2 : 0 ≤ deriv Real.smoothTransition ((20 - z ^ 2) / 4) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have h3 : β z ≤ 1 := Real.smoothTransition.le_one _
    nlinarith [mul_nonneg h2 (mul_self_nonneg z)]
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 4)
  have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hν : ContDiff ℝ ∞ ν := contDiff_const.mul Real.smoothTransition.contDiff
  let g : ℝ → ℂ × ℝ → ℝ := fun t p => p.2 * (1 - ν t * η p.1 * β p.2)
  have hg : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => g q.1 q.2 :=
    (contDiff_snd.comp contDiff_snd).mul (contDiff_const.sub
      (((hν.comp contDiff_fst).mul (hη.comp (contDiff_fst.comp contDiff_snd))).mul
        (hβ.comp (contDiff_snd.comp contDiff_snd))))
  have hgd : ∀ t x z, ∃ d > 0, HasDerivAt (fun z => g t (x, z)) d z := fun t x z => by
    refine ⟨1 - ν t * η x * (β z + z * deriv β z), ?_, ?_⟩
    · obtain ⟨n0, n1⟩ := hν0 t
      have e0 : 0 ≤ η x := Real.smoothTransition.nonneg _
      have e1 : η x ≤ 1 := Real.smoothTransition.le_one _
      nlinarith [hβd z, mul_nonneg n0 e0, mul_le_mul n1 e1 e0 (by linarith)]
    · have := (hasDerivAt_id' z).fun_mul
        ((((hβ.differentiable (by simp) z).hasDerivAt).const_mul (ν t * η x)).const_sub 1)
      exact this.congr_deriv (by simp; ring)
  have hmono : ∀ t x, StrictMono fun z => g t (x, z) := fun t x =>
    strictMono_of_hasDerivAt_pos (fun z => (hgd t x z).choose_spec.2)
      fun z => (hgd t x z).choose_spec.1
  have hβ0 : ∀ z : ℝ, 20 ≤ z ^ 2 → β z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  obtain ⟨k, hk, hkf⟩ := exists_isDiffeoPath (f := fun t p => (p.1, g t p))
    ((contDiff_fst.comp contDiff_snd).prodMk hg)
    (fun t => ⟨fun p q e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      refine Prod.ext e1 ((hmono t q.1).injective ?_)
      show g t (q.1, p.2) = g t q
      rwa [show p = (q.1, p.2) from Prod.ext e1 rfl] at e2,
    fun q => by
      have hc : Continuous fun z => g t (q.1, z) :=
        hg.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      rcases le_or_gt 20 (q.2 ^ 2) with hq | hq
      · exact ⟨q, Prod.ext rfl (by simp [g, hβ0 _ hq])⟩
      · have e5 : ∀ z : ℝ, z ^ 2 = 25 → g t (q.1, z) = z := fun z hz => by
          simp [g, hβ0 z (by linarith)]
        obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-5 : ℝ) ≤ 5 by norm_num) hc.continuousOn
          (show q.2 ∈ Icc (g t (q.1, -5)) (g t (q.1, 5)) by
            rw [e5 _ (by norm_num), e5 _ (by norm_num)]; constructor <;> nlinarith)
        exact ⟨(q.1, z), Prod.ext rfl hz⟩⟩)
    fun t p => by
      obtain ⟨x, z⟩ := p
      have hd : HasFDerivAt (fun p => (p.1, g t p)) ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
          (fderiv ℝ (g t) (x, z))) (x, z) :=
        hasFDerivAt_fst.prodMk ((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable
          (by simp) (x, z)).hasFDerivAt
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨hv1, hv2⟩ := Prod.mk_eq_zero.1 hv
      have hv' : v = v.2 • ((0 : ℂ), (1 : ℝ)) := by
        rw [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
        exact Prod.ext hv1 rfl
      obtain ⟨d, hd0, hdz⟩ := hgd t x z
      have hdd : fderiv ℝ (g t) (x, z) (0, 1) = d :=
        (((hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          (x, z)).hasFDerivAt.comp_hasDerivAt z
          ((hasDerivAt_const z x).prodMk (hasDerivAt_id z))).unique hdz
      have hv3 : fderiv ℝ (g t) (x, z) v = 0 := hv2
      rw [hv', map_smul, hdd, smul_eq_mul] at hv3
      rw [hv', (mul_eq_zero.1 hv3).resolve_right hd0.ne', zero_smul]
  have hν1 : ν 1 = 1 - l := by simp [ν]
  have hB : ∀ t, ((c.map.symm.trans (k t)).trans c.map) '' B = B := fun t => by
    refine h.image_eq_of_box (k t) (fun p hp => ?_) fun p _ => by rw [hkf]
    rw [hkf]
    refine Prod.ext rfl ?_
    by_cases h1 : p.1 ∈ closedBall (0 : ℂ) (1 + κ)
    · have h5 : 5 < |p.2| := not_le.1 fun hh => hp ⟨h1, abs_le.1 hh⟩
      simp [g, hβ0 p.2 (by nlinarith [sq_abs p.2])]
    · rw [mem_closedBall_zero_iff, not_le] at h1
      have : η p.1 = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le)
      simp [g, this]
  have hs : ∀ t, 0 < 1 - ν t := fun t => by linarith [hν0 t]
  have hcore : ∀ t, ∀ p ∈ core (κ / 3), ((c.map.symm.trans (k t)).trans c.map) (c.map p) =
      (c.shrink (hs t)).map p := by
    rintro t p ⟨hp1, hp2, hp3⟩
    rw [mem_closedBall_zero_iff] at hp1
    have e1 : η p.1 = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [le_div_iff₀ hden]
      nlinarith [norm_nonneg p.1]
    have e2 : β p.2 = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    rw [map_shrink]
    show c.map (k t (c.map.symm (c.map p))) = _
    rw [c.map.symm_apply_apply, hkf]
    exact congrArg c.map (Prod.ext rfl (by simp only [g, e1, e2]; ring))
  refine ⟨fun t => (c.map.symm.trans (k t)).trans c.map, fun t => 1 - ν t, hs, κ / 3,
    (IsDiffeoPath.const_trans c.map.symm hk).trans_const c.map, fun p => ?_, hB,
    fun t => ⟨by linarith [hν0 t], by linarith [hν0 t]⟩,
    by show 1 - ν 1 = l; rw [hν1]; ring, by linarith, hcore, fun t => ?_⟩
  · have e : k 0 (c.map.symm p) = c.map.symm p := by rw [hkf]; simp [g, ν]
    show c.map (k 0 (c.map.symm p)) = p
    rw [e, c.map.apply_symm_apply]
  · have hscale : ∀ z ∈ Icc (-5 : ℝ) 5, (1 - ν t) * z ∈ Icc (-5 : ℝ) 5 := fun z hz => by
      refine abs_le.1 ?_
      rw [abs_mul, abs_of_pos (hs t)]
      exact (mul_le_of_le_one_left (abs_nonneg z) (by linarith [(hν0 t).1])).trans (abs_le.2 hz)
    have := h.map _ (κ' := κ / 3) (c' := c.shrink (hs t)) (by linarith) (hcore t) ?_
    · rwa [hB] at this
    · rw [hB]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hp, q, ⟨hq1, hq2⟩, rfl⟩
        rw [map_shrink] at hp ⊢
        have hb : c.map (q.1, (1 - ν t) * q.2) ∈ c.box κ :=
          ⟨(q.1, (1 - ν t) * q.2), ⟨closedBall_subset_closedBall (by linarith) hq1,
            hscale _ hq2⟩, rfl⟩
        obtain ⟨q', hq', e⟩ := h.frontier_inter_box.subset ⟨hp, hb⟩
        refine ⟨q, ⟨?_, hq2⟩, map_shrink c (hs t) q⟩
        have := congrArg Prod.fst (c.map.injective e)
        exact this ▸ hq'.1
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨?_, wall_subset_box (by linarith) Subset.rfl ⟨q, hq, rfl⟩⟩
        rw [map_shrink]
        exact (h.frontier_inter_box.symm.subset
          ⟨(q.1, (1 - ν t) * q.2), ⟨hq.1, hscale _ hq.2⟩, rfl⟩).1

/-- **Turning a cut.** An isotopy of the plane which keeps the circle and is supported in the disc
of the box turns the cut by maps which keep the ball. -/
theorem Sides.exists_turn_path (h : c.Sides B B₁ B₂ κ P Q) {θ : ℝ → ℂ ≃ₘ[ℝ] ℂ}
    (hθ : ContDiff ℝ ∞ fun q : ℝ × ℂ => θ q.1 q.2)
    (hθi : ContDiff ℝ ∞ fun q : ℝ × ℂ => (θ q.1).symm q.2) (h0 : ∀ x, θ 0 x = x)
    (hsph : ∀ t x, ‖θ t x‖ = 1 ↔ ‖x‖ = 1) (hout : ∀ t (x : ℂ), 1 + κ ≤ ‖x‖ → θ t x = x)
    (hpos : ∀ t x, 0 < LinearMap.det ((fderiv ℝ (θ t) x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) :
    ∃ K : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath K ∧ (∀ p, K 0 p = p) ∧ (∀ t, K t '' B = B) ∧
      (∀ t, ∀ p ∈ core κ, K t (c.map p) = (c.turn (θ t) (hpos t)).map p) ∧
      ∀ t, (c.turn (θ t) (hpos t)).Sides B (K t '' B₁) (K t '' B₂) κ (K t '' P) (K t '' Q) := by
  let β : ℝ → ℝ := fun z => Real.smoothTransition ((20 - z ^ 2) / 4)
  have hβ : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 4)
  have harg : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (q.1 * β q.2.2, q.2.1) :=
    (contDiff_fst.mul (hβ.comp (contDiff_snd.comp contDiff_snd))).prodMk
      (contDiff_fst.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (θ (q.1 * β q.2.2) q.2.1, q.2.2) :=
    (hθ.comp harg).prodMk (contDiff_snd.comp contDiff_snd)
  have hAi : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => ((θ (q.1 * β q.2.2)).symm q.2.1, q.2.2) :=
    (hθi.comp harg).prodMk (contDiff_snd.comp contDiff_snd)
  let k : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := fun p => (θ (t * β p.2) p.1, p.2)
      invFun := fun p => ((θ (t * β p.2)).symm p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hAi.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  have hk : IsDiffeoPath k := ⟨hA, hAi⟩
  have hB : ∀ t, ((c.map.symm.trans (k t)).trans c.map) '' B = B := fun t => by
    refine h.image_eq_of_box (k t) (fun p hp => ?_) fun p _ => hsph _ _
    refine Prod.ext ?_ rfl
    show θ (t * β p.2) p.1 = p.1
    by_cases h1 : p.1 ∈ closedBall (0 : ℂ) (1 + κ)
    · have h5 : 5 < |p.2| := not_le.1 fun hh => hp ⟨h1, abs_le.1 hh⟩
      rw [show β p.2 = 0 from Real.smoothTransition.zero_of_nonpos
        (by nlinarith [sq_abs p.2]), mul_zero, h0]
    · rw [mem_closedBall_zero_iff, not_le] at h1
      exact hout _ _ h1.le
  have hcore : ∀ t, ∀ p ∈ core κ, ((c.map.symm.trans (k t)).trans c.map) (c.map p) =
      (c.turn (θ t) (hpos t)).map p := by
    rintro t p ⟨-, hp2, hp3⟩
    rw [map_turn]
    show c.map (k t (c.map.symm (c.map p))) = _
    rw [c.map.symm_apply_apply]
    show c.map (θ (t * β p.2) p.1, p.2) = _
    rw [show β p.2 = 1 from Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]; nlinarith), mul_one]
  refine ⟨fun t => (c.map.symm.trans (k t)).trans c.map,
    (IsDiffeoPath.const_trans c.map.symm hk).trans_const c.map, fun p => ?_, hB, hcore, fun t => ?_⟩
  · show c.map (θ (0 * β (c.map.symm p).2) (c.map.symm p).1, (c.map.symm p).2) = p
    rw [zero_mul, h0, Prod.mk.eta, c.map.apply_symm_apply]
  · have hbox : ∀ q : ℂ × ℝ, q ∈ cutBox κ → (θ t q.1, q.2) ∈ cutBox κ := fun q hq => by
      refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), hq.2⟩
      have e : θ t q.1 = q.1 := (θ t).injective (hout t _ hlt.le)
      simp only [e] at hlt
      linarith [mem_closedBall_zero_iff.1 hq.1]
    have := h.map _ (κ' := κ) (c' := c.turn (θ t) (hpos t)) h.pos (hcore t) ?_
    · rwa [hB] at this
    · rw [hB]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hp, q, hq, rfl⟩
        rw [map_turn] at hp ⊢
        obtain ⟨q', hq', e⟩ := h.frontier_inter_box.subset ⟨hp, _, hbox q hq, rfl⟩
        exact ⟨q, ⟨(hsph t q.1).1 ((congrArg (fun r : ℂ × ℝ => ‖r.1‖)
          (c.map.injective e)).symm.trans hq'.1), hq.2⟩, map_turn c (θ t) (hpos t) q⟩
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨?_, wall_subset_box h.pos.le Subset.rfl ⟨q, hq, rfl⟩⟩
        rw [map_turn]
        exact (h.frontier_inter_box.symm.subset ⟨(θ t q.1, q.2), ⟨(hsph t q.1).2 hq.1, hq.2⟩,
          rfl⟩).1

end Cut

end HandleCalculus.Gamma4

end
