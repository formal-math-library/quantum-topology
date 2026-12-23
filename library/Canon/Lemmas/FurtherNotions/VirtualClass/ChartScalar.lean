/-
The multiplicative group acts on the charts of the graphs.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Scalars
import Canon.Lemmas.GromovWitten.VirtualClass.ChartGroup
import Canon.Lemmas.GromovWitten.VirtualClass.ChartMapRoots
import Canon.Lemmas.GromovWitten.VirtualClass.VertexCompact
import Canon.Lemmas.FurtherNotions.VirtualClass.VertexScalar

/-!
# The torus acts on the charts of the graphs

A scalar `s` multiplies the vectors of the chart of a graph by `s` at the vertices over `0` and by
`s⁻¹` at those over `∞`.  If the new point lies in the chart, its stable map is the old one
multiplied by `s ^ d !`.

## Main results

* `GromovWitten.FixedMaps.IsChartMap.smul`
-/

open Function Set OnePoint Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint
open scoped Manifold Nat

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps

/-- The roots of a disjoint union of multiples. -/
private theorem PolarMap.sumRoots_smul {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ}
    (P : ∀ v, PolarMap (μ v)) (σ : (Σ v, Fin (n v)) ≃ Fin N) (t : ℂˣ)
    (D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier) {τ : ∀ v, Fin (n v) → ℂ} {T : Fin N → ℂ}
    (hT : ∀ v i, T (σ ⟨v, i⟩) = τ v i) :
    sumRoots (fun v => t • P v) σ (fun v i x => D v i (τ v i * x)) =
      fun k x => sumRoots P σ D k (T k * x) := by
  funext k x
  have h : τ (σ.symm k).1 (σ.symm k).2 = T k := by
    rw [← hT]
    exact congrArg T (σ.apply_symm_apply k)
  exact congrArg (fun c => inSum P σ _ (D _ (σ.symm k).2 (c * x))) h

/-- The torus acts on maps glued from disjoint unions. -/
private theorem IsGlued.smul_sum {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {a b N : ℕ}
    {n : Fin a → ℕ} {n' : Fin b → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {μ' : ∀ v, Fin (n' v) → ℕ}
    {ν : Fin N → ℕ} {P : ∀ v, PolarMap (μ v)} {Q : ∀ v, PolarMap (μ' v)}
    {σ : (Σ v, Fin (n v)) ≃ Fin N} {σ' : (Σ v, Fin (n' v)) ≃ Fin N}
    {hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i} {hσ' : ∀ v i, ν (σ' ⟨v, i⟩) = μ' v i} {R : ℝ}
    {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier} {E : ∀ v, Fin (n' v) → ℂ → (Q v).curve.carrier}
    {j : (PolarMap.sum P σ hσ).curve.carrier → C.carrier}
    {k : (PolarMap.sum Q σ' hσ').curve.carrier → C.carrier}
    (h : IsGlued f (.sum P σ hσ) (.sum Q σ' hσ') R (PolarMap.sumRoots P σ D)
      (PolarMap.sumRoots Q σ' E) j k) {t : ℂˣ} {T : Fin N → ℂ} (hT : ∀ k, T k ^ ν k = t) {R' : ℝ}
    (hR : R' ≤ ‖(t : ℂ)‖ * R) (hR' : ‖(t : ℂ)‖ * R' ≤ R) {τ : ∀ v, Fin (n v) → ℂ}
    (hτ : ∀ v i, T (σ ⟨v, i⟩) = τ v i) {τ' : ∀ v, Fin (n' v) → ℂ}
    (hτ' : ∀ v i, (T (σ' ⟨v, i⟩))⁻¹ = τ' v i) :
    IsGlued (fun x => dilation t • f x) (.sum (fun v => t • P v) σ hσ)
      (.sum (fun v => t⁻¹ • Q v) σ' hσ') R'
      (PolarMap.sumRoots (fun v => t • P v) σ fun v i x => D v i (τ v i * x))
      (PolarMap.sumRoots (fun v => t⁻¹ • Q v) σ' fun v i x => E v i (τ' v i * x)) j k := by
  rw [PolarMap.sumRoots_smul P σ t D hτ,
    PolarMap.sumRoots_smul Q σ' t⁻¹ E (T := fun k => (T k)⁻¹) hτ']
  exact h.smul hT hR hR'

end GromovWitten

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The scalars act on the polar maps at every vertex. -/
theorem isHomogeneous_vertexModel {v : Fin a ⊕ Fin b} {m : ℕ} (hm : 0 < m)
    (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m) {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
      Fin _ → C.carrier → ℂ} (hz : IsMarkCoordinates (m + 1) z) :
    (vertexModel hd hm hΓ hz).IsHomogeneous := by
  by_cases hv : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_one hd hm hΓ hz hv h1
      rw [h]
      exact (VertexModel.isHomogeneous_cover ..).reindex _ _
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at hv
        omega
      obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_two hd hm hΓ hz hv h2
      rw [h]
      exact (VertexModel.isHomogeneous_node ..).reindex _ _
  · obtain ⟨hg, hN, hr, hn, h⟩ := vertexModel_of_not_isPoint hd hm hΓ hz hv
    rw [h]
    exact (VertexModel.isHomogeneous_stable ..).reindex _ _

/-- A scalar at a vertex over `0`, its inverse at one over `∞`. -/
private def sideScalar (s : ℂˣ) (v : Fin a ⊕ Fin b) : ℂˣ :=
  bif v.isRight then s⁻¹ else s

variable {y : GraphChart Γ hd} {f : StableMap g 0 d}

/-- Scalars near one act on the stable map of a point. -/
private theorem IsChartMap.eventually_smul (h : IsChartMap y f) : ∀ᶠ s in 𝓝 (1 : ℂˣ),
    ∀ y' : GraphChart Γ hd, (∀ v, y'.1 v = (sideScalar s v : ℂ) • y.1 v) →
      IsChartMap y' (dilation (s ^ d !) • f) := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, ht, hj⟩ := h
  have h1 : Tendsto (fun s : ℂˣ => ‖((s ^ d ! : ℂˣ) : ℂ)‖) (𝓝 1) (𝓝 1) := by
    have : Continuous fun s : ℂˣ => ‖((s ^ d ! : ℂˣ) : ℂ)‖ :=
      (Units.continuous_val.comp (continuous_pow _)).norm
    simpa using this.tendsto 1
  filter_upwards [h1.eventually_lt_const hR, h1.eventually_const_lt (inv_lt_one_of_one_lt₀ hR)]
    with s hs hs' y' hy'
  have hu0 : 0 < ‖((s ^ d ! : ℂˣ) : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  obtain ⟨R', hR'1, hR'⟩ := exists_between (lt_min
    ((inv_lt_iff_one_lt_mul₀ (one_pos.trans hR)).1 hs') ((one_lt_div hu0).2 hs))
  rw [lt_min_iff] at hR'
  have hl : R' ≤ ‖((s ^ d ! : ℂˣ) : ℂ)‖ * R := hR'.1.le
  have hr : ‖((s ^ d ! : ℂˣ) : ℂ)‖ * R' ≤ R := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hu0).1 hR'.2).le
  have hq (v : Fin a ⊕ Fin b) (i : Fin (slots Γ ![] v).length) :
      ((sideScalar s v : ℂ) ^ (d ! / placeDegree Γ v i)) ^ placeDegree Γ v i =
        (sideScalar s v ^ d ! : ℂˣ) := by
    rw [← pow_mul, Nat.div_mul_cancel (placeDegree_dvd (degree_dvd_factorial Γ) i),
      Units.val_pow_eq_pow_val]
  have hσ (v : Fin a ⊕ Fin b) : ‖((sideScalar s v ^ d ! : ℂˣ) : ℂ)‖ * R' ≤ R := by
    rcases v with v | v
    · exact hr
    · change ‖((s⁻¹ ^ d ! : ℂˣ) : ℂ)‖ * R' ≤ R
      rw [inv_pow, Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ hu0]
      exact hl
  refine ⟨fun v => sideScalar s v ^ d ! • P v,
    fun v i => (sideScalar s v : ℂ) ^ (d ! / placeDegree Γ v i) * t v i, R',
    fun v i x => D v i ((sideScalar s v : ℂ) ^ (d ! / placeDegree Γ v i) * x), j, hR'1, fun v => ?_,
    fun v => ((hD v).mono (hσ v)).smul (hq v), fun v i => ?_, ?_⟩
  · rw [hy']
    exact isHomogeneous_vertexModel _ _ _ (hP v) (sideScalar s v)
  · rw [curveDeriv_comp_mul ((hD v).mdifferentiableAt_zero (one_pos.trans hR) i), ht]
  · have h2 (k : Fin e) : ((s : ℂ) ^ (d ! / Γ.degree k)) ^ (Γ.degree k : ℕ) = (s ^ d ! : ℂˣ) := by
      rw [← pow_mul, Nat.div_mul_cancel (degree_dvd_factorial Γ k), Units.val_pow_eq_pow_val]
    refine IsGlued.smul_sum hj h2 hl hr (fun v i => ?_) fun v i => ?_
    · rw [degree_leftSlots]
      rfl
    · rw [degree_rightSlots, ← inv_pow, ← Units.val_inv_eq_inv_val]
      rfl

/-- The isomorphism class of the stable map of a point is determined. -/
theorem IsChartMap.iff_toModuli_eq (h : IsChartMap y f) {f' : StableMap g 0 d} :
    IsChartMap y f' ↔ f'.toModuli = f.toModuli := by
  refine ⟨fun h' => Quotient.sound ((h'.equiv_iff_exists_smul_eq h).2 ⟨1, one_smul _ y⟩),
    fun h' => ?_⟩
  obtain ⟨c, hc⟩ := equiv_iff_exists_isMapIso.1 (Quotient.exact h'.symm)
  obtain ⟨P, t, R, D, j, hR, hP, hD, ht, hj⟩ := h
  exact ⟨P, t, R, D, fun v => c.toEquiv ∘ j v, hR, hP, hD, ht, IsGlued.comp_isMapIso hj hc⟩

/-- The exponential of `w`, as a unit. -/
private def expUnit (w : ℂ) : ℂˣ :=
  Units.mk0 _ (Complex.exp_ne_zero w)

private theorem expUnit_add (w z : ℂ) : expUnit (w + z) = expUnit w * expUnit z :=
  Units.ext (Complex.exp_add w z)

private theorem expUnit_zero : expUnit 0 = 1 :=
  Units.ext Complex.exp_zero

private theorem continuous_expUnit : Continuous expUnit :=
  Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp

private theorem sideScalar_mul (s t : ℂˣ) (v : Fin a ⊕ Fin b) :
    sideScalar (s * t) v = sideScalar s v * sideScalar t v := by
  rcases v with v | v
  · rfl
  · exact mul_inv s t

private theorem sideScalar_one (v : Fin a ⊕ Fin b) : sideScalar 1 v = 1 := by
  rcases v with v | v
  · rfl
  · exact inv_one

private theorem exists_norm_sideScalar (v : Fin a ⊕ Fin b) :
    ∃ c : ℝ, ∀ w, ‖(sideScalar (expUnit w) v : ℂ)‖ = Real.exp (c * w.re) := by
  rcases v with v | v
  · exact ⟨1, fun w => by rw [one_mul]; exact Complex.norm_exp w⟩
  · refine ⟨-1, fun w => ?_⟩
    rw [neg_one_mul, Real.exp_neg, ← Complex.norm_exp, ← norm_inv]
    rfl

/-- The scalars between one and `exp w` move a point in the chart if `exp w` does. -/
private theorem GraphChart.exists_smul {y y' : GraphChart Γ hd} {w : ℂ}
    (hy : ∀ v, y'.1 v = (sideScalar (expUnit w) v : ℂ) • y.1 v) (τ : unitInterval) :
    ∃ y'' : GraphChart Γ hd, ∀ v, y''.1 v = (sideScalar (expUnit (τ * w)) v : ℂ) • y.1 v := by
  refine ⟨⟨fun v => (sideScalar (expUnit (τ * w)) v : ℂ) • y.1 v, fun v =>
    ⟨VertexChart.smul_mem_zeros (y.2 v).1 _, fun z hz => ?_⟩⟩, fun v => rfl⟩
  rw [(graphModel Γ hd v).branch_smul _ (y.2 v).1] at hz
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
  have h1 := (y.2 v).2 b hb
  have h2 := (y'.2 v).2 ((sideScalar (expUnit w) v : ℂ) ^ d ! * b) (by
    rw [hy, (graphModel Γ hd v).branch_smul _ (y.2 v).1]
    exact Multiset.mem_map_of_mem _ hb)
  obtain ⟨c, hc⟩ := exists_norm_sideScalar v
  rw [norm_mul, norm_pow, hc] at h2 ⊢
  rw [Complex.re_ofReal_mul, mul_left_comm]
  rcases le_total 0 (c * w.re) with h0 | h0
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_nonneg _)
      (Real.exp_le_exp.2 (mul_le_of_le_one_left h0 τ.2.2)) _) (norm_nonneg _)) h2
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (Real.exp_nonneg _)
      (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos τ.2.1 h0)))) h1

/-- **The multiplicative group acts** on the stable maps of the points of the chart: by `s` on the
vectors at the vertices over `0`, by `s⁻¹` on those at the vertices over `∞`, and by `s ^ d !` on
the maps. -/
theorem IsChartMap.smul {y y' : GraphChart Γ hd} (h : IsChartMap y f) {s : ℂˣ}
    (hl : ∀ v, y'.1 (.inl v) = (s : ℂ) • y.1 (.inl v))
    (hr : ∀ v, y'.1 (.inr v) = (s : ℂ)⁻¹ • y.1 (.inr v)) :
    IsChartMap y' (dilation (s ^ d !) • f) := by
  have hy (v) : y'.1 v = (sideScalar s v : ℂ) • y.1 v := by
    rcases v with v | v
    · exact hl v
    · refine (hr v).trans (congrArg (· • y.1 (.inr v)) (Units.val_inv_eq_inv_val s).symm)
  obtain ⟨w, rfl⟩ : ∃ w, expUnit w = s := ⟨Complex.log s, Units.ext (Complex.exp_log s.ne_zero)⟩
  choose Y hY using GraphChart.exists_smul hy
  let p : unitInterval → Prop := fun τ => IsChartMap (Y τ) (dilation (expUnit (τ * w) ^ d !) • f)
  have hp : IsLocallyConstant p := by
    refine (IsLocallyConstant.iff_eventually_eq p).2 fun τ₀ => ?_
    obtain ⟨f₀, h₀⟩ := exists_isChartMap (Y τ₀)
    have h1 : Tendsto (fun τ : unitInterval => expUnit ((τ - τ₀) * w)) (𝓝 τ₀) (𝓝 1) := by
      have : Continuous fun τ : unitInterval => expUnit ((τ - τ₀) * w) :=
        continuous_expUnit.comp (by fun_prop)
      simpa [expUnit_zero] using this.tendsto τ₀
    filter_upwards [h1.eventually h₀.eventually_smul] with τ hτ
    have h3 : (τ : ℂ) * w = (τ - τ₀) * w + τ₀ * w := by ring
    have h2 := hτ (Y τ) fun v => by
      rw [hY, hY, h3, expUnit_add, sideScalar_mul, Units.val_mul, mul_smul]
    rw [eq_iff_iff]
    change IsChartMap _ _ ↔ IsChartMap _ _
    rw [h2.iff_toModuli_eq, h₀.iff_toModuli_eq, h3, expUnit_add, mul_pow, map_mul, mul_smul,
      ← StableMap.gl_smul_toModuli, ← StableMap.gl_smul_toModuli (dilation _) f₀,
      smul_left_cancel_iff]
  have h0 : p 0 := by
    have h2 : Y 0 = y := Subtype.ext (funext fun v => by
      rw [hY, Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, expUnit_zero, sideScalar_one,
        Units.val_one, one_smul])
    change IsChartMap _ _
    rwa [h2, Set.Icc.coe_zero, Complex.ofReal_zero, zero_mul, expUnit_zero, one_pow, map_one,
      one_smul]
  have h1 : p 1 := hp.apply_eq_of_preconnectedSpace 0 1 ▸ h0
  have h2 : Y 1 = y' := Subtype.ext (funext fun v => by
    rw [hY, hy, Set.Icc.coe_one, Complex.ofReal_one, one_mul])
  change IsChartMap _ _ at h1
  rwa [h2, Set.Icc.coe_one, Complex.ofReal_one, one_mul] at h1

end GromovWitten.FixedMaps
