/-
Differentials on the covers in a torus-fixed stable map, with poles at the nodes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverCohomology
import Canon.Lemmas.GromovWitten.FixedMaps.LinePoles

/-!
# Differentials with poles on covers of the sphere

A cover `z ↦ z ^ d` in a torus-fixed stable map meets the rest of the curve over `0` and `∞` only.
The differentials on it with values in a pulled back line bundle of degree `n`, and with simple
poles at most at these two points, are the combinations of the `z ^ i dz / z` for `0 ≤ i ≤ n`.

## Main results

* `GromovWitten.FixedMaps.exists_polynomial_of_polar_pair`: in terms of functions.
* `GromovWitten.FixedMaps.HasLinePoles.exists_polynomial`: every differential is a combination.
* `GromovWitten.FixedMaps.exists_hasLinePoles_pow`: the differentials `z ^ i dz / z`.
-/

open Filter Set Topology Polynomial RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

/-- The differentials `F dz` and `G dw`, for `w = 1 / z`, are the coefficients of one with values in
a line bundle of degree `l` on the sphere, with simple poles at most at `0` and `∞`.  Then `F dz` is
a polynomial of degree at most `l` times `dz / z`. -/
theorem exists_polynomial_of_polar_pair {l : ℤ} {F G : ℂ → ℂ}
    (hF : ∀ z ≠ 0, DifferentiableAt ℂ F z) (hG : ∀ z ≠ 0, DifferentiableAt ℂ G z) {r s : ℂ}
    (hr : Tendsto (fun z => z * F z) (𝓝[≠] 0) (𝓝 r))
    (hs : Tendsto (fun z => z * G z) (𝓝[≠] 0) (𝓝 s))
    (h : ∀ z ≠ 0, F z = -(z ^ (l - 2) * G z⁻¹)) :
    ∃ p : ℂ[X], (∀ z ≠ 0, F z = p.eval z / z) ∧ (∀ k : ℕ, l < k → p.coeff k = 0) ∧
      p.coeff 0 = r ∧ ∀ k : ℕ, k = l → p.coeff k = -s := by
  have hd {F : ℂ → ℂ} (hF : ∀ z ≠ 0, DifferentiableAt ℂ F z) {r : ℂ}
      (hr : Tendsto (fun z => z * F z) (𝓝[≠] 0) (𝓝 r)) :
      Differentiable ℂ (Function.update (fun z => z * F z) 0 r) := fun z => by
    have h1 (w : ℂ) (hw : w ≠ 0) :
        DifferentiableAt ℂ (Function.update (fun z => z * F z) 0 r) w :=
      (differentiableAt_id.mul (hF w hw)).congr_of_eventuallyEq
        ((eventually_ne_nhds hw).mono fun v hv => Function.update_of_ne hv ..)
    rcases eq_or_ne z 0 with rfl | hz
    · exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        (eventually_nhdsWithin_of_forall h1) (continuousAt_update_same.2 hr)).differentiableAt
    · exact h1 z hz
  have hF' := hd hF hr
  have hG' := hd hG hs
  set F' := Function.update (fun z => z * F z) 0 r
  set G' := Function.update (fun z => z * G z) 0 s
  have hFz {z : ℂ} (hz : z ≠ 0) : F' z = z * F z := Function.update_of_ne hz ..
  have hGz {z : ℂ} (hz : z ≠ 0) : G' z = z * G z := Function.update_of_ne hz ..
  have hFG : ∀ z ≠ 0, F' z = z ^ l * -G' z⁻¹ := fun z hz => by
    rw [hFz hz, hGz (inv_ne_zero hz), h z hz, zpow_sub₀ hz]
    field_simp
  obtain ⟨p, hp, hc⟩ := exists_polynomial_of_entire_pair hF' hG'.neg hFG
  refine ⟨p, fun z hz => ?_, hc, ?_, fun k hk => ?_⟩
  · rw [← hp, hFz hz, mul_div_cancel_left₀ _ hz]
  · rw [coeff_zero_eq_eval_zero, ← hp]
    exact Function.update_self ..
  · have hdeg : p.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun N hN => hc N (by omega)
    have h1 (w : ℂ) (hw : w ≠ 0) : (p.reflect k).eval w = -G' w := by
      have := invertibleOfNonzero (inv_ne_zero hw)
      have h2 := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ k p hdeg
      rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, ← hp, hFG _ (inv_ne_zero hw), inv_inv, ← hk,
        zpow_natCast, mul_comm] at h2
      exact mul_left_cancel₀ (pow_ne_zero k (inv_ne_zero hw)) h2
    have h2 : (p.reflect k).eval 0 = -G' 0 := by
      refine tendsto_nhds_unique (((p.reflect k).continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))) (((hG'.continuous.neg.tendsto 0).mono_left
          nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun w hw => (h1 w hw).symm))
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le k), Nat.sub_zero] at h2
    rw [h2]
    exact congrArg Neg.neg (Function.update_self ..)

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {d : ℕ} {l : ℤ}

/-- The coefficients of a differential in the two coordinates of the sphere. -/
private theorem apply_chartZero {θ : atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    (h : ∀ e e' : atlas ℂ (OnePoint ℂ), ∀ z ∈ (e'.1.symm.trans e.1).source,
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) {z : ℂ} (hz : z ≠ 0) :
    θ ⟨chartZero, chartZero_mem_atlas⟩ z =
      -(θ ⟨chartInfty, chartInfty_mem_atlas⟩ z⁻¹ * (z ^ 2)⁻¹) := by
  have hz' : z ∈ (chartZero.symm.trans chartInfty).source :=
    ⟨show z ∈ chartZero.target by rw [chartZero_target]; trivial,
      (mem_frameChart_source (b := true)).2 fun h => hz (OnePoint.coe_injective h)⟩
  have h1 := sphere_transition (.inr ⟨rfl, rfl⟩) hz'
  rw [h ⟨chartInfty, chartInfty_mem_atlas⟩ ⟨chartZero, chartZero_mem_atlas⟩ z hz', h1.2.1, h1.2.2,
    mul_neg]

/-- **The differentials on a cover with poles at the nodes** are the combinations of the
`z ^ i dz / z`. -/
theorem HasLinePoles.exists_polynomial (hd : d ≠ 0) {θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    {a : Bool → OnePoint ℂ → ℂ} (h : HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l θ
      {((0 : ℂ) : OnePoint ℂ), ∞} a) :
    ∃ p : ℂ[X], (∀ z ≠ 0, θ false ⟨chartZero, chartZero_mem_atlas⟩ z = p.eval z / z) ∧
      (∀ k : ℕ, l * d < k → p.coeff k = 0) ∧ p.coeff 0 = a false ((0 : ℂ) : OnePoint ℂ) ∧
        ∀ k : ℕ, k = l * d → p.coeff k = -a true ∞ := by
  have hc := (mdifferentiable_map_pow hd).continuous
  have hD (b : Bool) (e : atlas ℂ (OnePoint ℂ)) (ht : e.1.target = univ) (z : ℂ)
      (hz : e.1.symm z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ e.1.symm z ≠ ∞) :
      DifferentiableAt ℂ (θ b e) z := by
    refine (h.isForm b e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
      ((toFinite _).isClosed.union (isClosed_singleton.preimage hc)).isOpen_compl).mem_nhds
        ⟨ht ▸ trivial, ?_⟩)
    rintro ((h | h) | h)
    · exact hz.1 h
    · exact hz.2 h
    · replace h := (map_pow_eq_framePole_iff hd).1 h
      cases b
      exacts [hz.2 h, hz.1 h]
  refine exists_polynomial_of_polar_pair (G := θ true ⟨chartInfty, chartInfty_mem_atlas⟩)
    (fun z hz => hD _ _ chartZero_target z ?_) (fun z hz => hD _ _ chartInfty_target z ?_) ?_ ?_
    fun z hz => ?_
  · exact ⟨fun h => hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩
  · rw [chartInfty_symm_apply, sphereInv_coe_of_ne hz]
    exact ⟨fun h => inv_ne_zero hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩
  · have h1 := h.hasSimpleResidue false ((0 : ℂ) : OnePoint ℂ) (.inl rfl) fun h =>
      OnePoint.coe_ne_infty _ ((map_pow_eq_framePole_iff hd).1 h)
    have h2 : chartAt ℂ ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0 := chartZero_coe 0
    simp only [HasSimpleResidue, h2, sub_zero] at h1
    exact h1
  · have h1 := h.hasSimpleResidue true ∞ (.inr rfl) fun h =>
      OnePoint.infty_ne_coe _ ((map_pow_eq_framePole_iff hd).1 h)
    have h2 : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 := chartZero_coe 0
    simp only [HasSimpleResidue, h2, sub_zero] at h1
    exact h1
  · rw [h.eq_zpow_mul _ z (chartZero_target ▸ trivial) (z ^ d) (pow_ne_zero d hz) rfl,
      apply_chartZero (fun e e' => (h.isForm true e e').2.2) hz, zpow_sub₀ hz, mul_comm l, zpow_mul,
      zpow_natCast]
    simp only [zpow_ofNat]
    ring

/-- A differential on a cover with poles at the nodes is zero if its first coefficient is. -/
theorem HasLinePoles.eq_zero {θ : Bool → atlas ℂ (OnePoint ℂ) → ℂ → ℂ}
    {a : Bool → OnePoint ℂ → ℂ} (h : HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l θ
      {((0 : ℂ) : OnePoint ℂ), ∞} a)
    (h0 : ∀ z ≠ 0, θ false ⟨chartZero, chartZero_mem_atlas⟩ z = 0) : θ = 0 := by
  set e₀ : atlas ℂ (OnePoint ℂ) := ⟨chartZero, chartZero_mem_atlas⟩
  have h1 (b : Bool) (z : ℂ) (hz : z ≠ 0) : θ b e₀ z = 0 := by
    cases b
    · exact h0 z hz
    · have h2 := h.eq_zpow_mul e₀ z (chartZero_target ▸ trivial) (z ^ d) (pow_ne_zero d hz) rfl
      rw [h0 z hz, zero_eq_mul] at h2
      exact h2.resolve_left (zpow_ne_zero _ (pow_ne_zero d hz))
  funext b e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' ({((0 : ℂ) : OnePoint ℂ), ∞} ∪
      (OnePoint.map fun z : ℂ => z ^ d) ⁻¹' {framePole b})ᶜ
  · obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hz.2 (.inl (.inr h))
    have hx0 : x ≠ 0 := fun h => hz.2 (.inl (.inl (by rw [← hx, h])))
    have hT : (e.1.symm.trans e₀.1) z = x := (congrArg chartZero hx.symm).trans (chartZero_coe x)
    rw [(h.isForm b e₀ e).2.2 z ⟨hz.1, (mem_frameChart_source (b := false)).2
      fun h => hz.2 (.inl (.inr h))⟩, hT, h1 b x hx0, zero_mul]
    rfl
  · exact (h.isForm b e e).2.1 hz

/-- The differential `dz / z` on the sphere. -/
theorem exists_hasPoles_inv : ∃ (η : atlas ℂ (OnePoint ℂ) → ℂ → ℂ) (a : OnePoint ℂ → ℂ),
    HasPoles η {((0 : ℂ) : OnePoint ℂ), ∞} a ∧ a ((0 : ℂ) : OnePoint ℂ) = 1 ∧ a ∞ = -1 ∧
      ∀ z ≠ 0, η ⟨chartZero, chartZero_mem_atlas⟩ z = z⁻¹ := by
  classical
  obtain ⟨η, hη⟩ := exists_hasPoles_single_sub_single (X := OnePoint ℂ)
    (S := {((0 : ℂ) : OnePoint ℂ), ∞}) (toFinite _) (.inl rfl) (.inr rfl)
    (Subsingleton.elim _ _)
  have hD (e : atlas ℂ (OnePoint ℂ)) (ht : e.1.target = univ) (z : ℂ)
      (hz : e.1.symm z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ e.1.symm z ≠ ∞) : DifferentiableAt ℂ (η e) z :=
    (hη.isForm e e).1.differentiableAt ((e.1.isOpen_inter_preimage_symm
      (toFinite _).isClosed.isOpen_compl).mem_nhds ⟨ht ▸ trivial, not_or.2 hz⟩)
  have hR (x : OnePoint ℂ) (hx : x ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :=
    hη.hasSimpleResidue x hx
  have h0 : chartAt ℂ ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0 := chartZero_coe 0
  have h1 : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 := chartZero_coe 0
  have hR0 := hR _ (.inl rfl)
  have hR1 := hR _ (.inr rfl)
  simp only [HasSimpleResidue, h0, h1, sub_zero] at hR0 hR1
  obtain ⟨p, hp, hc, hp0, -⟩ := exists_polynomial_of_polar_pair (l := 0)
    (F := η ⟨chartZero, chartZero_mem_atlas⟩) (G := η ⟨chartInfty, chartInfty_mem_atlas⟩)
    (fun z hz => hD _ chartZero_target z
      ⟨fun h => hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩)
    (fun z hz => hD _ chartInfty_target z (by
      rw [chartInfty_symm_apply, sphereInv_coe_of_ne hz]
      exact ⟨fun h => inv_ne_zero hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty _⟩))
    hR0 hR1 fun z hz => by
      rw [apply_chartZero (fun e e' => (hη.isForm e e').2.2) hz]
      simp only [zero_sub, zpow_neg, zpow_ofNat]
      ring
  refine ⟨η, _, hη, by simp, by simp, fun z hz => ?_⟩
  have hp1 : p = C 1 := by
    ext k
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [hp0, coeff_C_zero]
      simp
    · rw [hc k (by exact_mod_cast hk), coeff_C_of_ne_zero hk.ne']
  rw [hp z hz, hp1, eval_C, one_div]

/-- **The differentials `z ^ i dz / z` on a cover**, for `0 ≤ i ≤ l d`. -/
theorem exists_hasLinePoles_pow (hd : d ≠ 0) {i j : ℕ} (h : (i + j : ℤ) = l * d) :
    ∃ θ a, HasLinePoles (OnePoint.map fun z : ℂ => z ^ d) l θ {((0 : ℂ) : OnePoint ℂ), ∞} a ∧
      ∀ z ≠ 0, θ false ⟨chartZero, chartZero_mem_atlas⟩ z = z ^ i / z := by
  obtain ⟨η, a, hη, -, -, hz⟩ := exists_hasPoles_inv
  have h0 (x : OnePoint ℂ) (hx : x ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
      (OnePoint.map fun z : ℂ => z ^ d) x = ((0 : ℂ) : OnePoint ℂ) ∨
        (OnePoint.map fun z : ℂ => z ^ d) x = ∞ :=
    hx.imp (map_pow_eq_framePole_iff (b := true) hd).2 (map_pow_eq_framePole_iff (b := false) hd).2
  obtain ⟨θ, hθ, hv⟩ := exists_hasLinePoles_mul (mdifferentiable_map_pow hd).continuous (toFinite _)
    subset_rfl h0 (monomialSection_mem hd h) hη fun b x hx => absurd hx.1 hx.2
  refine ⟨θ, _, hθ, fun z hz0 => ?_⟩
  rw [hv false ⟨chartZero, chartZero_mem_atlas⟩ z (chartZero_target ▸ trivial) (not_or.2
    ⟨fun h => hz0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩) (OnePoint.coe_ne_infty _),
    hz z hz0, div_eq_mul_inv]
  exact congrArg (· * z⁻¹) (monomialSection_coe i j z)

end GromovWitten.FixedMaps
