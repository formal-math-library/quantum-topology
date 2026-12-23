/-
Maps that stretch the flat structures of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.HalfTranslation.Ends
import Canon.Lemmas.Links2.Proofs.FlatCover.Structure

/-!
# Stretch maps of flat covers

In the proofs a stretch map carries natural parameters to stretched natural parameters, and it
normalises the group that acts on the covering. Officially it is a stretch in the natural charts
and permutes the cone points.

## Main results

* `Published2.Links.FlatCover.image_singular`: carrying natural parameters to stretched ones is
  enough to permute the cone points.
* `Published2.Links.FlatCover.isStretch_iff`: the two notions agree for every factor but zero.
-/

open Complex Filter Set Topology
open Published2.HalfTranslation Published2.Links.HalfTranslation
open scoped Real

namespace Published2.Links.FlatCover

/-- The map of the plane that stretches the real part by `c` and the imaginary part by `1 / c`. -/
noncomputable def stretch (c : ℝ) (z : ℂ) : ℂ := ⟨c * z.re, z.im / c⟩

/-- A stretch of the plane is linear over the reals. -/
theorem stretch_affine (c : ℝ) (σ : ℤˣ) (z b : ℂ) :
    stretch c (((σ : ℤ) : ℂ) * z + b) = ((σ : ℤ) : ℂ) * stretch c z + stretch c b := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> refine Complex.ext ?_ ?_ <;>
    simp [stretch] <;> ring

/-- A stretch of the plane is continuous. -/
theorem continuous_stretch (c : ℝ) : Continuous (stretch c) := by
  have h : stretch c = fun z : ℂ => ((c * z.re : ℝ) : ℂ) + ((z.im / c : ℝ) : ℂ) * I := by
    ext z
    refine Complex.ext ?_ ?_ <;> simp [stretch]
  rw [h]
  fun_prop

/-- Stretches of the plane by inverse factors are inverse to each other. -/
theorem stretch_stretch {c : ℝ} (hc : c ≠ 0) (z : ℂ) : stretch c⁻¹ (stretch c z) = z := by
  refine Complex.ext ?_ ?_ <;> simp [stretch, hc]

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {D : Surface.FlatCover G X}
  {Φ : X ≃ₜ X} {c : ℝ}

/-- A map that carries natural parameters to stretched natural parameters is a stretch in the
natural charts. -/
theorem exists_eventually_eq (hc : c ≠ 0) (h : ∀ f U, Surface.IsNatural D.charts f U →
      Surface.IsNatural D.charts (fun z => Φ (f (stretch c⁻¹ z))) (stretch c '' U))
    {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (he' : e' ∈ D.charts) {x : X}
    (hx : x ∈ e.source) (hx' : Φ x ∈ e'.source) :
    ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ w in 𝓝 x, e' (Φ w) = ((σ : ℤ) : ℂ) * stretch c (e w) + b := by
  obtain ⟨σ, b, hev⟩ := D.exists_reading (h _ _ (D.isNatural_symm he))
    (mem_image_of_mem _ (e.map_source hx)) he' (by rwa [stretch_stretch hc, e.left_inv hx])
  refine ⟨σ, b, ?_⟩
  have ht : Tendsto (fun w => stretch c (e w)) (𝓝 x) (𝓝[stretch c '' e.target] stretch c (e x)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_stretch c).tendsto _).comp (e.continuousAt hx),
      mem_of_superset (e.open_source.mem_nhds hx) fun w hw =>
        mem_image_of_mem _ (e.map_source hw)⟩
  filter_upwards [ht.eventually hev, e.open_source.mem_nhds hx] with w hw hws
  rw [← hw.2, stretch_stretch hc, e.left_inv hws]

/-- A map of a left half plane that is `± exp`, stretched and translated, near every point has the
period `2 π i`. -/
theorem apply_add_two_pi (hc : c ≠ 0) {F : ℂ → ℂ} {R : ℝ} (h : ∀ ζ, ζ.re < R →
      ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ ζ' in 𝓝 ζ, F ζ' = ((σ : ℤ) : ℂ) * stretch c (exp ζ') + b)
    {ζ : ℂ} (hζ : ζ.re < R) : F (ζ + 2 * π * I) = F ζ := by
  let U : ℤˣ × ℂ → Set ℂ := fun i =>
    {ζ | ∀ᶠ ζ' in 𝓝 ζ, F ζ' = ((i.1 : ℤ) : ℂ) * stretch c (exp ζ') + i.2}
  -- the sign and the constant are determined near every point
  have hU : ∀ i j ζ₀, ζ₀ ∈ U i → ζ₀ ∈ U j → i = j := fun i j ζ₀ h1 h2 => by
    have hlim : Tendsto (fun t : ℝ => ζ₀ + t) (𝓝[>] 0) (𝓝 ζ₀) :=
      (Continuous.tendsto' (by fun_prop) 0 ζ₀ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨e1, e2⟩, ht⟩ := ((hlim.eventually (h1.and h2)).and self_mem_nhdsWithin).exists
    have hr : stretch c (exp (ζ₀ + t)) = (Real.exp t : ℂ) * stretch c (exp ζ₀) := by
      rw [exp_add, ← ofReal_exp]
      refine Complex.ext ?_ ?_ <;> simp [stretch] <;> ring
    have h0 : stretch c (exp ζ₀) ≠ 0 := fun h0 => exp_ne_zero ζ₀ (by
      rw [← stretch_stretch hc (exp ζ₀), h0]
      simp [stretch, Complex.ext_iff])
    have ht1 : (Real.exp t : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero, Ne, ofReal_eq_one, Real.exp_eq_one_iff]
      exact ne_of_gt ht
    have e3 := h1.self_of_nhds
    have e4 := h2.self_of_nhds
    rw [e1, hr] at e2
    rw [e3] at e4
    have hσ : ((i.1 : ℤ) : ℂ) = ((j.1 : ℤ) : ℂ) := by
      refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right (mul_ne_zero ht1 h0))
      linear_combination e2 - e4
    refine Prod.ext (Units.ext (by exact_mod_cast hσ)) ?_
    rw [hσ] at e4
    exact add_left_cancel e4
  obtain ⟨i, hi⟩ := exists_subset_of_isPreconnected (U := U)
    (convex_halfSpace_re_lt R).isPreconnected ⟨ζ, hζ⟩ (fun i => isOpen_setOfPred_eventually_nhds)
    (fun i j ⟨ζ₀, h1, h2⟩ => congrArg U (hU i j ζ₀ h1 h2)) fun ζ hζ =>
      let ⟨σ, b, hb⟩ := h ζ hζ; mem_iUnion.2 ⟨(σ, b), hb⟩
  have h1 := (hi hζ).self_of_nhds
  have h2 := (hi (show (ζ + 2 * π * I).re < R by simpa using hζ)).self_of_nhds
  rw [h1, h2, exp_periodic]

/-- A map that carries natural parameters to stretched natural parameters permutes the cone points:
around a regular point the angle is `2 π`, and around a cone point it is larger. -/
theorem image_singular (hc : c ≠ 0) (h : ∀ f U, Surface.IsNatural D.charts f U →
      Surface.IsNatural D.charts (fun z => Φ (f (stretch c⁻¹ z))) (stretch c '' U)) :
    Φ '' singular D = singular D := by
  have hreg : ∀ x ∉ singular D, Φ x ∉ singular D := fun x hx => by
    obtain ⟨e, he, hxe⟩ := D.exists_chart x fun q hq => hx ⟨q, hq⟩
    obtain ⟨e', he', -, -, hs, -⟩ :=
      h _ _ (D.isNatural_symm he) _ (mem_image_of_mem _ (e.map_source hxe))
    simp only [stretch_stretch hc, e.left_inv hxe] at hs
    exact notMem_singular he' hs
  refine Subset.antisymm ?_ fun y hy =>
    ⟨Φ.symm y, by_contra fun h => hreg _ h (by simpa using hy), Φ.apply_symm_apply y⟩
  rintro _ ⟨x, ⟨q, hq⟩, rfl⟩
  by_contra hx
  obtain ⟨e', he', hxe'⟩ := D.exists_chart (Φ x) fun q hq => hx ⟨q, hq⟩
  obtain ⟨R, hR, hsrc⟩ : ∃ R ≤ Real.log D.radius, ∀ ζ : ℂ, ζ.re < R →
      Φ (polar D q ζ) ∈ e'.source := by
    obtain ⟨t, ht, hsub⟩ := ((Φ.continuous.tendsto x).comp
      ((map_polar hq).le.trans nhdsWithin_le_nhds)) (e'.open_source.mem_nhds hxe')
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 ht
    exact ⟨min b (Real.log D.radius), min_le_right _ _, fun ζ hζ =>
      hsub (hb _ (hζ.le.trans (min_le_left _ _)))⟩
  have hF : ∀ ζ : ℂ, ζ.re < R → ∃ (σ : ℤˣ) (b : ℂ), ∀ᶠ ζ' in 𝓝 ζ,
      e' (Φ (polar D q ζ')) = ((σ : ℤ) : ℂ) * stretch c (exp ζ') + b := fun ζ hζ => by
    obtain ⟨e, he, σ, b, hev⟩ := isPolar D q ζ (hζ.trans_le hR)
    obtain ⟨τ, d, hτ⟩ := exists_eventually_eq hc h he he' hev.self_of_nhds.1 (hsrc ζ hζ)
    rw [← (isPolar D q).map_nhds (hζ.trans_le hR), eventually_map] at hτ
    refine ⟨τ * σ, ((τ : ℤ) : ℂ) * stretch c b + d, ?_⟩
    filter_upwards [hτ, hev] with ζ' h1 h2
    rw [h1, h2.2, stretch_affine]
    push_cast
    ring
  have h0 : ((R - 1 : ℝ) : ℂ).re < R := by simp
  have h1 : (((R - 1 : ℝ) : ℂ) + 2 * π * I).re < R := by simp
  obtain ⟨-, m, hm⟩ := (polar_eq_iff (h0.trans_le hR) (h1.trans_le hR)).1
    (Φ.injective (e'.injOn (hsrc _ h0) (hsrc _ h1) (apply_add_two_pi hc hF h0).symm))
  have h4 : (m * D.period q : ℂ) = 4 := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have := add_left_cancel hm
    field_simp at this
    linear_combination -this
  have h4' : m * D.period q = 4 := by exact_mod_cast h4
  have h6 := D.six_le_period q fun h => by simp [(D.period_eq_zero_iff q).1 h] at hq
  have h6' : (6 : ℤ) ≤ D.period q := by exact_mod_cast h6
  rcases le_or_gt m 0 with hm0 | hm0 <;> nlinarith

/-- **Stretch maps agree**: for `c ≠ 0` the homeomorphism `Φ` stretches a flat cover by `c` in the
sense of the proofs, with the automorphism `θ` of the group, exactly when it stretches the
half-translation structure by `c` and normalises the group action by `θ`. -/
theorem isStretch_iff [T2Space X] (hc : c ≠ 0) {θ : G ≃* G} : D.IsStretch Φ θ c ↔
    (toFlatStructure D).IsStretch Φ c ∧ ∀ (γ : G) x, Φ (γ • x) = θ γ • Φ x := by
  have hA : ∀ z : ℂ, (⟨z.re / c, z.im * c⟩ : ℂ) = stretch c⁻¹ z := fun z =>
    Complex.ext (by simp [stretch, div_eq_inv_mul]) (by simp [stretch])
  have hA' : ∀ z : ℂ, (⟨c * z.re, c⁻¹ * z.im⟩ : ℂ) = stretch c z := fun z => by
    simp [stretch, div_eq_inv_mul]
  rw [and_comm, Surface.FlatCover.IsStretch]
  refine and_congr_right fun _ => ?_
  simp only [hA, FlatStructure.IsStretch, hA']
  refine ⟨fun h => ⟨image_singular hc h, fun e he e' he' x hx hx' =>
    exists_eventually_eq hc h he he' hx hx'⟩, ?_⟩
  rintro ⟨hs, h⟩ f U hf _ ⟨z, hz, rfl⟩
  obtain ⟨e, he, σ, b, hx, hev⟩ := hf z hz
  have hreg : Φ (f z) ∉ singular D := fun h' => by
    rw [← show Φ '' singular D = singular D from hs] at h'
    exact notMem_singular he hx (Φ.injective.mem_set_image.1 h')
  obtain ⟨e', he', hx'⟩ := D.exists_chart (Φ (f z)) fun q hq => hreg ⟨q, hq⟩
  obtain ⟨τ, d, hτ⟩ := h e he e' he' (f z) hx hx'
  have ht : Tendsto (stretch c⁻¹) (𝓝[stretch c '' U] (stretch c z)) (𝓝[U] z) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_stretch c⁻¹).tendsto' _ _ (stretch_stretch hc z)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall (by
          rintro _ ⟨u, hu, rfl⟩
          rwa [stretch_stretch hc])⟩
  have hft := (hf.continuousWithinAt hz).tendsto.comp ht
  refine ⟨e', he', τ * σ, ((τ : ℤ) : ℂ) * stretch c b + d, ?_, ?_⟩
  · change Φ (f (stretch c⁻¹ (stretch c z))) ∈ e'.source
    rwa [stretch_stretch hc]
  filter_upwards [ht.eventually hev, hft.eventually hτ, hft.eventually
    ((e'.open_source.preimage Φ.continuous).mem_nhds hx')] with v h1 h2 h3
  refine ⟨h3, ?_⟩
  have hv : stretch c (stretch c⁻¹ v) = v := by
    simpa using stretch_stretch (inv_ne_zero hc) v
  rw [Function.comp_apply, h1.2, stretch_affine, hv] at h2
  rw [h2]
  push_cast
  ring

end Published2.Links.FlatCover
