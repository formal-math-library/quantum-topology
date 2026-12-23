/-
The model deformation of a cusp covers a deleted tube about a geodesic.
-/
import Canon.Lemmas.Hyperbolic.CuspDeformation

/-!
# The model deformation of a cusp as a covering of a deleted tube

For `w ≠ 0` the developing map `Hyperbolic.cuspDev w` of the model deformation of a cusp wraps
the upper half-space around the vertical geodesic over `-1 / w`. The image `(Z, T)` of a point of
height `t` satisfies `T = |w Z + 1| t`, so its distance `ρ` from this geodesic, with
`sinh ρ = |Z + 1 / w| / T = 1 / (|w| t)`, depends on `t` alone: horoballs about the point at
infinity go to deleted tubes about the geodesic.

* `Hyperbolic.isCoveringMapOn_prodMap_cexp`: `(η, σ) ↦ (exp η, σ)` is a covering map of the
  complement of the line `{0} × ℝ` in `ℂ × ℝ`.
* `Hyperbolic.cuspDev_t_eq`, `Hyperbolic.norm_mul_norm_cuspDev_z_add_mul_t`: the height of the
  image.
* `Hyperbolic.image_cuspDev_setOf_lt_t`: the image of the horoball `{t > c}` is the deleted tube
  `{(Z, T) | w Z + 1 ≠ 0, |w Z + 1| c < T}`.
* `Hyperbolic.isCoveringMapOn_domRestrict_cuspDev`,
  `Hyperbolic.isCoveringMapOn_domRestrict_cuspDev_image`: restricted to the horoball, `cuspDev w`
  is a covering map of this deleted tube.
-/

open Complex ComplexConjugate Matrix Topology

noncomputable section

namespace Hyperbolic

/-! ### The exponential in one factor -/

/-- The map `(η, σ) ↦ (exp η, σ)` of `ℂ × ℝ` is a covering map over the complement of the line
`{0} × ℝ`. -/
theorem isCoveringMapOn_prodMap_cexp :
    IsCoveringMapOn (fun q : ℂ × ℝ => (Complex.exp q.1, q.2)) {q : ℂ × ℝ | q.1 ≠ 0} := by
  have hopen : IsOpen {q : ℂ × ℝ | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  refine IsCoveringMapOn.of_isCoveringMap_subtype hopen (fun q => Complex.exp_ne_zero q.1) ?_
  refine (Topology.IsQuotientMap.isAddQuotientCoveringMap_of_addSubgroup ?_
    (AddSubgroup.zmultiples ((2 * Real.pi * I, 0) : ℂ × ℝ))
    ⟨NormedSpace.discreteTopology_zmultiples _⟩ ?_).isCoveringMap
  · refine IsOpenMap.isQuotientMap ?_ (by fun_prop) ?_
    · exact (hopen.isOpenEmbedding_subtypeVal).isOpenMap_iff.mpr
        (isOpenMap_exp.prodMap IsOpenMap.id)
    · rintro ⟨⟨ξ, σ⟩, hξ⟩
      exact ⟨(Complex.log ξ, σ), Subtype.ext (Prod.ext (Complex.exp_log hξ) rfl)⟩
  · intro e₁ e₂
    rw [Subtype.ext_iff, Prod.ext_iff, AddSubgroup.mem_zmultiples_iff]
    show Complex.exp e₁.1 = Complex.exp e₂.1 ∧ e₁.2 = e₂.2 ↔ _
    rw [Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨⟨n, hn⟩, h2⟩
      refine ⟨-n, Prod.ext ?_ ?_⟩
      · simp [hn]
      · simp [h2]
    · rintro ⟨n, hn⟩
      have h1 := congrArg Prod.fst hn
      have h2 := congrArg Prod.snd hn
      simp at h1 h2
      refine ⟨⟨-n, ?_⟩, ?_⟩
      · push_cast
        linear_combination h1
      · linarith

/-- The map `cuspDev w`, for `w ≠ 0`, in the coordinates `(z, t)`, extended to `ℂ × ℝ`: the
point `(z, t)` is sent to `(Z, s)` with `w Z + 1 = exp (w z) / √(1 + |w|² t²)` and
`s = |w Z + 1| t`. -/
def cuspDevCoords (w : ℂ) (hw : w ≠ 0) (q : ℂ × ℝ) : ℂ × ℝ :=
  cuspAffine w hw ((fun q : ℂ × ℝ => (Complex.exp q.1, q.2))
    (cuspScale (cuspShear (cuspLinear w hw q))))

/-- The height of the image is the height times `|w Z + 1|`. -/
theorem cuspDevCoords_snd {w : ℂ} (hw : w ≠ 0) (q : ℂ × ℝ) :
    (cuspDevCoords w hw q).2 = ‖w * (cuspDevCoords w hw q).1 + 1‖ * q.2 := by
  have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  show Real.exp (w * q.1 - (Real.log (1 + (‖w‖ * q.2) ^ 2) / 2 : ℝ)).re * (‖w‖ * q.2) / ‖w‖ =
    ‖w * ((Complex.exp (w * q.1 - (Real.log (1 + (‖w‖ * q.2) ^ 2) / 2 : ℝ)) - 1) / w) + 1‖ * q.2
  rw [mul_div_cancel₀ _ hw, sub_add_cancel, Complex.norm_exp]
  field_simp

/-- In coordinates the model deformation is a covering map over the complement of the vertical
line over `-1 / w`. -/
theorem isCoveringMapOn_cuspDevCoords {w : ℂ} (hw : w ≠ 0) :
    IsCoveringMapOn (cuspDevCoords w hw) {q : ℂ × ℝ | w * q.1 + 1 ≠ 0} :=
  (isCoveringMapOn_prodMap_cexp.comp_homeomorph
    ((cuspLinear w hw).trans (cuspShear.trans cuspScale))).homeomorph_comp (cuspAffine w hw)

/-! ### The image of a horoball and the covering -/

/-- The height of `cuspDev w p` is the height of `p` times `|w Z + 1|`, where `Z` is the complex
coordinate of `cuspDev w p`. -/
theorem cuspDev_t_eq (w : ℂ) (p : UpperHalfSpace) :
    (cuspDev w p).t = ‖w * (cuspDev w p).z + 1‖ * p.t := by
  have hr : 0 < √(1 + ‖w‖ ^ 2 * p.t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [mul_cuspDev_z_add_one, cuspDev_t, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  ring

/-- `w Z + 1` does not vanish at the complex coordinate `Z` of a point of the image of
`cuspDev w`. -/
theorem mul_cuspDev_z_add_one_ne (w : ℂ) (p : UpperHalfSpace) : w * (cuspDev w p).z + 1 ≠ 0 := by
  have hr : 0 < √(1 + ‖w‖ ^ 2 * p.t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [mul_cuspDev_z_add_one]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 hr.ne')

/-- The height of `cuspDev w p`, for `w ≠ 0`, in terms of the distance of its complex coordinate
`Z` from `-1 / w`: it is `|w| |Z + 1 / w|` times the height of `p`. -/
theorem norm_mul_norm_cuspDev_z_add_mul_t {w : ℂ} (hw : w ≠ 0) (p : UpperHalfSpace) :
    ‖w‖ * ‖(cuspDev w p).z + 1 / w‖ * p.t = (cuspDev w p).t := by
  rw [cuspDev_t_eq, ← norm_mul, mul_add, mul_one_div_cancel hw]

/-- The model deformation with parameter `w ≠ 0` maps the horoball `{t > c}` onto the deleted
tube `{(Z, T) | 0 < |Z + 1 / w| < T / (|w| c)}` about the vertical line over `-1 / w`, here
written as `w Z + 1 ≠ 0` and `|w Z + 1| c < T`. -/
theorem image_cuspDev_setOf_lt_t {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    cuspDev w '' {p : UpperHalfSpace | c < p.t} =
      {q : UpperHalfSpace | w * q.z + 1 ≠ 0 ∧ ‖w * q.z + 1‖ * c < q.t} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨mul_cuspDev_z_add_one_ne w p, ?_⟩
    rw [cuspDev_t_eq]
    exact mul_lt_mul_of_pos_left hp (norm_pos_iff.2 (mul_cuspDev_z_add_one_ne w p))
  · rintro ⟨h0, h1⟩
    have hn : 0 < ‖w * q.z + 1‖ := norm_pos_iff.2 h0
    have ht : 0 < q.t / ‖w * q.z + 1‖ := div_pos q.t_pos hn
    set r : ℝ := √(1 + ‖w‖ ^ 2 * (q.t / ‖w * q.z + 1‖) ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hrξ : (r : ℂ) * (w * q.z + 1) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') h0
    refine ⟨UpperHalfSpace.mk (Complex.log ((r : ℂ) * (w * q.z + 1)) / w)
      (q.t / ‖w * q.z + 1‖) ht, ?_, ?_⟩
    · show c < (UpperHalfSpace.mk _ _ ht).t
      rw [UpperHalfSpace.mk_t, lt_div_iff₀ hn, mul_comm]
      exact h1
    · have hz : w * (cuspDev w (UpperHalfSpace.mk (Complex.log ((r : ℂ) * (w * q.z + 1)) / w)
          (q.t / ‖w * q.z + 1‖) ht)).z + 1 = w * q.z + 1 := by
        rw [mul_cuspDev_z_add_one, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t,
          mul_div_cancel₀ _ hw, Complex.exp_log hrξ, ← hr, mul_div_cancel_left₀ _
            (Complex.ofReal_ne_zero.2 hr0.ne')]
      refine UpperHalfSpace.ext ?_ ?_
      · exact mul_left_cancel₀ hw (add_right_cancel hz)
      · rw [cuspDev_t_eq, hz, UpperHalfSpace.mk_t, mul_div_cancel₀ _ hn.ne']

/-- The model deformation with parameter `w ≠ 0`, restricted to the horoball `{t > c}`, is a
covering map of the deleted tube `{(Z, T) | w Z + 1 ≠ 0, |w Z + 1| c < T}` about the vertical line
over `-1 / w`. -/
theorem isCoveringMapOn_domRestrict_cuspDev {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    IsCoveringMapOn ({p : UpperHalfSpace | c < p.t}.domRestrict (cuspDev w))
      {q : UpperHalfSpace | w * q.z + 1 ≠ 0 ∧ ‖w * q.z + 1‖ * c < q.t} := by
  set N : Set UpperHalfSpace := {p : UpperHalfSpace | c < p.t} with hN
  set T : Set UpperHalfSpace := {q : UpperHalfSpace | w * q.z + 1 ≠ 0 ∧ ‖w * q.z + 1‖ * c < q.t}
    with hT
  have hz : Continuous fun q : UpperHalfSpace => q.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun q : UpperHalfSpace => q.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hTopen : IsOpen T := by
    refine IsOpen.inter (isOpen_ne_fun (by fun_prop) continuous_const) (isOpen_lt (by fun_prop) ht)
  have hmaps : ∀ x : N, cuspDev w x ∈ T := fun x =>
    (image_cuspDev_setOf_lt_t hw c).subset ⟨x, x.2, rfl⟩
  refine IsCoveringMapOn.of_isCoveringMap_subtype hTopen hmaps ?_
  have e : IsEmbedding UpperHalfSpace.coords := UpperHalfSpace.isOpenEmbedding_coords.isEmbedding
  have hsub : UpperHalfSpace.coords '' T ⊆ {q : ℂ × ℝ | w * q.1 + 1 ≠ 0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1
  have hpre : cuspDevCoords w hw ⁻¹' (UpperHalfSpace.coords '' T) = UpperHalfSpace.coords '' N := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      have h2 : (cuspDevCoords w hw q).2 = p.t := (congrArg Prod.snd hpq).symm
      have h1 : (cuspDevCoords w hw q).1 = p.z := (congrArg Prod.fst hpq).symm
      have hs := cuspDevCoords_snd hw q
      rw [h1, h2] at hs
      have hn : 0 < ‖w * p.z + 1‖ := norm_pos_iff.2 hp.1
      have hq2 : 0 < q.2 := by
        have := p.t_pos
        rw [hs] at this
        exact (mul_pos_iff_of_pos_left hn).1 this
      refine ⟨⟨q, hq2⟩, ?_, rfl⟩
      show c < q.2
      have := hp.2
      rw [hs] at this
      exact lt_of_mul_lt_mul_left this hn.le
    · rintro ⟨p, hp, rfl⟩
      exact ⟨cuspDev w p, hmaps ⟨p, hp⟩, coords_cuspDev hw p⟩
  have hcov : IsCoveringMap ((UpperHalfSpace.coords '' T).restrictPreimage (cuspDevCoords w hw)) :=
    ((isCoveringMapOn_cuspDevCoords hw).mono hsub).isCoveringMap_restrictPreimage
  refine (IsCoveringMap.homeomorph_comp_iff (e.homeomorphImage T)).1 ?_
  have h := hcov.comp_homeomorph ((e.homeomorphImage N).trans (Homeomorph.setCongr hpre.symm))
  convert h using 1
  funext x
  exact Subtype.ext (coords_cuspDev hw x)

/-- The model deformation with parameter `w ≠ 0`, restricted to the horoball `{t > c}`, is a
covering map of its image. -/
theorem isCoveringMapOn_domRestrict_cuspDev_image {w : ℂ} (hw : w ≠ 0) (c : ℝ) :
    IsCoveringMapOn ({p : UpperHalfSpace | c < p.t}.domRestrict (cuspDev w))
      (cuspDev w '' {p : UpperHalfSpace | c < p.t}) := by
  rw [image_cuspDev_setOf_lt_t hw c]
  exact isCoveringMapOn_domRestrict_cuspDev hw c

end Hyperbolic
