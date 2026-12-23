/-
Charts in which given polar coordinates around a point become those of the plane.
-/
import Canon.Published2.HalfTranslation.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Charts from polar coordinates

Two parametrisations with the same fibres, both of which are open and fill out a punctured
neighbourhood, differ by a homeomorphism. Hence polar coordinates with the full angle `p π` around
a point `y` become those of a chart `h` around `y`, with `h ^ p` the square of the coordinate
`exp ζ` of the flat cone. So the natural charts have `p` prongs at `y`.

## Main results

* `Published2.Links.HalfTranslation.exists_chart_of_fibres`: the homeomorphism.
* `Published2.Links.HalfTranslation.hasProngs_of_isPolar`: the prongs.
-/

open Complex Filter Set Topology
open scoped Real

namespace Published2.Links.HalfTranslation

section Fibres

variable {Z Y W : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace W]
  {P : Z → Y} {Q : Z → W} {Ω : Set Z} {l : Filter Z} {y : Y} {w : W}

/-- A map `f` with `f ∘ P = Q` is continuous where `P` is open and `Q` is continuous. -/
theorem continuousOn_of_comp_eq (hΩ : IsOpen Ω) (hl : Ω ∈ l) (hP : ∀ z ∈ Ω, map P (𝓝 z) = 𝓝 (P z))
    (hQ : ∀ z ∈ Ω, map Q (𝓝 z) = 𝓝 (Q z)) (hPl : map P l = 𝓝[≠] y) (hQl : map Q l = 𝓝[≠] w)
    {f : Y → W} (hf : ∀ z ∈ Ω, f (P z) = Q z) (hy : f y = w) :
    ContinuousOn f (insert y (P '' Ω)) := by
  rintro _ (rfl | ⟨z, hz, rfl⟩) <;> refine ContinuousAt.continuousWithinAt ?_
  · rw [continuousAt_iff_punctured_nhds, hy, ← hPl, tendsto_map'_iff]
    refine Tendsto.congr' ?_ (hQl.le.trans nhdsWithin_le_nhds)
    filter_upwards [hl] with z hz using (hf z hz).symm
  · rw [ContinuousAt, ← hP z hz, tendsto_map'_iff, hf z hz]
    refine Tendsto.congr' ?_ (hQ z hz).le
    filter_upwards [hΩ.mem_nhds hz] with z' hz' using (hf z' hz').symm

/-- An open parametrisation of a punctured neighbourhood has an open image, the centre included. -/
theorem isOpen_insert_image (hΩ : IsOpen Ω) (hl : Ω ∈ l) (hP : ∀ z ∈ Ω, map P (𝓝 z) = 𝓝 (P z))
    (hPl : map P l = 𝓝[≠] y) : IsOpen (insert y (P '' Ω)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ (rfl | ⟨z, hz, rfl⟩)
  · exact insert_mem_nhds_iff.2 (hPl ▸ image_mem_map hl)
  · exact mem_of_superset (hP z hz ▸ image_mem_map (hΩ.mem_nhds hz)) (subset_insert _ _)

/-- **Parametrisations with the same fibres.** If the maps `P` and `Q` on `Ω` are open, take equal
values at the same pairs of points, and fill out punctured neighbourhoods of `y` and of `w`, then a
homeomorphism `h` between neighbourhoods of `y` and `w` has `h ∘ P = Q`. -/
theorem exists_chart_of_fibres (hΩ : IsOpen Ω) (hl : Ω ∈ l)
    (hP : ∀ z ∈ Ω, map P (𝓝 z) = 𝓝 (P z)) (hQ : ∀ z ∈ Ω, map Q (𝓝 z) = 𝓝 (Q z))
    (hPl : map P l = 𝓝[≠] y) (hQl : map Q l = 𝓝[≠] w)
    (hPy : ∀ z ∈ Ω, P z ≠ y) (hQw : ∀ z ∈ Ω, Q z ≠ w)
    (hPQ : ∀ z ∈ Ω, ∀ z' ∈ Ω, P z = P z' ↔ Q z = Q z') :
    ∃ h : OpenPartialHomeomorph Y W, h.source = insert y (P '' Ω) ∧ h y = w ∧
      ∀ z ∈ Ω, h (P z) = Q z := by
  classical
  let f : Y → W := fun x => if h : ∃ z ∈ Ω, P z = x then Q h.choose else w
  let g : W → Y := fun x => if h : ∃ z ∈ Ω, Q z = x then P h.choose else y
  have hf : ∀ z ∈ Ω, f (P z) = Q z := fun z hz => by
    have h : ∃ z' ∈ Ω, P z' = P z := ⟨z, hz, rfl⟩
    simp only [f, dif_pos h]
    exact (hPQ _ h.choose_spec.1 z hz).1 h.choose_spec.2
  have hg : ∀ z ∈ Ω, g (Q z) = P z := fun z hz => by
    have h : ∃ z' ∈ Ω, Q z' = Q z := ⟨z, hz, rfl⟩
    simp only [g, dif_pos h]
    exact (hPQ _ h.choose_spec.1 z hz).2 h.choose_spec.2
  have hfy : f y = w := dif_neg fun ⟨z, hz, h⟩ => hPy z hz h
  have hgw : g w = y := dif_neg fun ⟨z, hz, h⟩ => hQw z hz h
  exact ⟨{
    toFun := f
    invFun := g
    source := insert y (P '' Ω)
    target := insert w (Q '' Ω)
    map_source' := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact Or.inl hfy
      · exact Or.inr ⟨z, hz, (hf z hz).symm⟩
    map_target' := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · exact Or.inl hgw
      · exact Or.inr ⟨z, hz, (hg z hz).symm⟩
    left_inv' := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · rw [hfy, hgw]
      · rw [hf z hz, hg z hz]
    right_inv' := by
      rintro _ (rfl | ⟨z, hz, rfl⟩)
      · rw [hgw, hfy]
      · rw [hg z hz, hf z hz]
    open_source := isOpen_insert_image hΩ hl hP hPl
    open_target := isOpen_insert_image hΩ hl hQ hQl
    continuousOn_toFun := continuousOn_of_comp_eq hΩ hl hP hQ hPl hQl hf hfy
    continuousOn_invFun := continuousOn_of_comp_eq hΩ hl hQ hP hQl hPl hg hgw }, rfl, hfy, hf⟩

end Fibres

section Polar

/-- Multiplication by a positive real number preserves the end of the plane on the left. -/
theorem map_mul_comap_re_atBot {c : ℝ} (hc : 0 < c) :
    map (fun ζ : ℂ => c * ζ) (comap re atBot) = comap re atBot := by
  let e := Equiv.mulLeft₀ (c : ℂ) (ofReal_ne_zero.2 hc.ne')
  have h : re ∘ e.symm = OrderIso.mulLeft₀ c⁻¹ (inv_pos.2 hc) ∘ re := by
    ext ζ
    simp [e, ← ofReal_inv]
  rw [show (fun ζ : ℂ => c * ζ) = e from rfl, ← comap_equiv_symm, comap_comap, h, ← comap_comap,
    OrderIso.comap_atBot]

variable {Y : Type*} [TopologicalSpace Y] {P : ℂ → Y} {R : ℝ} {p : ℕ} {y : Y}

/-- **Polar coordinates.** Let `P ζ` be the point at distance `exp (re ζ)` and angle `im ζ` from
`y`, and the full angle be `p π`. Then in a chart `h` around `y` this point is `exp (2 ζ / p)`. -/
theorem exists_chart_of_polar (hp : 0 < p) (hP : ∀ ζ, ζ.re < R → map P (𝓝 ζ) = 𝓝 (P ζ))
    (hl : map P (comap re atBot) = 𝓝[≠] y) (hy : ∀ ζ, ζ.re < R → P ζ ≠ y)
    (hper : ∀ ζ ζ', ζ.re < R → ζ'.re < R →
      (P ζ = P ζ' ↔ ∃ m : ℤ, ζ' = ζ + m * (p * π * I))) :
    ∃ h : OpenPartialHomeomorph Y ℂ, h.source = insert y (P '' {ζ | ζ.re < R}) ∧ h y = 0 ∧
      ∀ ζ, ζ.re < R → h (P ζ) = exp (2 * ζ / p) := by
  have hp' : (0 : ℝ) < 2 / p := by positivity
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hQ : (fun ζ : ℂ => exp (2 * ζ / p)) = exp ∘ fun ζ => ((2 / p : ℝ) : ℂ) * ζ := by
    ext ζ
    simp only [Function.comp_apply]
    congr 1
    push_cast
    ring
  refine exists_chart_of_fibres (Q := fun ζ => exp (2 * ζ / p)) (l := comap re atBot)
    (isOpen_Iio.preimage continuous_re) (preimage_mem_comap (Iio_mem_atBot R)) hP (fun ζ _ => ?_) hl
    ?_ hy (fun ζ _ => exp_ne_zero _) fun ζ hζ ζ' hζ' => (hper ζ ζ' hζ hζ').trans ?_
  · exact (hQ ▸ isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ (ofReal_ne_zero.2 hp'.ne')).isOpenMap :
      IsOpenMap fun ζ : ℂ => exp (2 * ζ / p)).map_nhds_eq (by fun_prop)
  · rw [hQ, ← map_map, map_mul_comap_re_atBot hp', map_exp_comap_re_atBot]
  · rw [eq_comm (a := exp _), exp_eq_exp_iff_exists_int]
    refine exists_congr fun m => ?_
    field_simp

end Polar

section Star

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set (OpenPartialHomeomorph X ℂ)} {R : ℝ} {P : ℂ → X}

/-- The map `P`, of the part `re ζ < R` of the plane, gives *polar coordinates* of a flat cone: near
every `ζ` it is `± exp ζ + b` in a natural chart. So `exp (re ζ)` is the distance from the apex and
`im ζ` the angle. -/
def IsPolar (A : Set (OpenPartialHomeomorph X ℂ)) (R : ℝ) (P : ℂ → X) : Prop :=
  ∀ ζ, ζ.re < R → ∃ e ∈ A, ∃ (σ : ℤˣ) (b : ℂ),
    ∀ᶠ ζ' in 𝓝 ζ, P ζ' ∈ e.source ∧ e (P ζ') = ((σ : ℤ) : ℂ) * exp ζ' + b

/-- Polar coordinates are open. -/
theorem IsPolar.map_nhds (h : IsPolar A R P) {ζ : ℂ} (hζ : ζ.re < R) :
    map P (𝓝 ζ) = 𝓝 (P ζ) := by
  obtain ⟨e, -, σ, b, hev⟩ := h ζ hζ
  have hσ : ((σ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 σ.ne_zero
  have he : P =ᶠ[𝓝 ζ] e.symm ∘ fun ζ' => ((σ : ℤ) : ℂ) * exp ζ' + b := by
    filter_upwards [hev] with ζ' hζ'
    rw [Function.comp_apply, ← hζ'.2, e.left_inv hζ'.1]
  have hopen : IsOpenMap fun ζ' => ((σ : ℤ) : ℂ) * exp ζ' + b :=
    ((Homeomorph.mulLeft₀ _ hσ).trans (Homeomorph.addRight b)).isOpenMap.comp isOpenMap_exp
  rw [map_congr he, ← map_map, hopen.map_nhds_eq (by fun_prop), ← hev.self_of_nhds.2,
    e.symm.map_nhds_eq (e.map_source hev.self_of_nhds.1), e.left_inv hev.self_of_nhds.1]

/-- In every natural chart the square of the distance from the apex is `exp ζ ^ 2`. -/
theorem IsPolar.exists_sq_eq (h : IsPolar A R P)
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    {ζ : ℂ} (hζ : ζ.re < R) {e : OpenPartialHomeomorph X ℂ} (he : e ∈ A) (hx : P ζ ∈ e.source) :
    ∃ a : ℂ, ∀ᶠ ζ' in 𝓝 ζ, (e (P ζ') - a) ^ 2 = exp ζ' ^ 2 := by
  obtain ⟨e', he', σ, b, hev⟩ := h ζ hζ
  obtain ⟨τ, c, hτ⟩ := hA e' he' e he (P ζ) ⟨hev.self_of_nhds.1, hx⟩
  rw [← h.map_nhds hζ, eventually_map] at hτ
  refine ⟨((τ : ℤ) : ℂ) * b + c, ?_⟩
  filter_upwards [hτ, hev] with ζ' h1 h2
  rw [h1, h2.2]
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or τ with rfl | rfl <;>
    push_cast <;> ring

/-- **The prongs of a flat cone.** Let the polar coordinates `P` have the apex `y` and the full
angle `p π`, in a surface `Y` that `X` covers by `j` away from `y`. Then the natural charts have `p`
prongs at `y`. -/
theorem hasProngs_of_isPolar
    (hA : ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    {j : X → Y} (hj : IsOpenMap j) (hjc : Continuous j) {y : Y}
    (hy : ∀ e ∈ A, ∀ x ∈ e.source, j x ≠ y) (hP : IsPolar A R P) {p : ℕ} (hp : 0 < p)
    (hl : map (j ∘ P) (comap re atBot) = 𝓝[≠] y)
    (hper : ∀ ζ ζ', ζ.re < R → ζ'.re < R →
      (j (P ζ) = j (P ζ') ↔ ∃ m : ℤ, ζ' = ζ + m * (p * π * I)))
    (hlift : ∀ ζ x, ζ.re < R → j (P ζ) = j x →
      ∃ P', IsPolar A R P' ∧ P' ζ = x ∧ ∀ ζ', ζ'.re < R → j (P' ζ') = j (P ζ')) :
    Published2.HalfTranslation.HasProngs A j y p := by
  obtain ⟨h, hs, h0, hh⟩ := exists_chart_of_polar hp (P := j ∘ P) (R := R) (fun ζ hζ => by
      rw [← map_map, hP.map_nhds hζ, hj.map_nhds_eq hjc.continuousAt, Function.comp_apply]) hl
    (fun ζ hζ => by
      obtain ⟨e, he, _, _, hev⟩ := hP ζ hζ
      exact hy e he _ hev.self_of_nhds.1) hper
  refine ⟨h, hs ▸ mem_insert _ _, h0, fun e he x hx hxh => ?_⟩
  rw [hs] at hxh
  obtain hxy | ⟨ζ, hζ, hζx⟩ := hxh
  · exact absurd hxy (hy e he x hx)
  obtain ⟨P', hP', rfl, hjP⟩ := hlift ζ x hζ hζx
  obtain ⟨a, ha⟩ := hP'.exists_sq_eq hA hζ he hx
  refine ⟨a, ?_⟩
  rw [← hP'.map_nhds hζ, eventually_map]
  filter_upwards [ha, (isOpen_Iio.preimage continuous_re).mem_nhds hζ] with ζ' h1 h2
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [h1, hjP ζ' h2, ← Function.comp_apply (f := j), hh ζ' h2, ← exp_nat_mul, ← exp_nat_mul,
    mul_div_cancel₀ _ hpC, Nat.cast_ofNat]

end Star

end Published2.Links.HalfTranslation
