/-
The exchange of the two radii at a saddle and the tubes about its spheres.
-/
import Canon.Lemmas.Manifold.SphereCone
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The model of a saddle

In the product of two Euclidean spaces the exchange of the norms of the two components maps the
level `-e` of `‖y‖ ^ 2 - ‖x‖ ^ 2` to the level `e`, off the spheres `y = 0` and `x = 0`.

## Main definitions

* `FurtherTheorems.StableTheory.swapRadii`: the exchange of the norms.
* `FurtherTheorems.StableTheory.tubePoint`: a collared tube about the sphere `y = 0`.
-/

open Set Function Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

section Swap

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup U]
  [InnerProductSpace ℝ U]

/-- The square of the distance from the saddle point. -/
def sizeSq (w : V × U) : ℝ := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2

/-- The exchange of the norms of the two components. -/
def swapRadii (w : V × U) : V × U := ((‖w.2‖ / ‖w.1‖) • w.1, (‖w.1‖ / ‖w.2‖) • w.2)

theorem norm_swapRadii_fst {w : V × U} (h : w.1 ≠ 0) : ‖(swapRadii w).1‖ = ‖w.2‖ := by
  rw [swapRadii, norm_smul, norm_div, norm_norm, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

theorem norm_swapRadii_snd {w : V × U} (h : w.2 ≠ 0) : ‖(swapRadii w).2‖ = ‖w.1‖ := by
  rw [swapRadii, norm_smul, norm_div, norm_norm, norm_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 h)]

/-- The exchange is an involution. -/
theorem swapRadii_swapRadii {w : V × U} (h1 : w.1 ≠ 0) (h2 : w.2 ≠ 0) :
    swapRadii (swapRadii w) = w := by
  have h1' := norm_ne_zero_iff.2 h1
  have h2' := norm_ne_zero_iff.2 h2
  ext1
  · show (‖(swapRadii w).2‖ / ‖(swapRadii w).1‖) • (‖w.2‖ / ‖w.1‖) • w.1 = w.1
    rw [norm_swapRadii_fst h1, norm_swapRadii_snd h2, smul_smul, div_mul_div_cancel₀ h2',
      div_self h1', one_smul]
  · show (‖(swapRadii w).1‖ / ‖(swapRadii w).2‖) • (‖w.1‖ / ‖w.2‖) • w.2 = w.2
    rw [norm_swapRadii_fst h1, norm_swapRadii_snd h2, smul_smul, div_mul_div_cancel₀ h1',
      div_self h2', one_smul]

/-- The exchange fixes the points with components of the same norm. -/
theorem swapRadii_eq_self {w : V × U} (h : ‖w.1‖ = ‖w.2‖) (h1 : w.1 ≠ 0) : swapRadii w = w := by
  have h1' := norm_ne_zero_iff.2 h1
  rw [swapRadii, ← h, div_self h1', one_smul, one_smul]

/-- The exchange of the norms is smooth off the axes. -/
theorem contDiffOn_swapRadii :
    ContDiffOn ℝ ∞ (swapRadii : V × U → V × U) {w | w.1 ≠ 0 ∧ w.2 ≠ 0} := by
  rintro w ⟨h1, h2⟩
  have n1 : ContDiffAt ℝ ∞ (fun w : V × U => ‖w.1‖) w :=
    (contDiffAt_norm ℝ h1).comp w contDiffAt_fst
  have n2 : ContDiffAt ℝ ∞ (fun w : V × U => ‖w.2‖) w :=
    (contDiffAt_norm ℝ h2).comp w contDiffAt_snd
  exact (((n2.div n1 (norm_ne_zero_iff.2 h1)).smul contDiffAt_fst).prodMk
    ((n1.div n2 (norm_ne_zero_iff.2 h2)).smul contDiffAt_snd)).contDiffWithinAt

/-- The exchange of the norms is a local diffeomorphism off the axes. -/
theorem isLocalDiffeomorphAt_swapRadii {w : V × U} (h1 : w.1 ≠ 0) (h2 : w.2 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, V × U) 𝓘(ℝ, V × U) ∞ (swapRadii : V × U → V × U) w := by
  have ho : IsOpen {w : V × U | w.1 ≠ 0 ∧ w.2 ≠ 0} :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hm : MapsTo swapRadii {w : V × U | w.1 ≠ 0 ∧ w.2 ≠ 0} {w : V × U | w.1 ≠ 0 ∧ w.2 ≠ 0} := by
    rintro w ⟨h1, h2⟩
    exact ⟨norm_ne_zero_iff.1 (by rw [norm_swapRadii_fst h1]; exact norm_ne_zero_iff.2 h2),
      norm_ne_zero_iff.1 (by rw [norm_swapRadii_snd h2]; exact norm_ne_zero_iff.2 h1)⟩
  have hi : LeftInvOn swapRadii swapRadii {w : V × U | w.1 ≠ 0 ∧ w.2 ≠ 0} := fun w hw =>
    swapRadii_swapRadii hw.1 hw.2
  exact ⟨⟨⟨swapRadii, swapRadii, _, _, hm, hm, hi, hi⟩, ho, ho, contDiffOn_swapRadii.contMDiffOn,
    contDiffOn_swapRadii.contMDiffOn⟩, ⟨h1, h2⟩, fun _ _ => rfl⟩

end Swap

section Squeeze

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {r : ℝ}

/-- The space squeezed into the ball of radius `r`. -/
def squeeze (r : ℝ) (y : U) : U := (r / √(1 + ‖y‖ ^ 2)) • y

theorem norm_squeeze (hr : 0 < r) (y : U) : ‖squeeze r y‖ = r * (‖y‖ / √(1 + ‖y‖ ^ 2)) := by
  rw [squeeze, norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- The squeezed space lies in the ball. -/
theorem norm_squeeze_lt (hr : 0 < r) (y : U) : ‖squeeze r y‖ < r := by
  rw [norm_squeeze hr, mul_lt_iff_lt_one_right hr, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Squeezing a multiple of a unit vector. -/
theorem squeeze_smul {v : U} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    squeeze r (t • v) = (r * t / √(1 + t ^ 2)) • v := by
  rw [squeeze, norm_smul, hv, mul_one, Real.norm_of_nonneg ht, smul_smul, div_mul_eq_mul_div]

theorem squeeze_eq_zero (hr : 0 < r) {y : U} : squeeze r y = 0 ↔ y = 0 := by
  rw [squeeze, smul_eq_zero, or_iff_right (by positivity)]

/-- Squeezing is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ (squeeze r : U → U) := by
  refine ContDiff.smul (contDiff_const.div ?_ fun y => by positivity) contDiff_id
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity

/-- The inverse of squeezing. -/
def stretch (r : ℝ) (z : U) : U := (√(r ^ 2 - ‖z‖ ^ 2))⁻¹ • z

theorem stretch_squeeze (hr : 0 < r) (y : U) : stretch r (squeeze r y) = y := by
  have h0 : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have h1 : r ^ 2 - ‖squeeze r y‖ ^ 2 = (r / √(1 + ‖y‖ ^ 2)) ^ 2 := by
    rw [norm_squeeze hr, mul_pow, div_pow, div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  have h2 : 0 < r / √(1 + ‖y‖ ^ 2) := by positivity
  rw [stretch, h1, Real.sqrt_sq h2.le, squeeze, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]

theorem squeeze_stretch (hr : 0 < r) {z : U} (hz : ‖z‖ < r) : squeeze r (stretch r z) = z := by
  have h0 : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1 : 1 + ‖stretch r z‖ ^ 2 = (r / √(r ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
    rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      div_pow, Real.sq_sqrt h0.le]
    field_simp
    ring
  have h2 : 0 < √(r ^ 2 - ‖z‖ ^ 2) := Real.sqrt_pos.2 h0
  rw [squeeze, h1, Real.sqrt_sq (by positivity), stretch, smul_smul, div_div_cancel₀ hr.ne',
    mul_inv_cancel₀ h2.ne', one_smul]

/-- The inverse of squeezing is smooth on the ball. -/
theorem contDiffOn_stretch (hr : 0 < r) : ContDiffOn ℝ ∞ (stretch r : U → U) {z | ‖z‖ < r} := by
  intro z (hz : ‖z‖ < r)
  have h0 : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact ((((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h0.ne').inv
    (Real.sqrt_pos.2 h0).ne').smul contDiffAt_id).contDiffWithinAt

end Squeeze

section Tube

variable {p : ℕ} {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {e r : ℝ}

/-- A tube about the sphere of radius `√e` in the axis `y = 0`, inside the level `-e` of
`‖y‖ ^ 2 - ‖x‖ ^ 2`, with a collar. -/
def tubePoint (e r : ℝ) (w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U)) :
    EuclideanSpace ℝ (Fin (p + 1)) × U :=
  (√(e + w.1 + ‖squeeze r w.2.2‖ ^ 2) • (w.2.1 : EuclideanSpace ℝ (Fin (p + 1))), squeeze r w.2.2)

theorem norm_tubePoint_fst_sq {w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U)}
    (hw : 0 < e + w.1) : ‖(tubePoint e r w).1‖ ^ 2 = e + w.1 + ‖squeeze r w.2.2‖ ^ 2 := by
  rw [tubePoint, norm_smul, norm_eq_of_mem_sphere w.2.1, mul_one, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

/-- The points of the tube are different. -/
theorem injective_tubePoint (he : 0 < e) (hr : 0 < r) :
    Injective fun w : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U =>
      tubePoint e r (0, w) := fun w w' h => by
  have h2 : w.2 = w'.2 := by
    rw [← stretch_squeeze hr w.2, ← stretch_squeeze hr w'.2]
    exact congrArg (fun z => stretch r z.2) h
  refine Prod.ext (Subtype.ext ?_) h2
  have h1 : √(e + 0 + ‖squeeze r w.2‖ ^ 2) • (w.1 : EuclideanSpace ℝ (Fin (p + 1))) =
    √(e + 0 + ‖squeeze r w'.2‖ ^ 2) • (w'.1 : EuclideanSpace ℝ (Fin (p + 1))) := congrArg Prod.fst h
  rw [← h2] at h1
  exact smul_right_injective _ (Real.sqrt_pos.2 (by positivity)).ne' h1

/-- The collared tube is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubePoint (hr : 0 < r)
    {w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U)} (hw : 0 < e + w.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod ((𝓡 p).prod 𝓘(ℝ, U)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × U) ∞ (tubePoint e r) w := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (p + 1))
  let g : EuclideanSpace ℝ (Fin (p + 1)) × U →
      ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U) := fun z =>
    (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - e, (Manifold.SphereCone.radial w.2.1 z.1, stretch r z.2))
  let S : Set (ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U)) := {w | 0 < e + w.1}
  let T : Set (EuclideanSpace ℝ (Fin (p + 1)) × U) := {z | ‖z.2‖ < r ∧ ‖z.2‖ ^ 2 < ‖z.1‖ ^ 2}
  have hT1 : ∀ z ∈ T, z.1 ≠ 0 := fun z hz h0 => by
    have := hz.2
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ‖z.2‖]
  have hST : MapsTo (tubePoint e r) S T := fun w (hw : 0 < e + w.1) =>
    ⟨norm_squeeze_lt hr _, by rw [norm_tubePoint_fst_sq hw]; exact lt_add_of_pos_left _ hw⟩
  have hTS : MapsTo g T S := fun z hz => by
    show 0 < e + (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - e)
    linarith [hz.2]
  have hgl : LeftInvOn g (tubePoint e r) S := fun w (hw : 0 < e + w.1) => by
    have h1 : 0 < √(e + w.1 + ‖squeeze r w.2.2‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
    refine Prod.ext ?_ (Prod.ext (Manifold.SphereCone.radial_smul _ h1 _) (stretch_squeeze hr _))
    show ‖(tubePoint e r w).1‖ ^ 2 - ‖squeeze r w.2.2‖ ^ 2 - e = w.1
    rw [norm_tubePoint_fst_sq hw]
    ring
  have hgr : LeftInvOn (tubePoint e r) g T := fun z hz => by
    refine Prod.ext ?_ (squeeze_stretch hr hz.1)
    show √(e + (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - e) + ‖squeeze r (stretch r z.2)‖ ^ 2) •
      (Manifold.SphereCone.radial w.2.1 z.1 : EuclideanSpace ℝ (Fin (p + 1))) = z.1
    rw [squeeze_stretch hr hz.1, show e + (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - e) + ‖z.2‖ ^ 2 = ‖z.1‖ ^ 2 by
      ring, Real.sqrt_sq (norm_nonneg _), Manifold.SphereCone.norm_smul_radial _ (hT1 z hz)]
  refine ⟨⟨⟨tubePoint e r, g, S, T, hST, hTS, hgl, hgr⟩,
    isOpen_lt continuous_const (continuous_const.add continuous_fst),
    (isOpen_lt continuous_snd.norm continuous_const).inter
      (isOpen_lt (continuous_snd.norm.pow 2) (continuous_fst.norm.pow 2)), ?_, ?_⟩, hw,
    fun _ _ => rfl⟩
  · intro w (hw : 0 < e + w.1)
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 p).prod 𝓘(ℝ, U))) 𝓘(ℝ, U) ∞
        (fun w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U) => squeeze r w.2.2) :=
      contDiff_squeeze.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 p).prod 𝓘(ℝ, U))) (𝓡 (p + 1)) ∞
        (fun w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U) =>
          (w.2.1 : EuclideanSpace ℝ (Fin (p + 1)))) :=
      (contMDiff_coe_sphere (n := p)).comp (contMDiff_fst.comp contMDiff_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod ((𝓡 p).prod 𝓘(ℝ, U))) 𝓘(ℝ, ℝ) ∞
        (fun w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U) =>
          √(e + w.1 + ‖squeeze r w.2.2‖ ^ 2)) w := by
      have h4 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 p).prod 𝓘(ℝ, U))) 𝓘(ℝ, ℝ) ∞
          (fun w : ℝ × (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1 × U) =>
            e + w.1 + ‖squeeze r w.2.2‖ ^ 2) :=
        (contMDiff_const.add contMDiff_fst).add ((contDiff_norm_sq ℝ).contMDiff.comp h1)
      exact (Real.contDiffAt_sqrt (by positivity)).contMDiffAt.comp w (h4 w)
    exact ((h3.smul (h2 w)).prodMk_space (h1 w)).contMDiffWithinAt
  · have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (p + 1)) × U) 𝓘(ℝ, ℝ) ∞
        (fun z : EuclideanSpace ℝ (Fin (p + 1)) × U => ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 - e) T :=
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).sub ((contDiff_norm_sq ℝ).comp
        contDiff_snd)).sub contDiff_const).contMDiff.contMDiffOn
    exact h1.prodMk (((Manifold.SphereCone.contMDiffOn_radial (n := p) w.2.1).comp
      contDiff_fst.contMDiff.contMDiffOn hT1).prodMk ((contDiffOn_stretch hr).contMDiffOn.comp
        contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.1))

end Tube

/-- The exchange of the radii carries the tube about one sphere to that about the other one. -/
theorem swapRadii_tubePoint {p q : ℕ} {e r t : ℝ} (he : 0 < e) (hr : 0 < r) (ht : 0 < t)
    (a : sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1)
    (b : sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1) :
    swapRadii (tubePoint e r (0, (a, t • (b : EuclideanSpace ℝ (Fin (q + 1)))))) =
      (tubePoint e r (0, (b, t • (a : EuclideanSpace ℝ (Fin (p + 1)))))).swap := by
  have ha := norm_eq_of_mem_sphere a
  have hb := norm_eq_of_mem_sphere b
  set k := r * t / √(1 + t ^ 2)
  have hk : 0 < k := by positivity
  have hA : 0 < √(e + 0 + k ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : tubePoint e r (0, (a, t • (b : EuclideanSpace ℝ (Fin (q + 1))))) =
      (√(e + 0 + k ^ 2) • (a : EuclideanSpace ℝ (Fin (p + 1))),
        k • (b : EuclideanSpace ℝ (Fin (q + 1)))) := by
    rw [tubePoint, squeeze_smul hb ht.le, norm_smul, hb, mul_one, Real.norm_of_nonneg hk.le]
  have h2 : tubePoint e r (0, (b, t • (a : EuclideanSpace ℝ (Fin (p + 1))))) =
      (√(e + 0 + k ^ 2) • (b : EuclideanSpace ℝ (Fin (q + 1))),
        k • (a : EuclideanSpace ℝ (Fin (p + 1)))) := by
    rw [tubePoint, squeeze_smul ha ht.le, norm_smul, ha, mul_one, Real.norm_of_nonneg hk.le]
  rw [h1, h2, swapRadii]
  simp only [norm_smul, ha, hb, mul_one, Real.norm_of_nonneg hk.le, Real.norm_of_nonneg hA.le,
    smul_smul, div_mul_cancel₀ _ hA.ne', div_mul_cancel₀ _ hk.ne', Prod.swap_prod_mk]

end FurtherTheorems.StableTheory
