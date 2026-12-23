/-
The Lorentz map which carries the three model rays to three given rays.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerConformal

/-!
# Three rays

A conformal map of the sphere carries any three points to any other three.  Here it is written down
for the directions of the three model rays, as a Lorentz map which depends smoothly on the other
three directions; there is one further choice, the side of the plane of the model rays.

## Main definition

* `GaugeAnalysis.WebAtlas.rayMap`: the Lorentz map.

## Main result

* `GaugeAnalysis.WebAtlas.exists_lorentz_rays`: three different rays are images of the model rays.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- A vector of time and space that is Lorentz orthogonal to the null vectors over `a`, `b`, `c`. -/
def nullNormal (a b c : E3) : ℝ × E3 :=
  (a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0),
    pt ((a 1 * b 2 - a 2 * b 1) + (b 1 * c 2 - b 2 * c 1) + (c 1 * a 2 - c 2 * a 1))
      ((a 2 * b 0 - a 0 * b 2) + (b 2 * c 0 - b 0 * c 2) + (c 2 * a 0 - c 0 * a 2))
      ((a 0 * b 1 - a 1 * b 0) + (b 0 * c 1 - b 1 * c 0) + (c 0 * a 1 - c 1 * a 0)))

theorem inner_eq_coords (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem lorentz_nullNormal (a b c : E3) : lorentz (nullNormal a b c) (1, a) = 0 ∧
    lorentz (nullNormal a b c) (1, b) = 0 ∧ lorentz (nullNormal a b c) (1, c) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [lorentz_apply, inner_eq_coords, nullNormal, pt_zero, pt_one, pt_two] <;> ring

theorem lorentz_nullNormal_self {a b c : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    lorentz (nullNormal a b c) (nullNormal a b c) =
      2 * (1 - ⟪a, b⟫) * (1 - ⟪b, c⟫) * (1 - ⟪c, a⟫) := by
  have h {x : E3} (hx : ‖x‖ = 1) : sq3 x = 1 := by rw [← norm_sq_eq, hx, one_pow]
  have key : lorentz (nullNormal a b c) (nullNormal a b c) =
      sq3 a * sq3 b - ⟪a, b⟫ ^ 2 + (sq3 b * sq3 c - ⟪b, c⟫ ^ 2) + (sq3 c * sq3 a - ⟪c, a⟫ ^ 2) +
      2 * (⟪a, b⟫ * ⟪b, c⟫ - ⟪c, a⟫ * sq3 b + (⟪b, c⟫ * ⟪c, a⟫ - ⟪a, b⟫ * sq3 c) +
        (⟪c, a⟫ * ⟪a, b⟫ - ⟪b, c⟫ * sq3 a)) -
      (sq3 a * sq3 b * sq3 c + 2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪c, a⟫ - sq3 a * ⟪b, c⟫ ^ 2 -
        sq3 b * ⟪c, a⟫ ^ 2 - sq3 c * ⟪a, b⟫ ^ 2) := by
    simp only [lorentz_apply, inner_eq_coords, nullNormal, pt_zero, pt_one, pt_two, sq3]
    ring
  rw [key, h ha, h hb, h hc]
  ring

/-- The factors of the null vectors over the three directions. -/
def rayScale (m : Fin 3 → E3) : Fin 3 → ℝ :=
  ![√((1 - ⟪m 1, m 2⟫) / (2 * (1 - ⟪m 0, m 1⟫) * (1 - ⟪m 2, m 0⟫))),
    √(2 * (1 - ⟪m 2, m 0⟫) / ((1 - ⟪m 0, m 1⟫) * (1 - ⟪m 1, m 2⟫))),
    √(2 * (1 - ⟪m 0, m 1⟫) / ((1 - ⟪m 2, m 0⟫) * (1 - ⟪m 1, m 2⟫)))]

/-- The linear map of time and space with given values on the null vectors over the three model
rays and on the normal of their plane. -/
def frameMap (p : Fin 3 → ℝ × E3) (n : ℝ × E3) : (ℝ × E3) →ₗ[ℝ] (ℝ × E3) where
  toFun a := a.2 2 • p 0 + ((a.1 - a.2 2 + a.2 0) / 2) • p 1 + ((a.1 - a.2 2 - a.2 0) / 2) • p 2 +
    a.2 1 • n
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]
    module
  map_smul' r a := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

theorem frameMap_apply (p : Fin 3 → ℝ × E3) (n a : ℝ × E3) : frameMap p n a =
    a.2 2 • p 0 + ((a.1 - a.2 2 + a.2 0) / 2) • p 1 + ((a.1 - a.2 2 - a.2 0) / 2) • p 2 +
    a.2 1 • n := rfl

theorem lorentz_comm (a b : ℝ × E3) : lorentz a b = lorentz b a := by
  rw [lorentz_apply, lorentz_apply, real_inner_comm, mul_comm]

/-- Such a map is Lorentz as soon as the values have the products of the model vectors. -/
theorem lorentz_frameMap {p : Fin 3 → ℝ × E3} {n : ℝ × E3} (h0 : ∀ i, lorentz (p i) (p i) = 0)
    (h01 : lorentz (p 0) (p 1) = -1) (h02 : lorentz (p 0) (p 2) = -1)
    (h12 : lorentz (p 1) (p 2) = -2) (hn : ∀ i, lorentz n (p i) = 0) (hnn : lorentz n n = 1)
    (a b : ℝ × E3) : lorentz (frameMap p n a) (frameMap p n b) = lorentz a b := by
  have hn' (i : Fin 3) : lorentz (p i) n = 0 := (lorentz_comm _ _).trans (hn i)
  have h10 : lorentz (p 1) (p 0) = -1 := (lorentz_comm _ _).trans h01
  have h20 : lorentz (p 2) (p 0) = -1 := (lorentz_comm _ _).trans h02
  have h21 : lorentz (p 2) (p 1) = -2 := (lorentz_comm _ _).trans h12
  simp only [frameMap_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h0, h01,
    h02, h12, h10, h20, h21, hn, hn', hnn, smul_eq_mul]
  rw [lorentz_apply, inner_eq_coords]
  ring

/-- The Lorentz map which carries the three model rays to the rays in the directions `m`. -/
def rayMap (m : Fin 3 → E3) : (ℝ × E3) →ₗ[ℝ] (ℝ × E3) :=
  frameMap (fun i => rayScale m i • (1, m i))
    ((√(lorentz (nullNormal (m 0) (m 1) (m 2)) (nullNormal (m 0) (m 1) (m 2))))⁻¹ •
      nullNormal (m 0) (m 1) (m 2))

/-- The model rays go to the given rays. -/
theorem rayMap_modelDirections (m : Fin 3 → E3) (i : Fin 3) :
    rayMap m (1, modelDirections i) = rayScale m i • (1, m i) := by
  fin_cases i <;> simp [rayMap, frameMap_apply, modelDirections]

variable {m : Fin 3 → E3}

theorem inner_lt_one (hm : ∀ i, ‖m i‖ = 1) (hne : ∀ i j, i ≠ j → m i ≠ m j) {i j : Fin 3}
    (hij : i ≠ j) : 0 < 1 - ⟪m i, m j⟫ :=
  sub_pos.2 ((inner_lt_one_iff_real_of_norm_eq_one (hm i) (hm j)).2 (hne i j hij))

theorem rayScale_pos (hm : ∀ i, ‖m i‖ = 1) (hne : ∀ i j, i ≠ j → m i ≠ m j) (i : Fin 3) :
    0 < rayScale m i := by
  have h01 := inner_lt_one hm hne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := inner_lt_one hm hne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := inner_lt_one hm hne (show (2 : Fin 3) ≠ 0 by decide)
  fin_cases i <;> exact Real.sqrt_pos.2 (by positivity)

/-- The map is Lorentz for three different unit vectors. -/
theorem lorentz_rayMap (hm : ∀ i, ‖m i‖ = 1) (hne : ∀ i j, i ≠ j → m i ≠ m j) (a b : ℝ × E3) :
    lorentz (rayMap m a) (rayMap m b) = lorentz a b := by
  have h01 := inner_lt_one hm hne (show (0 : Fin 3) ≠ 1 by decide)
  have h12 := inner_lt_one hm hne (show (1 : Fin 3) ≠ 2 by decide)
  have h20 := inner_lt_one hm hne (show (2 : Fin 3) ≠ 0 by decide)
  have hp (i j : Fin 3) : lorentz (rayScale m i • ((1 : ℝ), m i)) (rayScale m j • ((1 : ℝ), m j)) =
      -(rayScale m i * rayScale m j * (1 - ⟪m i, m j⟫)) := by
    simp only [map_smul, LinearMap.smul_apply, lorentz_apply, smul_eq_mul]
    ring
  have hN := lorentz_nullNormal_self (hm 0) (hm 1) (hm 2)
  have hN0 : 0 < lorentz (nullNormal (m 0) (m 1) (m 2)) (nullNormal (m 0) (m 1) (m 2)) := by
    rw [hN]
    positivity
  have hsq {x y c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x * y = c ^ 2) : √x * √y = c := by
    rw [← Real.sqrt_mul hx, h, Real.sqrt_sq hc]
  obtain ⟨n0, n1, n2⟩ := lorentz_nullNormal (m 0) (m 1) (m 2)
  refine lorentz_frameMap (fun i => ?_) ?_ ?_ ?_ (fun i => ?_) ?_ a b
  · rw [hp, real_inner_self_eq_norm_sq, hm]
    ring
  · have e : rayScale m 0 * rayScale m 1 = 1 / (1 - ⟪m 0, m 1⟫) :=
      hsq (by positivity) (by positivity) (by field_simp)
    rw [hp, e]
    field_simp
  · have e : rayScale m 0 * rayScale m 2 = 1 / (1 - ⟪m 2, m 0⟫) :=
      hsq (by positivity) (by positivity) (by field_simp)
    rw [hp, e, real_inner_comm (m 2) (m 0)]
    field_simp
  · have e : rayScale m 1 * rayScale m 2 = 2 / (1 - ⟪m 1, m 2⟫) :=
      hsq (by positivity) (by positivity) (by field_simp)
    rw [hp, e]
    field_simp
  · fin_cases i <;> simp only [map_smul, LinearMap.smul_apply] <;> simp [n0, n1, n2]
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']

theorem injective_of_lorentz {L : (ℝ × E3) →ₗ[ℝ] (ℝ × E3)}
    (hL : ∀ a b, lorentz (L a) (L b) = lorentz a b) : Function.Injective L := by
  refine (injective_iff_map_eq_zero L).2 fun a ha => ?_
  have h (b : ℝ × E3) : lorentz a b = 0 := by rw [← hL, ha, map_zero, LinearMap.zero_apply]
  refine Prod.ext ?_ ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  · simpa [lorentz_apply] using h (1, 0)
  · simpa [lorentz_apply] using h (0, a.2)

/-- Three different rays are the images of the model rays by a Lorentz map which keeps the future,
and so does its inverse. -/
theorem exists_lorentz_rays {d : Fin 3 → E3} (hd : ∀ i, d i ≠ 0)
    (hr : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) :
    ∃ L : (ℝ × E3) ≃ₗ[ℝ] (ℝ × E3), (∀ a b, lorentz (L a) (L b) = lorentz a b) ∧
      (∀ x : E3, x ≠ 0 → 0 < (L (‖x‖, x)).1 ∧ ‖(L (‖x‖, x)).2‖ = (L (‖x‖, x)).1) ∧
      (∀ x : E3, x ≠ 0 → 0 < (L.symm (‖x‖, x)).1 ∧
        ‖(L.symm (‖x‖, x)).2‖ = (L.symm (‖x‖, x)).1) ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧ L (1, modelDirections i) = c • ((1 : ℝ), ‖d i‖⁻¹ • d i) := by
  let m : Fin 3 → E3 := fun i => ‖d i‖⁻¹ • d i
  have hm : ∀ i, ‖m i‖ = 1 := fun i => by
    simp [m, norm_smul, norm_ne_zero_iff.2 (hd i)]
  have hne : ∀ i j, i ≠ j → m i ≠ m j := fun i j hij e => hr i j hij <|
    (sameRay_iff_inv_norm_smul_eq_of_ne (hd i) (hd j)).2 e
  let L := LinearEquiv.ofInjectiveEndo (rayMap m) (injective_of_lorentz (lorentz_rayMap hm hne))
  have hL (a b : ℝ × E3) : lorentz (L a) (L b) = lorentz a b := lorentz_rayMap hm hne a b
  have hLm (i : Fin 3) : L (1, modelDirections i) = rayScale m i • ((1 : ℝ), m i) :=
    rayMap_modelDirections m i
  have hc := rayScale_pos hm hne
  have hsymm (a b : ℝ × E3) : lorentz (L.symm a) (L.symm b) = lorentz a b := by
    rw [← hL, L.apply_symm_apply, L.apply_symm_apply]
  have hLs (i : Fin 3) : L.symm (1, m i) = (rayScale m i)⁻¹ • ((1 : ℝ), modelDirections i) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hLm, smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  exact ⟨L, hL, fun x hx => future_map (L := L.toLinearMap) hL (norm_modelDirections 0)
      (norm_modelDirections 1) (modelDirections_ne 0 1 (by decide)) (hc 0) (hc 1) (hm 0) (hm 1)
      (hLm 0) (hLm 1) hx,
    fun x hx => future_map (L := L.symm.toLinearMap) hsymm (hm 0) (hm 1)
      (hne 0 1 (by decide)) (inv_pos.2 (hc 0)) (inv_pos.2 (hc 1)) (norm_modelDirections 0)
      (norm_modelDirections 1) (hLs 0) (hLs 1) hx, fun i => ⟨_, hc i, hLm i⟩⟩

end GaugeAnalysis.WebAtlas
