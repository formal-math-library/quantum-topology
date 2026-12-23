/-
Shortest paths of the upper half-space: the inversion, and a path as long as the distance.
-/
import Canon.Lemmas.Hyperbolic.ChartLength

/-!
# Shortest paths in the upper half-space

The inversion `x ↦ x / |x|²` in the unit sphere about the origin is an isometry of the upper
half-space `Uⁿ⁺¹`. With the translations parallel to the boundary it moves any two points to
the vertical axis, where the straight segment between two points is as long as their distance.
So any two points of the upper half-space are joined by a path whose length is their
hyperbolic distance.

## Main results

* `Hyperbolic.HalfSpaceModel.inversion`: the inversion as an isometry.
* `Hyperbolic.HalfSpaceModel.exists_isometryEquiv_axisPoint`: two points are moved to the
  vertical axis by an isometry.
* `Hyperbolic.HalfSpaceModel.exists_path_eVariationOn_eq`: two points are joined by a path
  whose length is their distance.
-/

open Set unitInterval

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A point of the upper half-space is not the origin. -/
theorem norm_coe_pos (x : HalfSpaceModel n) : 0 < ‖x.1‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h2 : 0 < x.1 (Fin.last n) := x.2
  rw [h] at h2
  simp at h2

/-- The inversion `x ↦ x / |x|²` in the unit sphere about the origin, an isometry of the upper
half-space. -/
def inversion : HalfSpaceModel n ≃ᵢ HalfSpaceModel n where
  toFun x := ⟨(‖x.1‖ ^ 2)⁻¹ • x.1, by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (pow_pos (norm_coe_pos x) 2)) x.2⟩
  invFun x := ⟨(‖x.1‖ ^ 2)⁻¹ • x.1, by
    rw [PiLp.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (pow_pos (norm_coe_pos x) 2)) x.2⟩
  left_inv x := Subtype.ext (by
    have hx := norm_coe_pos x
    change (‖(‖x.1‖ ^ 2)⁻¹ • x.1‖ ^ 2)⁻¹ • (‖x.1‖ ^ 2)⁻¹ • x.1 = x.1
    rw [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
    have h1 : (((‖x.1‖ ^ 2)⁻¹ * ‖x.1‖) ^ 2)⁻¹ * (‖x.1‖ ^ 2)⁻¹ = 1 := by
      field_simp
    rw [h1, one_smul])
  right_inv x := Subtype.ext (by
    have hx := norm_coe_pos x
    change (‖(‖x.1‖ ^ 2)⁻¹ • x.1‖ ^ 2)⁻¹ • (‖x.1‖ ^ 2)⁻¹ • x.1 = x.1
    rw [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
    have h1 : (((‖x.1‖ ^ 2)⁻¹ * ‖x.1‖) ^ 2)⁻¹ * (‖x.1‖ ^ 2)⁻¹ = 1 := by
      field_simp
    rw [h1, one_smul])
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have hx := norm_coe_pos x
    have hy := norm_coe_pos y
    have hS : 0 < √(x.1 (Fin.last n) * y.1 (Fin.last n)) := Real.sqrt_pos.2 (mul_pos x.2 y.2)
    have h1 : ‖(‖x.1‖ ^ 2)⁻¹ • x.1 - (‖y.1‖ ^ 2)⁻¹ • y.1‖ =
        ‖x.1 - y.1‖ / (‖x.1‖ * ‖y.1‖) := by
      have hsq : ‖(‖x.1‖ ^ 2)⁻¹ • x.1 - (‖y.1‖ ^ 2)⁻¹ • y.1‖ ^ 2 =
          (‖x.1 - y.1‖ / (‖x.1‖ * ‖y.1‖)) ^ 2 := by
        rw [div_pow, norm_sub_sq_real, norm_sub_sq_real]
        simp only [norm_smul, norm_inv, norm_pow, norm_norm, real_inner_smul_left,
          real_inner_smul_right]
        field_simp
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq
    have h2 : √(((‖x.1‖ ^ 2)⁻¹ • x.1) (Fin.last n) * ((‖y.1‖ ^ 2)⁻¹ • y.1) (Fin.last n)) =
        √(x.1 (Fin.last n) * y.1 (Fin.last n)) / (‖x.1‖ * ‖y.1‖) := by
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        show (‖x.1‖ ^ 2)⁻¹ * x.1 (Fin.last n) * ((‖y.1‖ ^ 2)⁻¹ * y.1 (Fin.last n)) =
          x.1 (Fin.last n) * y.1 (Fin.last n) / (‖x.1‖ * ‖y.1‖) ^ 2 by field_simp,
        Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    change 2 * Real.arsinh (‖(‖x.1‖ ^ 2)⁻¹ • x.1 - (‖y.1‖ ^ 2)⁻¹ • y.1‖ /
        (2 * √(((‖x.1‖ ^ 2)⁻¹ • x.1) (Fin.last n) * ((‖y.1‖ ^ 2)⁻¹ • y.1) (Fin.last n)))) =
      2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.1 (Fin.last n) * y.1 (Fin.last n))))
    rw [h1, h2]
    congr 2
    field_simp

/-- The inversion takes the point `x` to `x / |x|²`. -/
theorem inversion_apply_coe (x : HalfSpaceModel n) :
    (inversion x).1 = (‖x.1‖ ^ 2)⁻¹ • x.1 :=
  rfl

/-- Two points of the upper half-space on a common vertical line are moved to the vertical
axis, at their heights, by a translation parallel to the boundary. -/
theorem exists_isometryEquiv_axisPoint_of_sub_eq {x y : HalfSpaceModel n} {c : ℝ}
    (h : y.1 - x.1 = EuclideanSpace.single (Fin.last n) c) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      g x = axisPoint n x.height x.2 ∧ g y = axisPoint n y.height y.2 := by
  have ha : (EuclideanSpace.single (Fin.last n) x.height - x.1) (Fin.last n) = 0 := by
    simp [height]
  have hy : y.1 = x.1 + EuclideanSpace.single (Fin.last n) c := by
    rw [← h]
    abel
  have hh : y.height = x.height + c := by
    change y.1 (Fin.last n) = x.1 (Fin.last n) + c
    rw [hy]
    simp
  refine ⟨translation _ ha, Subtype.ext ?_, Subtype.ext ?_⟩
  · change x.1 + (EuclideanSpace.single (Fin.last n) x.height - x.1) = _
    rw [add_sub_cancel]
    rfl
  · change y.1 + (EuclideanSpace.single (Fin.last n) x.height - x.1) =
      EuclideanSpace.single (Fin.last n) y.height
    rw [hh, hy]
    ext i
    by_cases hi : i = Fin.last n
    · simp [hi]
      ring
    · simp [hi]

/-- Any two points of the upper half-space are moved to a common vertical line by an isometry:
a translation parallel to the boundary followed by the inversion, which takes the half-circle
through the two points that is orthogonal to the boundary to a vertical line. -/
theorem exists_isometryEquiv_sub_eq_single (x y : HalfSpaceModel n) :
    ∃ (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (c : ℝ),
      (g y).1 - (g x).1 = EuclideanSpace.single (Fin.last n) c := by
  -- the horizontal part `w` of the difference
  set e : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ) with he
  set w : EuclideanSpace ℝ (Fin (n + 1)) := y.1 - x.1 - (y.height - x.height) • e with hw
  have hwl : w (Fin.last n) = 0 := by
    simp [hw, he, height]
  have hsingle : ∀ c : ℝ, EuclideanSpace.single (Fin.last n) c = c • e := fun c => by
    ext i
    by_cases hi : i = Fin.last n <;> simp [he, hi]
  by_cases hw0 : w = 0
  · refine ⟨IsometryEquiv.refl _, y.height - x.height, ?_⟩
    change y.1 - x.1 = _
    rw [hsingle, ← sub_eq_zero, ← hw, hw0]
  · have hx : 0 < x.height := x.2
    have hy : 0 < y.height := y.2
    have hW : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw0) 2
    have hew : inner ℝ e w = 0 := by
      rw [he, EuclideanSpace.inner_single_left, hwl]
      simp
    have hen : ‖e‖ = 1 := by
      simp [he]
    -- the root `s` of the quadratic equation of the end point of the half-circle
    set E : ℝ := ‖w‖ ^ 2 + y.height ^ 2 - x.height ^ 2 with hE
    set s : ℝ := (E + √(E ^ 2 + 4 * ‖w‖ ^ 2 * x.height ^ 2)) / (2 * ‖w‖ ^ 2) with hs
    have hroot : ‖w‖ ^ 2 * s ^ 2 - E * s - x.height ^ 2 = 0 := by
      have hS : √(E ^ 2 + 4 * ‖w‖ ^ 2 * x.height ^ 2) ^ 2 = E ^ 2 + 4 * ‖w‖ ^ 2 * x.height ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [hs]
      generalize √(E ^ 2 + 4 * ‖w‖ ^ 2 * x.height ^ 2) = T at hS ⊢
      field_simp
      linear_combination hS
    -- the translation that moves the end point of the half-circle to the origin
    have hol : (-(x.1 - x.height • e + s • w)) (Fin.last n) = 0 := by
      simp [he, hwl, height]
    have hp : (translation _ hol x).1 = x.height • e - s • w := by
      change x.1 + -(x.1 - x.height • e + s • w) = _
      abel
    have hq : (translation _ hol y).1 = y.height • e + (1 - s) • w := by
      change y.1 + -(x.1 - x.height • e + s • w) = _
      rw [hw]
      module
    have hP : ‖(translation _ hol x).1‖ ^ 2 = x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2 := by
      rw [hp, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, hew, hen, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have hQ : ‖(translation _ hol y).1‖ ^ 2 = y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2 := by
      rw [hq, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
        real_inner_smul_right, hew, hen, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs]
      ring
    have hP0 : 0 < x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2 := by positivity
    have hQ0 : 0 < y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2 := by positivity
    refine ⟨(translation _ hol).trans inversion,
      (y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2)⁻¹ * y.height -
        (x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2)⁻¹ * x.height, ?_⟩
    change (inversion (translation _ hol y)).1 - (inversion (translation _ hol x)).1 = _
    rw [inversion_apply_coe, inversion_apply_coe, hP, hQ, hp, hq, hsingle]
    have hcoef : (y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2)⁻¹ * (1 - s) +
        (x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2)⁻¹ * s = 0 := by
      field_simp
      linear_combination (-1 : ℝ) * hroot
    have hmod : (y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2)⁻¹ • (y.height • e + (1 - s) • w) -
        (x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2)⁻¹ • (x.height • e - s • w) =
        ((y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2)⁻¹ * y.height -
          (x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2)⁻¹ * x.height) • e +
        ((y.height ^ 2 + (1 - s) ^ 2 * ‖w‖ ^ 2)⁻¹ * (1 - s) +
          (x.height ^ 2 + s ^ 2 * ‖w‖ ^ 2)⁻¹ * s) • w := by
      module
    rw [hmod, hcoef, zero_smul, add_zero]

/-- Any two points of the upper half-space are moved to the vertical axis by an isometry. -/
theorem exists_isometryEquiv_axisPoint (x y : HalfSpaceModel n) :
    ∃ (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
      g x = axisPoint n a ha ∧ g y = axisPoint n b hb := by
  obtain ⟨g₁, c, hc⟩ := exists_isometryEquiv_sub_eq_single x y
  obtain ⟨g₂, h1, h2⟩ := exists_isometryEquiv_axisPoint_of_sub_eq hc
  exact ⟨g₁.trans g₂, _, _, (g₁ x).2, (g₁ y).2, h1, h2⟩

/-- Any two points of the upper half-space are joined by a path whose length is their
hyperbolic distance. -/
theorem exists_path_eVariationOn_eq (x y : HalfSpaceModel n) :
    ∃ γ : Path x y, eVariationOn γ univ = edist x y := by
  have hge : ∀ {x y : HalfSpaceModel n} (γ : Path x y), edist x y ≤ eVariationOn γ univ :=
    fun {x y} γ => by
      have h := eVariationOn.edist_le γ (mem_univ (0 : I)) (mem_univ (1 : I))
      rwa [γ.source, γ.target] at h
  -- the case of a lower point `x` and a higher point `y` of the axis, after an isometry
  have key : ∀ (x y : HalfSpaceModel n) (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) (a b : ℝ)
      (ha : 0 < a) (hab : a ≤ b), g x = axisPoint n a ha →
      g y = axisPoint n b (ha.trans_le hab) →
      ∃ γ : Path x y, eVariationOn γ univ ≤ edist x y := by
    intro x y g a b ha hab hx hy
    have hb := ha.trans_le hab
    have hx' : x = g.symm (axisPoint n a ha) := by rw [← hx, g.symm_apply_apply]
    have hy' : y = g.symm (axisPoint n b hb) := by rw [← hy, g.symm_apply_apply]
    refine ⟨((segment (axisPoint n a ha) (axisPoint n b hb)).map g.symm.continuous).cast hx' hy',
      ?_⟩
    have h1 : eVariationOn (((segment (axisPoint n a ha) (axisPoint n b hb)).map
        g.symm.continuous).cast hx' hy') univ =
        eVariationOn (segment (axisPoint n a ha) (axisPoint n b hb)) univ := by
      change eVariationOn (fun t => g.symm (segment (axisPoint n a ha) (axisPoint n b hb) t))
        univ = _
      simp only [eVariationOn, g.symm.isometry.edist_eq]
    rw [h1]
    refine (eVariationOn_segment_axisPoint_le ha hab).trans_eq ?_
    rw [← g.isometry.edist_eq x y, hx, hy, edist_dist, dist_axisPoint,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ha).2 hab))]
  obtain ⟨g, a, b, ha, hb, hx, hy⟩ := exists_isometryEquiv_axisPoint x y
  rcases le_total a b with hab | hba
  · obtain ⟨γ, hγ⟩ := key x y g a b ha hab hx hy
    exact ⟨γ, le_antisymm hγ (hge γ)⟩
  · obtain ⟨γ, hγ⟩ := key y x g b a hb hba hy hx
    have h2 : eVariationOn γ.symm univ = eVariationOn γ univ := by
      change eVariationOn (γ ∘ σ) univ = _
      rw [eVariationOn.comp_eq_of_antitoneOn γ σ fun s _ t _ hst =>
        Subtype.coe_le_coe.1 (sub_le_sub_left (Subtype.coe_le_coe.2 hst) 1),
        image_univ_of_surjective unitInterval.symm_bijective.surjective]
    exact ⟨γ.symm, le_antisymm (by rw [h2, edist_comm]; exact hγ) (hge γ.symm)⟩

end Hyperbolic.HalfSpaceModel
