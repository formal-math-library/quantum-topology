/-
The sphere at infinity of hyperbolic 3-space in the hyperboloid model, with its visual distances.
-/
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.MoebiusAction

/-!
# Visual distances on the sphere at infinity

In the hyperboloid model the sphere at infinity is the unit sphere of `ℝ³`, a point `ξ` standing
for the null vector `(1, ξ)`. A point `x` of hyperbolic space sees two points `ξ`, `η` at the
visual distance `‖ξ - η‖ / (2 √(P ξ * P η))`, where `P ξ` is minus the Lorentz product of `x` and
`(1, ξ)`; this is the sine of half the angle under which `x` sees them, so it is `1` exactly when
`x` lies on the geodesic between them.

Every isometry of hyperbolic space is the restriction of a Lorentz transformation, so it acts on
the sphere by homeomorphisms and carries the visual distance of `x` to that of its image.

## Main definitions and results

* `Hyperbolic.IdealSphere`, `Hyperbolic.sphereNullVector`: the sphere and the null vectors.
* `Hyperbolic.visualDist`: the visual distance seen from a point.
* `Hyperbolic.idealMap`: the action of an isometry on the sphere.
* `Hyperbolic.visualDist_idealMap`: visual distances are equivariant.
* `Hyperbolic.idealHomeo`: the action by homeomorphisms.
-/

open Real Metric

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The sphere at infinity of the hyperboloid model: the unit sphere of `ℝ³`. -/
abbrev IdealSphere : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The null vector `(1, ξ)` of `ℝ⁴` of a point `ξ` of the sphere at infinity. -/
def sphereNullVector (ξ : IdealSphere) : Fin 4 → ℝ :=
  ![1, (ξ : EuclideanSpace ℝ (Fin 3)) 0, (ξ : EuclideanSpace ℝ (Fin 3)) 1,
    (ξ : EuclideanSpace ℝ (Fin 3)) 2]

/-- The coordinates of a point of the sphere have squares with sum one. -/
theorem IdealSphere.sum_sq (ξ : IdealSphere) :
    (ξ : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (ξ : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (ξ : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
  have h : ‖(ξ : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 ξ.2
  have h2 := EuclideanSpace.real_norm_sq_eq (ξ : EuclideanSpace ℝ (Fin 3))
  rw [h, Fin.sum_univ_three] at h2
  linarith

/-- The Lorentz product of two null vectors is minus half the square of the distance of the
points of the sphere. -/
theorem lorentz_sphereNullVector (ξ η : IdealSphere) :
    lorentz (sphereNullVector ξ) (sphereNullVector η) = -(dist ξ η ^ 2 / 2) := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, lorentz_apply]
  simp only [sphereNullVector, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.dist_eq, sq_abs]
  linear_combination (1 / 2 : ℝ) * ξ.sum_sq + (1 / 2 : ℝ) * η.sum_sq

/-- The Lorentz square of a null vector is zero. -/
theorem lorentz_sphereNullVector_self (ξ : IdealSphere) :
    lorentz (sphereNullVector ξ) (sphereNullVector ξ) = 0 := by
  simp [lorentz_sphereNullVector]

/-- The null vector depends continuously on the point. -/
theorem continuous_sphereNullVector : Continuous sphereNullVector := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [sphereNullVector] <;>
    first | exact continuous_const | exact (EuclideanSpace.proj _).continuous.comp continuous_subtype_val

/-- A null vector determines its point. -/
theorem sphereNullVector_injective : Function.Injective sphereNullVector := fun ξ η h => by
  have := lorentz_sphereNullVector ξ η
  rw [h, lorentz_sphereNullVector_self] at this
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-- A null vector with positive time coordinate pairs negatively with a point of the
hyperboloid. -/
theorem lorentz_toHyperboloid_neg {x : UpperHalfSpace} {u : Fin 4 → ℝ}
    (hu : lorentz u u = 0) (h0 : 0 < u 0) : lorentz (toHyperboloid x) u < 0 := by
  have hx := lorentz_toHyperboloid_self x
  have hx0 := toHyperboloid_zero_pos x
  rw [lorentz_apply] at hu hx ⊢
  set a := toHyperboloid x
  have hc : (a 1 * u 1 + a 2 * u 2 + a 3 * u 3) ^ 2 < (a 0 * u 0) ^ 2 := by
    nlinarith [sq_nonneg (a 1 * u 2 - a 2 * u 1), sq_nonneg (a 1 * u 3 - a 3 * u 1),
      sq_nonneg (a 2 * u 3 - a 3 * u 2), mul_pos h0 h0]
  have := (abs_lt_of_sq_lt_sq' hc (mul_nonneg hx0.le h0.le)).2
  linarith

/-- Minus the Lorentz product of a point with the null vector of a point at infinity; its
logarithm is the Busemann function. -/
def visualHeight (x : UpperHalfSpace) (ξ : IdealSphere) : ℝ :=
  -lorentz (toHyperboloid x) (sphereNullVector ξ)

/-- The visual height is positive. -/
theorem visualHeight_pos (x : UpperHalfSpace) (ξ : IdealSphere) : 0 < visualHeight x ξ :=
  neg_pos.2 (lorentz_toHyperboloid_neg (lorentz_sphereNullVector_self ξ) (by simp
      [sphereNullVector]))

/-- The visual distance of two points at infinity seen from a point of hyperbolic space: the
sine of half the angle between the rays towards them. -/
def visualDist (x : UpperHalfSpace) (ξ η : IdealSphere) : ℝ :=
  dist ξ η / (2 * √(visualHeight x ξ * visualHeight x η))

/-- The visual distance is not negative. -/
theorem visualDist_nonneg (x : UpperHalfSpace) (ξ η : IdealSphere) : 0 ≤ visualDist x ξ η := by
  unfold visualDist
  positivity

/-- The visual distance is symmetric. -/
theorem visualDist_comm (x : UpperHalfSpace) (ξ η : IdealSphere) :
    visualDist x ξ η = visualDist x η ξ := by
  rw [visualDist, visualDist, dist_comm, mul_comm (visualHeight x ξ)]

/-- The square of the visual distance in terms of Lorentz products. -/
theorem visualDist_sq (x : UpperHalfSpace) (ξ η : IdealSphere) :
    visualDist x ξ η ^ 2 =
      -lorentz (sphereNullVector ξ) (sphereNullVector η) / (2 * (visualHeight x ξ * visualHeight x
          η)) := by
  have h := mul_pos (visualHeight_pos x ξ) (visualHeight_pos x η)
  rw [visualDist, div_pow, mul_pow, sq_sqrt h.le, lorentz_sphereNullVector]
  field_simp

/-- The point `(0, 1)` is the point `(1, 0, 0, 0)` of the hyperboloid. -/
theorem toHyperboloid_basePoint : toHyperboloid basePoint = ![1, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [toHyperboloid, basePoint]

/-- Seen from the centre all visual heights are one. -/
theorem visualHeight_basePoint (ξ : IdealSphere) : visualHeight basePoint ξ = 1 := by
  simp [visualHeight, toHyperboloid_basePoint, lorentz_apply, sphereNullVector]

/-- Seen from the centre the visual distance is half the chord. -/
theorem visualDist_basePoint (ξ η : IdealSphere) :
    visualDist basePoint ξ η = dist ξ η / 2 := by
  simp [visualDist, visualHeight_basePoint]

/-! ### The action of the isometries -/

/-- Every isometry of hyperbolic space is the restriction of a Lorentz transformation. -/
theorem exists_lorentz_linearEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    ∃ T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ), (∀ x y, lorentz (T x) (T y) = lorentz x y) ∧
      ∀ p, toHyperboloid (g p) = T (toHyperboloid p) := by
  obtain ⟨a, -, hv⟩ :=
    exists_linearIndependent_toHyperboloid isOpen_univ ⟨basePoint, Set.mem_univ _⟩
  have hgram : ∀ i j, lorentz (toHyperboloid (g (a i))) (toHyperboloid (g (a j))) =
      lorentz (toHyperboloid (a i)) (toHyperboloid (a j)) := fun i j => by
    rw [lorentz_toHyperboloid, lorentz_toHyperboloid, g.dist_eq]
  have hw : LinearIndependent ℝ fun i => toHyperboloid (g (a i)) :=
    linearIndependent_of_lorentz_eq hv hgram
  let bv := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  let bw := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  have hbv : ∀ i, bv i = toHyperboloid (a i) := fun i => by simp [bv]
  have hbw : ∀ i, bw i = toHyperboloid (g (a i)) := fun i => by simp [bw]
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := bv.equiv bw (Equiv.refl _)
  have hTv : ∀ i, T (toHyperboloid (a i)) = toHyperboloid (g (a i)) := fun i => by
    rw [← hbv, ← hbw]
    exact bv.equiv_apply i bw (Equiv.refl _)
  have hT : ∀ x y, lorentz (T x) (T y) = lorentz x y := by
    have h : lorentz.compl₁₂ (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
        (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = lorentz :=
      bv.ext fun i => bv.ext fun j => by
        rw [LinearMap.compl₁₂_apply, hbv, hbv, LinearEquiv.coe_coe, hTv, hTv, hgram]
    intro x y
    exact LinearMap.congr_fun₂ h x y
  refine ⟨T, hT, fun p => sub_eq_zero.mp (eq_zero_of_lorentz_eq_zero hw fun j => ?_)⟩
  rw [map_sub, LinearMap.sub_apply, lorentz_toHyperboloid, g.dist_eq]
  nth_rw 1 [← hTv j]
  rw [hT, lorentz_toHyperboloid, sub_self]

/-- The Lorentz transformation of an isometry. -/
def lorentzMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
  (exists_lorentz_linearEquiv g).choose

/-- The Lorentz transformation of an isometry preserves the Lorentz product. -/
theorem lorentz_lorentzMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x y : Fin 4 → ℝ) :
    lorentz (lorentzMap g x) (lorentzMap g y) = lorentz x y :=
  (exists_lorentz_linearEquiv g).choose_spec.1 x y

/-- The Lorentz transformation of an isometry extends it. -/
theorem lorentzMap_toHyperboloid (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    lorentzMap g (toHyperboloid p) = toHyperboloid (g p) :=
  ((exists_lorentz_linearEquiv g).choose_spec.2 p).symm

/-- A linear map that extends an isometry is its Lorentz transformation. -/
theorem lorentzMap_eq_of_forall {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hT : ∀ p, T (toHyperboloid p) = toHyperboloid (g p)) (v : Fin 4 → ℝ) :
    lorentzMap g v = T v := by
  obtain ⟨a, -, hv⟩ :=
    exists_linearIndependent_toHyperboloid isOpen_univ ⟨basePoint, Set.mem_univ _⟩
  let bv := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  have hbv : ∀ i, bv i = toHyperboloid (a i) := fun i => by simp [bv]
  have h : (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = T := bv.ext fun i => by
    rw [hbv, LinearEquiv.coe_coe, lorentzMap_toHyperboloid, hT]
  exact LinearMap.congr_fun h v

/-- The Lorentz transformation of a product is the composite. -/
theorem lorentzMap_mul (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (v : Fin 4 → ℝ) :
    lorentzMap (g * h) v = lorentzMap g (lorentzMap h v) :=
  lorentzMap_eq_of_forall (T := (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).comp
    (lorentzMap h : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))) (fun p => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, lorentzMap_toHyperboloid]
      rfl) v

/-- The Lorentz transformation of the identity is the identity. -/
theorem lorentzMap_one (v : Fin 4 → ℝ) : lorentzMap 1 v = v :=
  lorentzMap_eq_of_forall (T := LinearMap.id) (fun _ => rfl) v

/-- The image of a null vector under the transformation of an isometry is null. -/
theorem lorentz_lorentzMap_sphereNullVector (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ :
    IdealSphere) :
    lorentz (lorentzMap g (sphereNullVector ξ)) (lorentzMap g (sphereNullVector ξ)) = 0 := by
  rw [lorentz_lorentzMap, lorentz_sphereNullVector_self]

/-- The image of a null vector has positive time coordinate. -/
theorem lorentzMap_sphereNullVector_zero_pos (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ :
    IdealSphere) :
    0 < lorentzMap g (sphereNullVector ξ) 0 := by
  set u := lorentzMap g (sphereNullVector ξ)
  have hu : lorentz u u = 0 := lorentz_lorentzMap_sphereNullVector g ξ
  have hneg : lorentz (toHyperboloid (g basePoint)) u < 0 := by
    rw [← lorentzMap_toHyperboloid, lorentz_lorentzMap]
    exact neg_pos.1 (visualHeight_pos basePoint ξ)
  by_contra h
  rcases lt_or_eq_of_le (not_lt.1 h) with h | h
  · have := lorentz_toHyperboloid_neg (x := g basePoint) (u := -u) (by simpa using hu)
      (by simpa using h)
    simp only [map_neg] at this
    linarith
  · rw [lorentz_apply] at hu
    have h1 : u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 0 := by rw [h] at hu; linarith
    have e1 : u 1 = 0 := by nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]
    have e2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 3)]
    have e3 : u 3 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
    rw [lorentz_apply, h, e1, e2, e3] at hneg
    simp at hneg

/-- The point of the sphere of a null vector with positive time coordinate. -/
def ofNullVector (u : Fin 4 → ℝ) (hu : lorentz u u = 0) (h0 : 0 < u 0) : IdealSphere :=
  ⟨!₂[u 1 / u 0, u 2 / u 0, u 3 / u 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
    rw [lorentz_apply] at hu
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
      sq_abs]
    field_simp
    linarith⟩

/-- The null vector of the point of a null vector is that vector normalised. -/
theorem sphereNullVector_ofNullVector {u : Fin 4 → ℝ} (hu : lorentz u u = 0) (h0 : 0 < u 0) :
    sphereNullVector (ofNullVector u hu h0) = (u 0)⁻¹ • u := by
  funext i
  fin_cases i <;> simp [sphereNullVector, ofNullVector, div_eq_inv_mul, h0.ne']

/-- The action of an isometry of hyperbolic space on the sphere at infinity. -/
def idealMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ : IdealSphere) : IdealSphere :=
  ofNullVector (lorentzMap g (sphereNullVector ξ)) (lorentz_lorentzMap_sphereNullVector g ξ)
    (lorentzMap_sphereNullVector_zero_pos g ξ)

/-- The null vector of the image of a point at infinity. -/
theorem sphereNullVector_idealMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ : IdealSphere) :
    sphereNullVector (idealMap g ξ) =
      (lorentzMap g (sphereNullVector ξ) 0)⁻¹ • lorentzMap g (sphereNullVector ξ) :=
  sphereNullVector_ofNullVector _ _

/-- A point at infinity whose null vector is a multiple of a given vector is the point of that
vector. -/
theorem eq_of_sphereNullVector_eq_smul {ξ η : IdealSphere} {c : ℝ}
    (h : sphereNullVector ξ = c • sphereNullVector η) : ξ = η := by
  have h0 := congrFun h 0
  simp [sphereNullVector] at h0
  exact sphereNullVector_injective (by rw [h, ← h0, one_smul])

/-- The action of the identity on the sphere. -/
theorem idealMap_one (ξ : IdealSphere) : idealMap 1 ξ = ξ := by
  refine eq_of_sphereNullVector_eq_smul (c := 1) ?_
  rw [sphereNullVector_idealMap, lorentzMap_one]
  simp [sphereNullVector]

/-- The action of a product on the sphere. -/
theorem idealMap_mul (g h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ : IdealSphere) :
    idealMap (g * h) ξ = idealMap g (idealMap h ξ) := by
  apply sphereNullVector_injective
  rw [sphereNullVector_idealMap, sphereNullVector_idealMap g, sphereNullVector_idealMap h,
      lorentzMap_mul,
    map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  have := lorentzMap_sphereNullVector_zero_pos h ξ
  field_simp

/-- The action on the sphere is continuous. -/
theorem continuous_idealMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Continuous (idealMap g) := by
  have hL : Continuous (lorentzMap g) :=
    LinearMap.continuous_of_finiteDimensional
      (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
  have hc : ∀ i, Continuous fun ξ : IdealSphere => lorentzMap g (sphereNullVector ξ) i := fun i =>
    (continuous_apply i).comp (hL.comp continuous_sphereNullVector)
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hne := fun ξ => (lorentzMap_sphereNullVector_zero_pos g ξ).ne'
  fin_cases i <;> simpa [Pi.div_def] using (hc _).div (hc 0) hne

/-- The action of an isometry on the sphere as a homeomorphism. -/
def idealHomeo (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : IdealSphere ≃ₜ IdealSphere where
  toFun := idealMap g
  invFun := idealMap g⁻¹
  left_inv ξ := by rw [← idealMap_mul, inv_mul_cancel, idealMap_one]
  right_inv ξ := by rw [← idealMap_mul, mul_inv_cancel, idealMap_one]
  continuous_toFun := continuous_idealMap g
  continuous_invFun := continuous_idealMap g⁻¹

/-- The homeomorphism of an isometry applies its action. -/
@[simp]
theorem idealHomeo_apply (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (ξ : IdealSphere) :
    idealHomeo g ξ = idealMap g ξ :=
  rfl

/-- The visual height changes under an isometry by the time coordinate of the image of the null
vector. -/
theorem visualHeight_idealMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x : UpperHalfSpace)
    (ξ : IdealSphere) :
    visualHeight (g x) (idealMap g ξ) =
      visualHeight x ξ / lorentzMap g (sphereNullVector ξ) 0 := by
  rw [visualHeight, sphereNullVector_idealMap, map_smul, ← lorentzMap_toHyperboloid,
    lorentz_lorentzMap, smul_eq_mul, visualHeight]
  ring

/-- An isometry carries the visual distance of `x` to the visual distance of its image. -/
theorem visualDist_idealMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (x : UpperHalfSpace)
    (ξ η : IdealSphere) :
    visualDist (g x) (idealMap g ξ) (idealMap g η) = visualDist x ξ η := by
  refine (sq_eq_sq₀ (visualDist_nonneg _ _ _) (visualDist_nonneg _ _ _)).1 ?_
  have := lorentzMap_sphereNullVector_zero_pos g ξ
  have := lorentzMap_sphereNullVector_zero_pos g η
  have := visualHeight_pos x ξ
  have := visualHeight_pos x η
  rw [visualDist_sq, visualDist_sq, visualHeight_idealMap, visualHeight_idealMap,
    sphereNullVector_idealMap, sphereNullVector_idealMap]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, lorentz_lorentzMap]
  field_simp

end Hyperbolic
