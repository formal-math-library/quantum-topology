/-
The complement of a torus knot in the 3-sphere is Seifert fibred.
-/
import Canon.Knot.Torus
import Canon.Knot.Complement
import Canon.Lemmas.Knot.OpenBookUnknot
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Torus knot complements

The torus knot `Knot.torusKnot p q h` is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2` of the unit sphere
of `ℂ² = ℝ⁴`. For `p` and `q` both non-zero it is a fibre of the Seifert fibration of the sphere by
the orbits of the circle action `θ • (u, v) = (θ ^ q * u, θ ^ p * v)`, so that its complement is
Seifert fibred.

* `Knot.mem_carrier_torusKnot_iff_exists`: the image of the torus knot in complex coordinates.
* `Knot.nonempty_seifertFibration_complement_torusKnot`: the complement of a torus knot `T(p, q)`
  with `p, q ≠ 0` admits a Seifert fibration.
* `Knot.nonempty_seifertFibration_complement_torusLink`: the complement of a torus link `T(p, q)`
  with `p, q ≠ 0` admits a Seifert fibration.
* `Knot.nonempty_seifertFibration_compl_sphereUnknot`,
  `Knot.nonempty_seifertFibration_complement_unknot`: the complement of the unknot, a fibre of the
  Hopf fibration, admits a Seifert fibration.
* `Knot.locallyConnectedSpace_opens_sphere`: open subsets of the 3-sphere, such as link
  complements, are locally connected.
-/

open Metric

namespace Knot

/-- A point of the 3-sphere lies on the torus knot `T(p, q)` exactly when its complex coordinates
`u = x 0 + x 1 * I` and `v = x 2 + x 3 * I` are `θ ^ q / √2` and `θ ^ p / √2` for one `θ` of the
unit circle. -/
theorem mem_carrier_torusKnot_iff_exists (p q : ℤ) (h : Int.gcd p q = 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (torusKnot p q h).carrier ↔ ∃ θ : Circle,
      (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
          (θ ^ q : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
          (θ ^ p : Circle) * (((√2)⁻¹ : ℝ) : ℂ) := by
  have hcurve : ∀ t : ℝ, torusCurve p q 0 t =
      torusPoint (1 / √2) (1 / √2) ((q : ℝ) * t) ((p : ℝ) * t) := by
    intro t
    simp [torusCurve, h]
  have hpt : ∀ (n : ℤ) (t : ℝ), (((Circle.exp t) ^ n : Circle) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) =
      ⟨1 / √2 * Real.cos ((n : ℝ) * t), 1 / √2 * Real.sin ((n : ℝ) * t)⟩ := by
    intro n t
    rw [← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, one_div, mul_comm]
    · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, one_div, mul_comm]
  have key : ∀ t : ℝ, ((torusKnot p q h) 0 t : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / √2) (1 / √2) ((q : ℝ) * t) ((p : ℝ) * t) := fun t => hcurve t
  constructor
  · intro hx
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨Circle.exp t, ?_, ?_⟩
    · rw [hpt, key]; rfl
    · rw [hpt, key]; rfl
  · rintro ⟨θ, h₁, h₂⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
    refine Set.mem_iUnion.2 ⟨0, t, Subtype.ext ?_⟩
    rw [key, euclidean_four_ext_iff]
    rw [hpt] at h₁ h₂
    have h₁' := Complex.ext_iff.1 h₁
    have h₂' := Complex.ext_iff.1 h₂
    simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three]
    exact ⟨h₁'.1.symm, h₁'.2.symm, h₂'.1.symm, h₂'.2.symm⟩

/-- The complement of the torus knot `T(p, q)`, for `p` and `q` both non-zero, admits a Seifert
fibration: the knot is a fibre of the Seifert fibration of type `(q, p)` of the 3-sphere. -/
theorem nonempty_seifertFibration_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    Nonempty (Manifold3.SeifertFibration ↥(torusKnot p q h).complement) := by
  have hcop : IsCoprime q p := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact h
  have hS := Manifold3.nonempty_seifertFibration_compl_torusKnot hcop hq hp
  have hset : ((torusKnot p q h).complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ θ : Circle,
        (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) =
            (θ ^ q : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
          (⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) =
            (θ ^ p : Circle) * (((√2)⁻¹ : ℝ) : ℂ)}ᶜ := by
    ext x
    change x ∈ (torusKnot p q h).carrierᶜ ↔ _
    rw [Set.mem_compl_iff, Set.mem_compl_iff, mem_carrier_torusKnot_iff_exists]
    rfl
  exact (Manifold3.nonempty_seifertFibration_congr (Homeomorph.setCongr hset)).2 hS

/-- The complement of the torus link `T(p, q)`, for `p` and `q` both non-zero, admits a Seifert
fibration: with `d = gcd(p, q)`, every component of the link is a fibre of the Seifert fibration
of type `(q / d, p / d)` of the 3-sphere, so the complement is a union of fibres. -/
theorem nonempty_seifertFibration_complement_torusLink (p q : ℤ) (hp : p ≠ 0) (hq : q ≠ 0) :
    Nonempty (Manifold3.SeifertFibration ↥(torusLink p q).complement) := by
  have hd : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left q hp
  have hab := isCoprime_div_gcd hd
  have ha0 : q / (Int.gcd p q : ℤ) ≠ 0 := by
    intro h0
    have := Int.ediv_mul_cancel (Int.gcd_dvd_right p q)
    rw [h0, zero_mul] at this
    exact hq this.symm
  have hb0 : p / (Int.gcd p q : ℤ) ≠ 0 := by
    intro h0
    have := Int.ediv_mul_cancel (Int.gcd_dvd_left p q)
    rw [h0, zero_mul] at this
    exact hp this.symm
  obtain ⟨S, hS⟩ := Manifold3.exists_seifertFibration_sphere hab ha0 hb0
  have hcoe : ∀ (n : ℤ) (s : ℝ), (((Circle.exp s) ^ n : Circle) : ℂ) =
      ⟨Real.cos ((n : ℝ) * s), Real.sin ((n : ℝ) * s)⟩ := by
    intro n s
    rw [← Circle.exp_zsmul, Circle.coe_exp, zsmul_eq_mul]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  have hsat : ∀ x ∈ (torusLink p q).carrier, ∀ y, S.fibres.r x y →
      y ∈ (torusLink p q).carrier := by
    intro x hx y hxy
    obtain ⟨k, t, rfl⟩ := Set.mem_iUnion.1 hx
    obtain ⟨θ, h₁, h₂⟩ := (hS _ y).1 hxy
    obtain ⟨s, rfl⟩ := Circle.exp_surjective θ
    refine Set.mem_iUnion.2 ⟨k, t + s, Subtype.ext ?_⟩
    rw [hcoe] at h₁ h₂
    have h₁' := Complex.ext_iff.1 h₁
    have h₂' := Complex.ext_iff.1 h₂
    change torusCurve p q k (t + s) = (y : EuclideanSpace ℝ (Fin 4))
    have hx0 : ((torusLink p q) k t : EuclideanSpace ℝ (Fin 4)) = torusCurve p q k t := rfl
    rw [hx0] at h₁' h₂'
    simp only [torusCurve, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three, Complex.mul_re, Complex.mul_im] at h₁' h₂'
    rw [euclidean_four_ext_iff]
    simp only [torusCurve, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
      torusPoint.apply_three]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h₁'.1, mul_add, add_right_comm, Real.cos_add]; ring
    · rw [h₁'.2, mul_add, add_right_comm, Real.sin_add]; ring
    · rw [h₂'.1, mul_add, add_sub_right_comm, Real.cos_add]; ring
    · rw [h₂'.2, mul_add, add_sub_right_comm, Real.sin_add]; ring
  exact ⟨S.restrictCompl _ (torusLink p q).isClosed_carrier hsat⟩

/-- The complement of the unknot of the 3-sphere admits a Seifert fibration: the great circle of
the points whose last two coordinates vanish is a fibre of the Hopf fibration, whose fibres are
the orbits of the circle action `θ • (u, v) = (θ * u, θ * v)`. -/
theorem nonempty_seifertFibration_compl_sphereUnknot :
    Nonempty (Manifold3.SeifertFibration
      ↥(sphereUnknotᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  obtain ⟨S, hS⟩ := Manifold3.exists_seifertFibration_sphere (a := 1) (b := 1)
    isCoprime_one_left one_ne_zero one_ne_zero
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨!₂[1, 0, 0, 0], by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp⟩
  have hu : (⟨(x₀ : EuclideanSpace ℝ (Fin 4)) 0, (x₀ : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ) = 1 :=
    rfl
  have hv : (⟨(x₀ : EuclideanSpace ℝ (Fin 4)) 2, (x₀ : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = 0 :=
    rfl
  have hset : {y | S.fibres.r y x₀}ᶜ = (sphereUnknotᶜ : Set _) := by
    congr 1
    ext y
    change S.fibres.r y x₀ ↔ _
    rw [hS, hu, hv]
    simp only [zpow_one]
    constructor
    · rintro ⟨θ, -, h₂⟩
      have h0 : (⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = 0 :=
        (mul_eq_zero.1 h₂.symm).resolve_left (Circle.coe_ne_zero θ)
      exact ⟨congrArg Complex.re h0, congrArg Complex.im h0⟩
    · rintro ⟨h2, h3⟩
      have hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, h2, h3] at hy
      have hn : ‖(⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ)‖ =
          1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
        linarith
      have hv0 : (⟨(y : EuclideanSpace ℝ (Fin 4)) 2, (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = 0 :=
        Complex.ext h2 h3
      obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) =
          ⟨(y : EuclideanSpace ℝ (Fin 4)) 0, (y : EuclideanSpace ℝ (Fin 4)) 1⟩ :=
        ⟨⟨_, show _ ∈ Submonoid.unitSphere ℂ from mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩
      refine ⟨w⁻¹, ?_, ?_⟩
      · rw [← hw, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      · rw [hv0, mul_zero]
  exact (Manifold3.nonempty_seifertFibration_congr (Homeomorph.setCongr hset)).1
    (S.nonempty_compl_fibre x₀)

/-- The complement of the unknot `t ↦ (cos t, sin t, 0)` of `ℝ³`, seen in the 3-sphere, admits a
Seifert fibration. -/
theorem nonempty_seifertFibration_complement_unknot :
    Nonempty (Manifold3.SeifertFibration ↥unknot.toSphere.complement) := by
  have hset : (unknot.toSphere.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      sphereUnknotᶜ := by
    change unknot.toSphere.carrierᶜ = _
    rw [OpenBook.carrier_unknot_toSphere_eq_sphereUnknot]
  exact (Manifold3.nonempty_seifertFibration_congr (Homeomorph.setCongr hset)).2
    nonempty_seifertFibration_compl_sphereUnknot

/-- The 3-sphere is locally connected. -/
theorem locallyConnectedSpace_sphere :
    LocallyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _

/-- Open subsets of the 3-sphere, such as link complements, are locally connected. -/
theorem locallyConnectedSpace_opens_sphere
    (U : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    LocallyConnectedSpace U := by
  have := locallyConnectedSpace_sphere
  exact U.isOpen.locallyConnectedSpace

end Knot
