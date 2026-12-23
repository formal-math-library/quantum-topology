/-
Examples of link cobordisms: a cylinder pushed sideways at the middle heights, the empty
cobordism, and a torus between empty links.
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Examples of link cobordisms

## Sheared cylinders

For a link `L` of `ℝ³`, a vector `e` and a smooth function `β` that vanishes near the heights
`0` and `1`, the image of the cylinder over `L` under `(x, t) ↦ (x + β t • e, t)` is again a link
cobordism from `L` to `L` (`Knot.shearedCylinder`).  It is isotopic to the cylinder
(`Knot.isotopic_cylinder_shearedCylinder`), by the isotopy `(x, t) ↦ (x + (u * β t) • e, t)`, and
it is a different subset of `ℝ³ × ℝ` as soon as `e ≠ 0` and `β` does not vanish identically
(`Knot.shearedCylinder_carrier_ne`).  These are examples for the tests of link cobordisms and of
their isotopies.

## A torus

The product of the unit circle of the first two coordinates of `ℝ³ × ℝ` with a circle of radius
`1 / 4` in the last two coordinates is a closed surface strictly between the heights `0` and `1`:
with the pair of forms `(x₀ dx₁ - x₁ dx₀, x₂ dt - (t - 1 / 2) dx₂)` it is a link cobordism from
the empty link to itself (`Knot.torusCobordism`), as is the empty set (`Knot.emptyCobordism`).
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-- A smooth function on the line that vanishes outside `(1 / 4, 3 / 4)` and takes the value `1`
at `1 / 2`. -/
noncomputable def shearBump (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t - 1) * Real.smoothTransition (3 - 4 * t)

theorem contDiff_shearBump : ContDiff ℝ ∞ shearBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem shearBump_of_le {t : ℝ} (ht : t ≤ 1 / 4) : shearBump t = 0 := by
  rw [shearBump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem shearBump_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : shearBump t = 0 := by
  rw [shearBump, Real.smoothTransition.zero_of_nonpos (x := 3 - 4 * t) (by linarith), mul_zero]

theorem shearBump_half : shearBump (1 / 2) = 1 := by
  rw [shearBump, Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), one_mul]

theorem deriv_shearBump_of_lt {t : ℝ} (ht : t < 1 / 4) : deriv shearBump t = 0 := by
  have hev : shearBump =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact shearBump_of_le hs.le
  rw [hev.deriv_eq, deriv_const]

theorem deriv_shearBump_of_gt {t : ℝ} (ht : 3 / 4 < t) : deriv shearBump t = 0 := by
  have hev : shearBump =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact shearBump_of_ge hs.le
  rw [hev.deriv_eq, deriv_const]

/-- The diffeomorphism `(x, t) ↦ (x + (u * shearBump t) • e, t)` of `ℝ³ × ℝ`. -/
noncomputable def shearDiffeo (e : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun p := (p.1 + (u * shearBump p.2) • e, p.2)
  invFun p := (p.1 - (u * shearBump p.2) • e, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  contMDiff_toFun := contMDiff_iff_contDiff.2
    ((contDiff_fst.add (((contDiff_const (c := u)).mul
      (contDiff_shearBump.comp contDiff_snd)).smul contDiff_const)).prodMk contDiff_snd)
  contMDiff_invFun := contMDiff_iff_contDiff.2
    ((contDiff_fst.sub (((contDiff_const (c := u)).mul
      (contDiff_shearBump.comp contDiff_snd)).smul contDiff_const)).prodMk contDiff_snd)

theorem shearDiffeo_apply (e : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    shearDiffeo e u p = (p.1 + (u * shearBump p.2) • e, p.2) := rfl

/-- The derivative of the shear `(x, t) ↦ (x + shearBump t • e, t)`. -/
theorem fderiv_shearDiffeo_one_apply (e : EuclideanSpace ℝ (Fin 3))
    (p u : EuclideanSpace ℝ (Fin 3) × ℝ) :
    fderiv ℝ (shearDiffeo e 1) p u = (u.1 + (deriv shearBump p.2 * u.2) • e, u.2) := by
  have hβ : HasDerivAt shearBump (deriv shearBump p.2) p.2 :=
    (contDiff_shearBump.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (1 * shearBump q.2) • e)
      ((((1 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv shearBump p.2)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))).smulRight e) p :=
    ((hβ.hasFDerivAt.comp p hasFDerivAt_snd).const_mul 1).smul_const e
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (q.1 + (1 * shearBump q.2) • e, q.2)) _ p := (hasFDerivAt_fst.add h1).prodMk hasFDerivAt_snd
  have h3 : fderiv ℝ (shearDiffeo e 1) p = _ := h2.fderiv
  rw [h3]
  simp [mul_comm]

variable {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (e : EuclideanSpace ℝ (Fin 3))

/-- The pair of fields of forms that orients the sheared cylinder over `L`. -/
noncomputable def shearCoframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  ((innerSL ℝ (L.velocityAt (p.1 - shearBump p.2 • e))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
      (deriv shearBump p.2 * inner ℝ (L.velocityAt (p.1 - shearBump p.2 • e)) e) •
        ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ,
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)

/-- The pair of forms of the sheared cylinder, on the images of two vectors under the derivative
of the shear, is the pair of forms of the cylinder on these vectors. -/
theorem wedge_shearCoframe (p u w : EuclideanSpace ℝ (Fin 3) × ℝ) :
    wedge (shearCoframe L e (shearDiffeo e 1 p)) (fderiv ℝ (shearDiffeo e 1) p u)
        (fderiv ℝ (shearDiffeo e 1) p w) =
      wedge (collarCoframe (L.velocityAt p.1)) u w := by
  rw [fderiv_shearDiffeo_one_apply, fderiv_shearDiffeo_one_apply, shearDiffeo_apply]
  simp only [wedge, shearCoframe, collarCoframe_eq, one_mul, add_sub_cancel_right]
  simp only [ContinuousLinearMap.coe_snd', FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_add_right, inner_smul_right]
  ring

/-- The image of a positive parametrization of the cylinder under the shear is a positive
parametrization of the image of the cylinder. -/
theorem isPositiveChart_shear {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (h : IsPositiveChart (LinkCobordism.cylinder L).carrier (LinkCobordism.cylinder L).coframe
      V φ) :
    IsPositiveChart (shearDiffeo e 1 '' (LinkCobordism.cylinder L).carrier) (shearCoframe L e) V
      (shearDiffeo e 1 ∘ φ) := by
  have key := h.comp_homeomorph (shearDiffeo e 1).toHomeomorph (shearDiffeo e 1).contDiff
    (c' := shearCoframe L e) (fun q hq => by
      show 0 < wedge (shearCoframe L e (shearDiffeo e 1 (φ q)))
        (fderiv ℝ (shearDiffeo e 1) (φ q) (fderiv ℝ φ q (1, 0)))
        (fderiv ℝ (shearDiffeo e 1) (φ q) (fderiv ℝ φ q (0, 1)))
      rw [wedge_shearCoframe]
      exact h.wedge_pos hq)
  exact key

/-- The cylinder over `L`, pushed in the direction `e` at the middle heights: the image of the
cylinder under `(x, t) ↦ (x + shearBump t • e, t)`, a link cobordism from `L` to `L`. -/
noncomputable def shearedCylinder : LinkCobordism L L where
  carrier := shearDiffeo e 1 '' (LinkCobordism.cylinder L).carrier
  coframe := shearCoframe L e
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hch, q, hq, hφq⟩ := (LinkCobordism.cylinder L).exists_chart' p hp
    exact ⟨V, shearDiffeo e 1 ∘ φ, isPositiveChart_shear L e hch, q, hq, by
      show shearDiffeo e 1 (φ q) = _
      rw [hφq]⟩
  isCompact' := by
    have h : shearDiffeo e 1 '' (LinkCobordism.cylinder L).carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        shearDiffeo e 1 '' ((LinkCobordism.cylinder L).carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := by
      ext q
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        exact ⟨p, ⟨hp, hq⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hp2⟩
    rw [h]
    exact (LinkCobordism.cylinder L).isCompact'.image (shearDiffeo e 1).continuous
  bottom' := by
    refine ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · constructor
      · rintro ⟨p, hp, hpx⟩
        have h2 : p.2 = t := congrArg Prod.snd hpx
        have h1 : p.1 + (1 * shearBump p.2) • e = x := congrArg Prod.fst hpx
        rw [h2, shearBump_of_le ht.le, mul_zero, zero_smul, add_zero] at h1
        rw [← h1]
        exact hp
      · intro hx
        refine ⟨(x, t), hx, ?_⟩
        rw [shearDiffeo_apply, shearBump_of_le ht.le, mul_zero, zero_smul, add_zero]
    · show shearCoframe L e (L i s, t) = _
      rw [shearCoframe, shearBump_of_le ht.le, deriv_shearBump_of_lt ht, zero_smul, sub_zero,
        zero_mul, zero_smul, sub_zero, L.velocityAt_apply, collarCoframe_eq]
  top' := by
    refine ⟨1 / 4, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · have ht' : 3 / 4 ≤ t := by linarith
      constructor
      · rintro ⟨p, hp, hpx⟩
        have h2 : p.2 = t := congrArg Prod.snd hpx
        have h1 : p.1 + (1 * shearBump p.2) • e = x := congrArg Prod.fst hpx
        rw [h2, shearBump_of_ge ht', mul_zero, zero_smul, add_zero] at h1
        rw [← h1]
        exact hp
      · intro hx
        refine ⟨(x, t), hx, ?_⟩
        rw [shearDiffeo_apply, shearBump_of_ge ht', mul_zero, zero_smul, add_zero]
    · have ht' : 3 / 4 < t := by linarith
      show shearCoframe L e (L i s, t) = _
      rw [shearCoframe, shearBump_of_ge ht'.le, deriv_shearBump_of_gt ht', zero_smul, sub_zero,
        zero_mul, zero_smul, sub_zero, L.velocityAt_apply, collarCoframe_eq]

/-- The cylinder over a link is isotopic to the sheared cylinder. -/
theorem isotopic_cylinder_shearedCylinder :
    (LinkCobordism.cylinder L).IsotopicB (shearedCylinder L e) := by
  refine ⟨shearDiffeo e, ?_, fun p => ?_, ?_, rfl, fun V φ hφ => isPositiveChart_shear L e hφ⟩
  · show ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      (p.2.1 + (p.1 * shearBump p.2.2) • e, p.2.2))
    exact ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul
      (contDiff_shearBump.comp (contDiff_snd.comp contDiff_snd))).smul contDiff_const)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · rw [shearDiffeo_apply, zero_mul, zero_smul, add_zero]
  · rintro u p (hp | hp)
    · rw [shearDiffeo_apply, shearBump_of_le (by linarith), mul_zero, zero_smul, add_zero]
    · rw [shearDiffeo_apply, shearBump_of_ge (le_trans (by norm_num) hp), mul_zero, zero_smul,
        add_zero]

/-- A translate of a link with at least one component by a nonzero vector is not the link. -/
theorem Link.exists_add_notMem_carrier
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) : ∃ x ∈ L.carrier, x + e ∉ L.carrier := by
  have hne : L.carrier.Nonempty := ⟨L 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  obtain ⟨x, hx, hmax⟩ := L.isCompact_carrier.exists_isMaxOn hne
    (f := fun y => inner ℝ e y) (by fun_prop)
  refine ⟨x, hx, fun hxe => ?_⟩
  have h1 : inner ℝ e (x + e) ≤ inner ℝ e x := hmax hxe
  rw [inner_add_right, real_inner_self_eq_norm_sq] at h1
  have h2 : 0 < ‖e‖ := norm_pos_iff.2 he
  exact h1.not_gt (lt_add_of_pos_right _ (pow_pos h2 _))

/-- The sheared cylinder over a link with at least one component, for a nonzero vector, is not
the cylinder. -/
theorem shearedCylinder_carrier_ne
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    (LinkCobordism.cylinder L).carrier ≠ (shearedCylinder L e).carrier := by
  obtain ⟨x, hx, hxe⟩ := L.exists_add_notMem_carrier he
  intro h
  have h1 : (x + e, (1 / 2 : ℝ)) ∈ (shearedCylinder L e).carrier := by
    refine ⟨(x, 1 / 2), hx, ?_⟩
    rw [shearDiffeo_apply, shearBump_half, one_mul, one_smul]
  rw [← h] at h1
  exact hxe h1

section Angle

/-- Two angles at distance less than `π` with the same cosine and sine are equal. -/
theorem angle_eq_of_cos_eq_of_sin_eq {x y : ℝ} (h : |x - y| < Real.pi)
    (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) : x = y := by
  have h0 : Real.sin (x - y) = 0 := by
    rw [Real.sin_sub, hc, hs]
    exact sub_eq_zero.2 (mul_comm _ _)
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h).1 (abs_lt.1 h).2).1 h0
  linarith

/-- A point `(x, y)` of the unit circle has positive scalar product with one of the four points
`(±1, 0)`, `(0, ±1)` of the circle. -/
theorem exists_cos_sin_pos {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ₀ : ℝ, |θ₀| ≤ Real.pi ∧ 0 < x * Real.cos θ₀ + y * Real.sin θ₀ := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy x 0 with hx | hx | hx
  · exact ⟨Real.pi, by rw [abs_of_pos hpi], by simp; linarith⟩
  · rcases lt_or_ge 0 y with hy | hy
    · exact ⟨Real.pi / 2, by rw [abs_of_pos (by positivity)]; linarith, by simp; linarith⟩
    · have hy' : y < 0 := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [hx, hy'] at h
          norm_num at h
      exact ⟨-(Real.pi / 2), by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
        by simp; linarith⟩
  · exact ⟨0, by simp [hpi.le], by simp; linarith⟩

/-- The angle of a point of the unit circle seen from a direction with which it has positive
scalar product. -/
theorem cos_sin_add_arcsin {x y θ₀ : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (hpos : 0 < x * Real.cos θ₀ + y * Real.sin θ₀) :
    Real.cos (θ₀ + Real.arcsin (y * Real.cos θ₀ - x * Real.sin θ₀)) = x ∧
      Real.sin (θ₀ + Real.arcsin (y * Real.cos θ₀ - x * Real.sin θ₀)) = y ∧
      |Real.arcsin (y * Real.cos θ₀ - x * Real.sin θ₀)| < Real.pi / 2 := by
  set c := x * Real.cos θ₀ + y * Real.sin θ₀ with hc
  set s := y * Real.cos θ₀ - x * Real.sin θ₀ with hs
  have h1 := Real.cos_sq_add_sin_sq θ₀
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs]
    linear_combination (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) * h + h1
  have hs1 : -1 < s := by nlinarith
  have hs2 : s < 1 := by nlinarith
  have hcos : Real.cos (Real.arcsin s) = c := by
    rw [Real.cos_arcsin, show 1 - s ^ 2 = c ^ 2 from sub_eq_iff_eq_add.2 hcs.symm, Real.sqrt_sq
        hpos.le]
  have hsin : Real.sin (Real.arcsin s) = s := Real.sin_arcsin hs1.le hs2.le
  refine ⟨?_, ?_, abs_lt.2 ⟨Real.neg_pi_div_two_lt_arcsin.2 hs1, Real.arcsin_lt_pi_div_two.2 hs2⟩⟩
  · rw [Real.cos_add, hcos, hsin, hc, hs]
    linear_combination x * h1
  · rw [Real.sin_add, hcos, hsin, hc, hs]
    linear_combination y * h1

/-- For an angle `θ` at distance less than `π / 2` from `θ₀`, the direction `θ₀` has positive
scalar product with the point of angle `θ`, and the angle is recovered by an arc sine. -/
theorem arcsin_cos_sin_sub {θ θ₀ : ℝ} (h : |θ - θ₀| < Real.pi / 2) :
    0 < Real.cos θ * Real.cos θ₀ + Real.sin θ * Real.sin θ₀ ∧
      θ₀ + Real.arcsin (Real.sin θ * Real.cos θ₀ - Real.cos θ * Real.sin θ₀) = θ := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  constructor
  · rw [← Real.cos_sub]
    exact Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  · rw [← Real.sin_sub, Real.arcsin_sin h1.le h2.le]
    ring

end Angle

section Torus

/-- The torus `S¹ × S¹` in `ℝ³ × ℝ = ℝ² × ℝ²`: the product of the unit circle of the first two
coordinates and of the circle of radius `1 / 4` around `(0, 1 / 2)` in the last two. -/
def torusCarrier : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | p.1 0 ^ 2 + p.1 1 ^ 2 = 1 ∧ p.1 2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16}

/-- The parametrization `(θ, φ) ↦ (cos θ, sin θ, cos φ / 4, 1 / 2 + sin φ / 4)` of the torus. -/
noncomputable def torusMap (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (Real.cos q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin q.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      (Real.cos q.2 / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
    1 / 2 + Real.sin q.2 / 4)

/-- The pair of fields of forms `(x₀ dx₁ - x₁ dx₀, x₂ dt - (t - 1 / 2) dx₂)`, which orients the
torus. -/
noncomputable def torusCoframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) :=
  (p.1 0 • (EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) -
      p.1 1 • (EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ),
    p.1 2 • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ -
      (p.2 - 1 / 2) • (EuclideanSpace.proj (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))

theorem torusMap_fst_zero (q : ℝ × ℝ) : (torusMap q).1 0 = Real.cos q.1 := by simp [torusMap]

theorem torusMap_fst_one (q : ℝ × ℝ) : (torusMap q).1 1 = Real.sin q.1 := by simp [torusMap]

theorem torusMap_fst_two (q : ℝ × ℝ) : (torusMap q).1 2 = Real.cos q.2 / 4 := by
  simp [torusMap]

theorem torusMap_snd (q : ℝ × ℝ) : (torusMap q).2 = 1 / 2 + Real.sin q.2 / 4 := rfl

theorem torusMap_mem (q : ℝ × ℝ) : torusMap q ∈ torusCarrier := by
  refine ⟨?_, ?_⟩
  · rw [torusMap_fst_zero, torusMap_fst_one]
    exact Real.cos_sq_add_sin_sq q.1
  · rw [torusMap_fst_two, torusMap_snd]
    linear_combination (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq q.2

theorem contDiff_torusMap : ContDiff ℝ ∞ torusMap := by
  unfold torusMap
  fun_prop

/-- A point of `ℝ³ × ℝ` is determined by its four coordinates. -/
theorem prod_euclidean_ext {p p' : EuclideanSpace ℝ (Fin 3) × ℝ} (h0 : p.1 0 = p'.1 0)
    (h1 : p.1 1 = p'.1 1) (h2 : p.1 2 = p'.1 2) (h3 : p.2 = p'.2) : p = p' := by
  refine Prod.ext ?_ h3
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The derivative of the parametrization of the torus. -/
theorem hasFDerivAt_torusMap (q : ℝ × ℝ) :
    HasFDerivAt torusMap
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (-Real.sin q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              Real.cos q.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            ((-Real.sin q.2 / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).prod
        ((Real.cos q.2 / 4) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have ha : HasDerivAt (fun θ : ℝ => Real.cos θ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (-Real.sin q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos q.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) q.1 :=
    ((Real.hasDerivAt_cos q.1).smul_const _).add ((Real.hasDerivAt_sin q.1).smul_const _)
  have hb : HasDerivAt (fun φ : ℝ => (Real.cos φ / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ((-Real.sin q.2 / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) q.2 :=
    ((Real.hasDerivAt_cos q.2).div_const 4).smul_const _
  have hh : HasDerivAt (fun φ : ℝ => 1 / 2 + Real.sin φ / 4) (Real.cos q.2 / 4) q.2 :=
    ((Real.hasDerivAt_sin q.2).div_const 4).const_add _
  have h1 := ha.hasFDerivAt.comp q (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
  have h2 := hb.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have h3 := hh.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  refine ((h1.add h2).prodMk h3).congr_fderiv (ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_)
  · simp
  · simp [mul_comm]

theorem fderiv_torusMap_fst (q : ℝ × ℝ) :
    fderiv ℝ torusMap q (1, 0) =
      (-Real.sin q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.cos q.1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), 0) := by
  rw [(hasFDerivAt_torusMap q).fderiv]
  simp

theorem fderiv_torusMap_snd (q : ℝ × ℝ) :
    fderiv ℝ torusMap q (0, 1) =
      ((-Real.sin q.2 / 4) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), Real.cos q.2 / 4) := by
  rw [(hasFDerivAt_torusMap q).fderiv]
  simp

/-- The exterior product of the pair of forms of the torus is `1 / 16` on the frame of the two
partial derivatives of its parametrization. -/
theorem wedge_torusCoframe (q : ℝ × ℝ) :
    wedge (torusCoframe (torusMap q)) (fderiv ℝ torusMap q (1, 0)) (fderiv ℝ torusMap q (0, 1)) =
      1 / 16 := by
  rw [fderiv_torusMap_fst, fderiv_torusMap_snd]
  simp only [wedge, torusCoframe, torusMap_fst_zero, torusMap_fst_one, torusMap_fst_two,
    torusMap_snd]
  simp
  linear_combination (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq q.1 * (Real.cos q.2 ^ 2 +
    Real.sin q.2 ^ 2) + (1 / 16 : ℝ) * Real.cos_sq_add_sin_sq q.2

/-- The two angles of a point of the torus, measured from the directions `θ₀` and `φ₀`. -/
noncomputable def torusAngles (θ₀ φ₀ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ × ℝ :=
  (θ₀ + Real.arcsin (p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀),
    φ₀ + Real.arcsin (4 * (p.2 - 1 / 2) * Real.cos φ₀ - 4 * p.1 2 * Real.sin φ₀))

theorem continuous_torusAngles (θ₀ φ₀ : ℝ) : Continuous (torusAngles θ₀ φ₀) := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
  unfold torusAngles
  exact (continuous_const.add (Real.continuous_arcsin.comp
      ((h1.mul continuous_const).sub (h0.mul continuous_const)))).prodMk
    (continuous_const.add (Real.continuous_arcsin.comp
      (((continuous_const.mul (continuous_snd.sub continuous_const)).mul continuous_const).sub
        ((continuous_const.mul h2).mul continuous_const))))

/-- On the open square of side `π` around `(θ₀, φ₀)`, the angles of the point of parameters `q`
are `q`. -/
theorem torusAngles_torusMap {θ₀ φ₀ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ×ˢ
      Set.Ioo (φ₀ - Real.pi / 2) (φ₀ + Real.pi / 2)) :
    0 < (torusMap q).1 0 * Real.cos θ₀ + (torusMap q).1 1 * Real.sin θ₀ ∧
      0 < 4 * (torusMap q).1 2 * Real.cos φ₀ + 4 * ((torusMap q).2 - 1 / 2) * Real.sin φ₀ ∧
      torusAngles θ₀ φ₀ (torusMap q) = q := by
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hq
  obtain ⟨hθ1, hθ2⟩ := arcsin_cos_sin_sub (θ := q.1) (θ₀ := θ₀) (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 a1,
      sub_lt_iff_lt_add'.2 a2⟩)
  obtain ⟨hφ1, hφ2⟩ := arcsin_cos_sin_sub (θ := q.2) (θ₀ := φ₀) (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 b1,
      sub_lt_iff_lt_add'.2 b2⟩)
  have e1 : 4 * (torusMap q).1 2 = Real.cos q.2 := by rw [torusMap_fst_two]; ring
  have e2 : 4 * ((torusMap q).2 - 1 / 2) = Real.sin q.2 := by rw [torusMap_snd]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [torusMap_fst_zero, torusMap_fst_one]
    exact hθ1
  · rw [e1, e2]
    exact hφ1
  · unfold torusAngles
    rw [e1, e2, torusMap_fst_zero, torusMap_fst_one, hθ2, hφ2]

/-- A point of the torus that has positive scalar products with the directions `θ₀` and `φ₀` is
the point of the parameters given by its angles, which lie in the open square of side `π` around
`(θ₀, φ₀)`. -/
theorem torusMap_torusAngles {θ₀ φ₀ : ℝ} {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ torusCarrier) (h1 : 0 < p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀)
    (h2 : 0 < 4 * p.1 2 * Real.cos φ₀ + 4 * (p.2 - 1 / 2) * Real.sin φ₀) :
    torusMap (torusAngles θ₀ φ₀ p) = p ∧
      torusAngles θ₀ φ₀ p ∈ Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ×ˢ
        Set.Ioo (φ₀ - Real.pi / 2) (φ₀ + Real.pi / 2) := by
  obtain ⟨hp1, hp2⟩ := hp
  have hp2' : (4 * p.1 2) ^ 2 + (4 * (p.2 - 1 / 2)) ^ 2 = 1 := by linear_combination 16 * hp2
  obtain ⟨c1, s1, a1⟩ := cos_sin_add_arcsin hp1 h1
  obtain ⟨c2, s2, a2⟩ := cos_sin_add_arcsin hp2' h2
  obtain ⟨a11, a12⟩ := abs_lt.1 a1
  obtain ⟨a21, a22⟩ := abs_lt.1 a2
  refine ⟨prod_euclidean_ext ?_ ?_ ?_ ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [torusMap_fst_zero]
    exact c1
  · rw [torusMap_fst_one]
    exact s1
  · rw [torusMap_fst_two]
    show Real.cos (φ₀ + Real.arcsin (4 * (p.2 - 1 / 2) * Real.cos φ₀ - 4 * p.1 2 * Real.sin φ₀)) / 4
      = p.1 2
    rw [c2]
    ring
  · rw [torusMap_snd]
    show 1 / 2 + Real.sin (φ₀ + Real.arcsin (4 * (p.2 - 1 / 2) * Real.cos φ₀ -
      4 * p.1 2 * Real.sin φ₀)) / 4 = p.2
    rw [s2]
    ring
  · show θ₀ - Real.pi / 2 < θ₀ + Real.arcsin (p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀)
    linarith
  · show θ₀ + Real.arcsin (p.1 1 * Real.cos θ₀ - p.1 0 * Real.sin θ₀) < θ₀ + Real.pi / 2
    linarith
  · show φ₀ - Real.pi / 2 <
      φ₀ + Real.arcsin (4 * (p.2 - 1 / 2) * Real.cos φ₀ - 4 * p.1 2 * Real.sin φ₀)
    linarith
  · show φ₀ + Real.arcsin (4 * (p.2 - 1 / 2) * Real.cos φ₀ - 4 * p.1 2 * Real.sin φ₀) <
      φ₀ + Real.pi / 2
    exact add_lt_add_of_le_of_lt le_rfl a22

/-- The parametrization of the torus is a positive parametrization on every open square of side
`π`. -/
theorem isPositiveChart_torusMap (θ₀ φ₀ : ℝ) :
    IsPositiveChart torusCarrier torusCoframe
      (Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ×ˢ
        Set.Ioo (φ₀ - Real.pi / 2) (φ₀ + Real.pi / 2)) torusMap := by
  refine ⟨isOpen_Ioo.prod isOpen_Ioo, contDiff_torusMap.contDiffOn, ?_, ?_, ?_⟩
  · intro q hq q' hq' h
    rw [← (torusAngles_torusMap hq).2.2, ← (torusAngles_torusMap hq').2.2, h]
  · intro V' hV' hV'o
    have hc1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀ :=
      (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst).mul
        continuous_const).add
        (((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst).mul continuous_const)
    have hc2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
        4 * p.1 2 * Real.cos φ₀ + 4 * (p.2 - 1 / 2) * Real.sin φ₀ :=
      ((continuous_const.mul
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst)).mul
          continuous_const).add
        ((continuous_const.mul (continuous_snd.sub continuous_const)).mul continuous_const)
    refine ⟨{p | 0 < p.1 0 * Real.cos θ₀ + p.1 1 * Real.sin θ₀} ∩
        ({p | 0 < 4 * p.1 2 * Real.cos φ₀ + 4 * (p.2 - 1 / 2) * Real.sin φ₀} ∩
          torusAngles θ₀ φ₀ ⁻¹' V'),
      (isOpen_lt continuous_const hc1).inter
        ((isOpen_lt continuous_const hc2).inter (hV'o.preimage (continuous_torusAngles θ₀ φ₀))),
      ?_⟩
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k1, k2, k3⟩ := torusAngles_torusMap (hV' hq)
      refine ⟨torusMap_mem q, k1, k2, ?_⟩
      show torusAngles θ₀ φ₀ (torusMap q) ∈ V'
      rw [k3]
      exact hq
    · rintro ⟨hp, k1, k2, k3⟩
      exact ⟨_, k3, (torusMap_torusAngles hp k1 k2).1⟩
  · intro q _
    rw [wedge_torusCoframe]
    norm_num

/-- The empty link has no point. -/
theorem notMem_carrier_of_fin_zero
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (x : EuclideanSpace ℝ (Fin 3)) : x ∉ L.carrier := by
  intro hx
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
  exact i.elim0

/-- The empty link cobordism, from the empty link to itself. -/
noncomputable def emptyCobordism : LinkCobordism (unlink 0) (unlink 0) where
  carrier := ∅
  coframe _ := (0, 0)
  exists_chart' := fun _ hp => hp.elim
  isCompact' := by simp
  bottom' := ⟨1, one_pos, fun _ _ =>
    ⟨fun x => ⟨False.elim, fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩
  top' := ⟨1, one_pos, fun _ _ =>
    ⟨fun x => ⟨False.elim, fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩, fun i => i.elim0⟩⟩

theorem isClosed_torusCarrier : IsClosed torusCarrier := by
  have h0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst
  have h1 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst
  have h2 : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst
  exact (isClosed_eq ((h0.pow 2).add (h1.pow 2)) continuous_const).inter
    (isClosed_eq ((h2.pow 2).add ((continuous_snd.sub continuous_const).pow 2)) continuous_const)

/-- Every point of the torus lies in a positive parametrization, at parameters of absolute value
less than `2π`. -/
theorem exists_torusMap_eq {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ torusCarrier) :
    ∃ θ₀ φ₀ : ℝ, ∃ q ∈ Set.Ioo (θ₀ - Real.pi / 2) (θ₀ + Real.pi / 2) ×ˢ
        Set.Ioo (φ₀ - Real.pi / 2) (φ₀ + Real.pi / 2),
      torusMap q = p ∧ |q.1| ≤ 2 * Real.pi ∧ |q.2| ≤ 2 * Real.pi := by
  have hp2' : (4 * p.1 2) ^ 2 + (4 * (p.2 - 1 / 2)) ^ 2 = 1 := by linear_combination 16 * hp.2
  obtain ⟨θ₀, hθ₀, h1⟩ := exists_cos_sin_pos hp.1
  obtain ⟨φ₀, hφ₀, h2⟩ := exists_cos_sin_pos hp2'
  obtain ⟨he, hm⟩ := torusMap_torusAngles hp h1 h2
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hm
  have hpi := Real.pi_pos
  obtain ⟨t1, t2⟩ := abs_le.1 hθ₀
  obtain ⟨f1, f2⟩ := abs_le.1 hφ₀
  exact ⟨θ₀, φ₀, _, ⟨⟨a1, a2⟩, b1, b2⟩, he, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The torus `S¹ × S¹` in `ℝ³ × (0, 1)`, a closed surface, as a link cobordism from the empty
link to itself. -/
noncomputable def torusCobordism : LinkCobordism (unlink 0) (unlink 0) where
  carrier := torusCarrier
  coframe := torusCoframe
  exists_chart' := fun p hp =>
    let ⟨θ₀, φ₀, q, hq, he, _⟩ := exists_torusMap_eq hp
    ⟨_, torusMap, isPositiveChart_torusMap θ₀ φ₀, q, hq, he⟩
  isCompact' := by
    have hK : IsCompact (torusMap '' (Set.Icc (-(2 * Real.pi)) (2 * Real.pi) ×ˢ
        Set.Icc (-(2 * Real.pi)) (2 * Real.pi))) :=
      (isCompact_Icc.prod isCompact_Icc).image contDiff_torusMap.continuous
    refine hK.of_isClosed_subset (isClosed_torusCarrier.inter ?_) ?_
    · exact (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)
    · rintro p ⟨hp, -⟩
      obtain ⟨θ₀, φ₀, q, -, he, h1, h2⟩ := exists_torusMap_eq hp
      exact ⟨q, ⟨abs_le.1 h1, abs_le.1 h2⟩, he⟩
  bottom' := ⟨1 / 4, by norm_num, fun t ht =>
    ⟨fun x => ⟨fun hx => by
      have h2 : x 2 ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 := hx.2
      nlinarith [sq_nonneg (x 2)], fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩,
      fun i => i.elim0⟩⟩
  top' := ⟨1 / 4, by norm_num, fun t ht =>
    ⟨fun x => ⟨fun hx => by
      have h2 : x 2 ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 := hx.2
      nlinarith [sq_nonneg (x 2)], fun hx => (notMem_carrier_of_fin_zero _ x hx).elim⟩,
      fun i => i.elim0⟩⟩

/-- The torus lies strictly between the heights `0` and `1`: it is the whole surface of its
cobordism. -/
theorem torusCobordism_surface : torusCobordism.surface = torusCarrier := by
  refine Set.Subset.antisymm Set.inter_subset_left fun p hp => ⟨hp, ?_⟩
  have h2 : p.1 2 ^ 2 + (p.2 - 1 / 2) ^ 2 = 1 / 16 := hp.2
  constructor
  · show 0 ≤ p.2
    nlinarith [sq_nonneg (p.1 2)]
  · show p.2 ≤ 1
    nlinarith [sq_nonneg (p.1 2)]

theorem torusCarrier_nonempty : torusCarrier.Nonempty := ⟨_, torusMap_mem (0, 0)⟩

end Torus

end Knot
