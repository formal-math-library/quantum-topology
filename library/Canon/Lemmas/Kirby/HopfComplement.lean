/-
The complement of the complex Hopf link is a torus times an interval; its group is `ℤ × ℤ`.
-/
import Canon.Knot.Complement
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Kirby.HopfTubeWinding

/-!
# The complement of the complex Hopf link

The complex Hopf link consists of the great circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of
the unit sphere of `ℝ⁴ = ℂ²`.  A point `(z, w)` of the sphere lies off both circles exactly when
`z ≠ 0` and `w ≠ 0`; it is then `(√(1 - ρ²) v, ρ u)` for unique `u`, `v` on the unit circle and
a unique `ρ` with `0 < ρ < 1`.  So the complement of the link is the product of a torus and an
open interval, and its fundamental group is `ℤ × ℤ`; in particular it is commutative.

## Main definitions and results

* `Kirby.mem_complement_complexHopf_iff`: the points of the complement.
* `Kirby.hopfHomeomorph`: the homeomorphism of the complement of the complex Hopf link with
  `(Circle × Circle) × (0, 1)`.
* `Kirby.pathConnectedSpace_complement_complexHopf`: the complement is path connected.
* `Kirby.hopfGroupEquiv`: the group of the Hopf link is `ℤ × ℤ`.
* `Kirby.commutator_fundamentalGroup_complement_complexHopf`: its commutator subgroup is
  trivial.
-/

open Metric Knot Knot.SphereTube

noncomputable section

namespace Kirby

/-- A point of the 3-sphere lies in the complement of the complex Hopf link exactly when neither
it nor its image under the exchange of the two complex coordinates lies on the great circle
`x 2 = x 3 = 0`: neither of its two complex coordinates vanishes. -/
theorem mem_complement_complexHopf_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ complexHopf.complement ↔ x ∉ Sphere3.greatCircle ∧ swapSphere x ∉ Sphere3.greatCircle := by
  rw [Link.mem_complement, ← mem_range_complexHopf_one_iff]
  have h0 : x ∉ Sphere3.greatCircle ↔ x ∉ Set.range (complexHopf 0) := by
    rw [range_complexHopf_zero]
  rw [h0]
  constructor
  · exact fun h => ⟨fun ⟨t, ht⟩ => h 0 t ht, fun ⟨t, ht⟩ => h 1 t ht⟩
  · rintro ⟨h0, h1⟩ i t hx
    revert i
    exact Fin.forall_fin_two.2 ⟨fun hx => h0 ⟨t, hx⟩, fun hx => h1 ⟨t, hx⟩⟩

/-- The inclusion of the complement of the complex Hopf link into the complement of the great
circle `x 2 = x 3 = 0`. -/
def toCompl₀ : C(↥complexHopf.complement, ↥(Sphere3.greatCircleᶜ)) where
  toFun x := ⟨x.1, ((mem_complement_complexHopf_iff x.1).1 x.2).1⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The exchange of the two complex coordinates, from the complement of the complex Hopf link to
the complement of the great circle `x 2 = x 3 = 0`. -/
def toCompl₁ : C(↥complexHopf.complement, ↥(Sphere3.greatCircleᶜ)) where
  toFun x := ⟨swapSphere x.1, ((mem_complement_complexHopf_iff x.1).1 x.2).2⟩
  continuous_toFun := Continuous.subtype_mk (swapSphere.continuous.comp continuous_subtype_val) _

/-- The direction of the second complex coordinate of a point of the complement of the complex
Hopf link. -/
def dir₀ : C(↥complexHopf.complement, Circle) := Sphere3.toCircle.comp toCompl₀

/-- The direction of the first complex coordinate of a point of the complement of the complex
Hopf link. -/
def dir₁ : C(↥complexHopf.complement, Circle) := Sphere3.toCircle.comp toCompl₁

/-- The norm of the second complex coordinate of a point of the complement of the complex Hopf
link. -/
def rad₀ (x : complexHopf.complement) : ℝ := Sphere3.radius (toCompl₀ x)

/-- The norm of the first complex coordinate of a point of the complement of the complex Hopf
link. -/
def rad₁ (x : complexHopf.complement) : ℝ := Sphere3.radius (toCompl₁ x)

/-- The norm of the second complex coordinate is positive on the complement of the complex Hopf
link. -/
theorem rad₀_pos (x : complexHopf.complement) : 0 < rad₀ x := Sphere3.radius_pos _

/-- The norm of the first complex coordinate is positive on the complement of the complex Hopf link.
-/
theorem rad₁_pos (x : complexHopf.complement) : 0 < rad₁ x := Sphere3.radius_pos _

/-- The third real coordinate of `toCompl₁ x` is the first real coordinate of `x`. -/
theorem toCompl₁_two (x : complexHopf.complement) : (toCompl₁ x).1.1 2 = x.1.1 0 := by
  show (swapSphere x.1 : EuclideanSpace ℝ (Fin 4)) 2 = _
  rw [coe_swapSphere]
  rfl

/-- The fourth real coordinate of `toCompl₁ x` is the second real coordinate of `x`. -/
theorem toCompl₁_three (x : complexHopf.complement) : (toCompl₁ x).1.1 3 = x.1.1 1 := by
  show (swapSphere x.1 : EuclideanSpace ℝ (Fin 4)) 3 = _
  rw [coe_swapSphere]
  rfl

/-- The squares of the norms of the two complex coordinates of a point of the 3-sphere add up
to `1`. -/
theorem rad₀_sq_add_rad₁_sq (x : complexHopf.complement) : rad₀ x ^ 2 + rad₁ x ^ 2 = 1 := by
  have h0 : rad₀ x ^ 2 = x.1.1 2 ^ 2 + x.1.1 3 ^ 2 := Sphere3.radius_sq _
  have h1 : rad₁ x ^ 2 = x.1.1 0 ^ 2 + x.1.1 1 ^ 2 := by
    have h := Sphere3.radius_sq (toCompl₁ x)
    rwa [toCompl₁_two, toCompl₁_three] at h
  have h := Sphere3.norm_sq_eq x.1.1
  have hn : ‖(x.1.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.1.2
  rw [hn] at h
  linarith

/-- The norm of the second complex coordinate is less than `1` on the complement of the complex Hopf
link. -/
theorem rad₀_lt_one (x : complexHopf.complement) : rad₀ x < 1 := by
  have h := rad₀_sq_add_rad₁_sq x
  have h1 := rad₁_pos x
  have h0 := rad₀_pos x
  nlinarith

/-- On the complement of the complex Hopf link the norm of the first complex coordinate is
determined by that of the second. -/
theorem rad₁_eq (x : complexHopf.complement) : rad₁ x = Real.sqrt (1 - rad₀ x ^ 2) := by
  have h := rad₀_sq_add_rad₁_sq x
  rw [← Real.sqrt_sq (rad₁_pos x).le]
  congr 1
  linarith

/-- The second complex coordinate of a point of the complement of the complex Hopf link is its
norm times its direction. -/
theorem coord₀ (x : complexHopf.complement) :
    (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (rad₀ x : ℝ) * (dir₀ x : ℂ) :=
  Sphere3.coord_eq_radius_mul_toCircle (toCompl₀ x)

/-- The first complex coordinate of a point of the complement of the complex Hopf link is its
norm times its direction. -/
theorem coord₁ (x : complexHopf.complement) :
    (⟨x.1.1 0, x.1.1 1⟩ : ℂ) = (rad₁ x : ℝ) * (dir₁ x : ℂ) := by
  have h := Sphere3.coord_eq_radius_mul_toCircle (toCompl₁ x)
  rwa [toCompl₁_two, toCompl₁_three] at h

/-- A point of the complement of the great circle whose last two coordinates are `c u`, with
`c > 0` and `u` on the unit circle, has direction `u` and radius `c`. -/
theorem _root_.Sphere3.toCircle_eq_and_radius_eq (x : ↥(Sphere3.greatCircleᶜ)) {c : ℝ}
    (hc : 0 < c) (u : Circle) (h : (⟨x.1.1 2, x.1.1 3⟩ : ℂ) = (c : ℝ) * (u : ℂ)) :
    Sphere3.toCircle x = u ∧ Sphere3.radius x = c := by
  have h1 := Sphere3.coord_eq_radius_mul_toCircle x
  rw [h] at h1
  have h2 : c = Sphere3.radius x := by
    have h3 := congrArg norm h1
    rwa [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Circle.norm_coe,
      Circle.norm_coe, mul_one, mul_one, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (Sphere3.radius_pos x).le] at h3
  refine ⟨?_, h2.symm⟩
  apply Circle.ext
  rw [h2] at h1
  exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Sphere3.radius_pos x).ne') h1).symm

/-- The point of the 3-sphere with complex coordinates `(√(1 - ρ²) v, ρ u)`, for `u`, `v` on the
unit circle and `0 < ρ < 1`. -/
def hopfPoint (p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[Real.sqrt (1 - (p.2 : ℝ) ^ 2) * (p.1.2 : ℂ).re,
      Real.sqrt (1 - (p.2 : ℝ) ^ 2) * (p.1.2 : ℂ).im,
      (p.2 : ℝ) * (p.1.1 : ℂ).re, (p.2 : ℝ) * (p.1.1 : ℂ).im], by
    have h1 := Sphere3.re_sq_add_im_sq p.1.1
    have h2 := Sphere3.re_sq_add_im_sq p.1.2
    have h3 : 0 ≤ 1 - (p.2 : ℝ) ^ 2 := by
      have := p.2.2.1
      have := p.2.2.2
      nlinarith
    have h4 := Real.sq_sqrt h3
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      Sphere3.norm_sq_eq]
    simp only [Matrix.cons_val]
    nlinarith⟩

/-- The point `(√(1 - ρ²) v, ρ u)` lies off the complex Hopf link. -/
theorem hopfPoint_mem (p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1) :
    hopfPoint p ∈ complexHopf.complement := by
  have h1 := Sphere3.re_sq_add_im_sq p.1.1
  have h2 := Sphere3.re_sq_add_im_sq p.1.2
  have hρ0 : (0 : ℝ) < p.2 := p.2.2.1
  have hρ1 : (p.2 : ℝ) < 1 := p.2.2.2
  have h3 : 0 < Real.sqrt (1 - (p.2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  rw [mem_complement_complexHopf_iff]
  constructor
  · rintro ⟨ha, hb⟩
    have ha' : (p.2 : ℝ) * (p.1.1 : ℂ).re = 0 := ha
    have hb' : (p.2 : ℝ) * (p.1.1 : ℂ).im = 0 := hb
    have e1 : (p.1.1 : ℂ).re = 0 := (mul_eq_zero.1 ha').resolve_left hρ0.ne'
    have e2 : (p.1.1 : ℂ).im = 0 := (mul_eq_zero.1 hb').resolve_left hρ0.ne'
    rw [e1, e2] at h1
    norm_num at h1
  · rintro ⟨ha, hb⟩
    rw [coe_swapSphere] at ha hb
    have ha' : Real.sqrt (1 - (p.2 : ℝ) ^ 2) * (p.1.2 : ℂ).re = 0 := ha
    have hb' : Real.sqrt (1 - (p.2 : ℝ) ^ 2) * (p.1.2 : ℂ).im = 0 := hb
    have e1 : (p.1.2 : ℂ).re = 0 := (mul_eq_zero.1 ha').resolve_left h3.ne'
    have e2 : (p.1.2 : ℂ).im = 0 := (mul_eq_zero.1 hb').resolve_left h3.ne'
    rw [e1, e2] at h2
    norm_num at h2

/-- The second complex coordinate of the point `(√(1 - ρ²) v, ρ u)` has direction `u` and norm
`ρ`. -/
theorem dir₀_rad₀_hopfPoint (p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1) :
    dir₀ ⟨hopfPoint p, hopfPoint_mem p⟩ = p.1.1 ∧ rad₀ ⟨hopfPoint p, hopfPoint_mem p⟩ = p.2 :=
  Sphere3.toCircle_eq_and_radius_eq _ p.2.2.1 p.1.1 (by
    show (⟨(hopfPoint p).1 2, (hopfPoint p).1 3⟩ : ℂ) = _
    apply Complex.ext <;> simp [hopfPoint])

/-- The first complex coordinate of the point `(√(1 - ρ²) v, ρ u)` has direction `v`. -/
theorem dir₁_hopfPoint (p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1) :
    dir₁ ⟨hopfPoint p, hopfPoint_mem p⟩ = p.1.2 := by
  have hρ0 : (0 : ℝ) < p.2 := p.2.2.1
  have hρ1 : (p.2 : ℝ) < 1 := p.2.2.2
  have h3 : 0 < Real.sqrt (1 - (p.2 : ℝ) ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  refine (Sphere3.toCircle_eq_and_radius_eq _ h3 p.1.2 ?_).1
  show (⟨(swapSphere (hopfPoint p) : EuclideanSpace ℝ (Fin 4)) 2,
    (swapSphere (hopfPoint p) : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = _
  rw [coe_swapSphere]
  apply Complex.ext <;> simp [hopfPoint]

/-- **The complement of the Hopf link is a torus times an interval.**  A point of the complement
of the complex Hopf link goes to the directions of its second and of its first complex
coordinate and the norm of the second one. -/
def hopfHomeomorph : complexHopf.complement ≃ₜ (Circle × Circle) × Set.Ioo (0 : ℝ) 1 where
  toFun x := ((dir₀ x, dir₁ x), ⟨rad₀ x, rad₀_pos x, rad₀_lt_one x⟩)
  invFun p := ⟨hopfPoint p, hopfPoint_mem p⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have h0 := coord₀ x
    have h1 := coord₁ x
    have e0 := congrArg Complex.re h0
    have e1 := congrArg Complex.im h0
    have e2 := congrArg Complex.re h1
    have e3 := congrArg Complex.im h1
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at e0 e1 e2 e3
    have hr := rad₁_eq x
    ext i
    fin_cases i
    · show Real.sqrt (1 - rad₀ x ^ 2) * (dir₁ x : ℂ).re = x.1.1 0
      rw [← hr, ← e2]
    · show Real.sqrt (1 - rad₀ x ^ 2) * (dir₁ x : ℂ).im = x.1.1 1
      rw [← hr, ← e3]
    · show rad₀ x * (dir₀ x : ℂ).re = x.1.1 2
      rw [← e0]
    · show rad₀ x * (dir₀ x : ℂ).im = x.1.1 3
      rw [← e1]
  right_inv p := by
    refine Prod.ext (Prod.ext (dir₀_rad₀_hopfPoint p).1 (dir₁_hopfPoint p)) (Subtype.ext ?_)
    exact (dir₀_rad₀_hopfPoint p).2
  continuous_toFun :=
    Continuous.prodMk (Continuous.prodMk dir₀.continuous dir₁.continuous)
      (Continuous.subtype_mk (Sphere3.continuous_radius.comp toCompl₀.continuous) _)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have h1 : Continuous fun p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1 => (p.1.1 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    have h2 : Continuous fun p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1 => (p.1.1 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))
    have h3 : Continuous fun p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1 => (p.1.2 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have h4 : Continuous fun p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1 => (p.1.2 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have h5 : Continuous fun p : (Circle × Circle) × Set.Ioo (0 : ℝ) 1 => (p.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    fun_prop

/-- The open unit interval is contractible. -/
theorem contractibleSpace_Ioo_zero_one : ContractibleSpace (Set.Ioo (0 : ℝ) 1) :=
  (convex_Ioo 0 1).contractibleSpace ⟨1 / 2, by norm_num, by norm_num⟩

/-- The complement of the complex Hopf link is path connected. -/
instance pathConnectedSpace_complement_complexHopf : PathConnectedSpace complexHopf.complement :=
  have := contractibleSpace_Ioo_zero_one
  hopfHomeomorph.symm.surjective.pathConnectedSpace hopfHomeomorph.symm.continuous

/-- **The group of the Hopf link.**  The fundamental group of the complement of the complex Hopf
link is `ℤ × ℤ`, at every base point: the group of the torus, the open interval being simply
connected. -/
def hopfGroupEquiv (x : complexHopf.complement) :
    FundamentalGroup complexHopf.complement x ≃* Multiplicative ℤ × Multiplicative ℤ :=
  have := contractibleSpace_Ioo_zero_one
  have : SimplyConnectedSpace (Set.Ioo (0 : ℝ) 1) := SimplyConnectedSpace.ofContractible _
  (MulEquiv.ofBijective (FundamentalGroup.map
      (hopfHomeomorph : C(complexHopf.complement, (Circle × Circle) × Set.Ioo (0 : ℝ) 1)) x)
    (FundamentalGroup.map_homeomorph_bijective hopfHomeomorph x)).trans
    ((FundamentalGroup.fstMulEquiv (X := Circle × Circle) (Y := Set.Ioo (0 : ℝ) 1)
        (dir₀ x, dir₁ x) (⟨rad₀ x, rad₀_pos x, rad₀_lt_one x⟩ : Set.Ioo (0 : ℝ) 1)).trans
      (FundamentalGroup.torusEquiv (dir₀ x) (dir₁ x)))

/-- The commutator subgroup of the group of the Hopf link is trivial: the group is abelian. -/
theorem commutator_fundamentalGroup_complement_complexHopf (x : complexHopf.complement) :
    commutator (FundamentalGroup complexHopf.complement x) = ⊥ := by
  rw [commutator_eq_bot_iff_center_eq_top, Subgroup.eq_top_iff']
  intro a
  rw [Subgroup.mem_center_iff]
  intro b
  apply (hopfGroupEquiv x).injective
  rw [map_mul, map_mul, mul_comm]

end Kirby
