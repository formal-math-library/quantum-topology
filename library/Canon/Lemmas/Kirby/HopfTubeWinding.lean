/-
Winding numbers of loops on the tubes of the complex Hopf link around its two components.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Kirby.HopfTube
import Canon.Lemmas.Knot.SphereTubeWinding

/-!
# Loops around the components of the complex Hopf link

The complex Hopf link consists of the great circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of
the 3-sphere.  The first one is the great circle `x 2 = x 3 = 0`, and the loops on the unit torus
of the first solid torus of `Kirby.hopfTube k` are loops on the `k` times twisted tube of
`Knot.SphereTube`, whose winding numbers around the first component are known.  The exchange of
the two complex coordinates carries the second component to the first one; it gives the winding
number of a loop around the second component, which counts how often the first complex
coordinate of the loop winds around the origin.  The loops are given by their points only.

## Main definitions and results

* `Kirby.range_complexHopf_zero`, `Kirby.hopfTube_zero_apply_of_norm_eq_one`: the first
  component is the great circle, and the unit torus around it is that of the twisted tube.
* `Kirby.coWinding`: the winding number around the second component, a homomorphism on the
  fundamental group of the complement of any set that contains this component.
* `Kirby.coWinding_injective`: it is injective on the complement of the component itself.
* `Kirby.coWinding_hopfTube_zero`, `Kirby.coWinding_hopfTube_one`: its values on the loops that
  run on the two solid tori of `Kirby.hopfTube k`.
-/

open Metric unitInterval Knot.SphereTube

noncomputable section

namespace Kirby

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `r` multiplies each point `w` by
the positive number `r / √(1 + |w|²)`. -/
theorem univBall_zero_apply {r : ℝ} (hr : 0 < r) (w : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) r w = ((r * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w := by
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) r w =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) r hr)
        (OpenPartialHomeomorph.univUnitBall (w : ℂ)) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos hr]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [vadd_eq_add, add_zero, Complex.real_smul]
  push_cast
  ring

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` fixes the unit circle. -/
theorem univBall_sqrt_two_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    OpenPartialHomeomorph.univBall (0 : ℂ) (√2) w = w := by
  rw [univBall_zero_apply (by positivity), hw]
  have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
  rw [h2, mul_inv_cancel₀ (by positivity)]
  simp

/-! ### The first component -/

/-- On the unit torus, the first solid torus of the tube `hopfTube k` is the `k` times twisted
tube of the great circle. -/
theorem hopfTube_zero_apply_of_norm_eq_one (k : ℤ) (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    hopfTube k 0 (t, w) = tubeMap k (t, w) := by
  apply Subtype.ext
  change hopfTubeFun k 0 (t, w) = tubeFun k (t, w)
  rw [hopfTubeFun_zero, univBall_sqrt_two_of_norm_eq_one hw]

/-- The image of the first component of the complex Hopf link is the great circle
`x 2 = x 3 = 0`. -/
theorem range_complexHopf_zero : Set.range (complexHopf 0) = Sphere3.greatCircle := by
  rw [← range_greatCircle 0]
  congr 1
  funext t
  exact complexHopf_zero t

/-! ### The second component -/

/-- The exchange of the two complex coordinates, as a homeomorphism of the 3-sphere. -/
def swapSphere :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := Manifold.sphereEquiv Manifold.swapPairs
  continuous_toFun := Continuous.subtype_mk
    (Manifold.swapPairs.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    (Manifold.swapPairs.symm.continuous.comp continuous_subtype_val) _

/-- The coordinates of the image of a point under the exchange of the two complex
coordinates. -/
theorem coe_swapSphere (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ((swapSphere x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[x.1 2, x.1 3, x.1 0, x.1 1] :=
  Manifold.swapPairs_apply x.1

/-- A point of the 3-sphere lies on the second component of the complex Hopf link exactly when
its image under the exchange of the two complex coordinates lies on the great circle
`x 2 = x 3 = 0`. -/
theorem mem_range_complexHopf_one_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Set.range (complexHopf 1) ↔ swapSphere x ∈ Sphere3.greatCircle := by
  rw [← range_greatCircle 0]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, Subtype.ext ?_⟩
    rw [coe_greatCircle, coe_swapSphere, coe_complexHopf_one]
    simp
  · rintro ⟨t, ht⟩
    refine ⟨t, Subtype.ext ?_⟩
    have h := congrArg Subtype.val ht
    rw [coe_greatCircle, coe_swapSphere] at h
    rw [coe_complexHopf_one]
    have hj := fun j : Fin 4 =>
      congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => (v : Fin 4 → ℝ)) h) j
    ext j
    fin_cases j
    · simpa using hj 2
    · simpa using hj 3
    · simpa using hj 0
    · simpa using hj 1

variable {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The exchange of the two complex coordinates, from the complement of a set that contains the
second component of the complex Hopf link to the complement of the great circle
`x 2 = x 3 = 0`. -/
def coComplMap (hA : Set.range (complexHopf 1) ⊆ A) : C(↥Aᶜ, ↥Sphere3.greatCircleᶜ) where
  toFun y := ⟨swapSphere y.1, fun h => y.2 (hA ((mem_range_complexHopf_one_iff y.1).2 h))⟩
  continuous_toFun := Continuous.subtype_mk (swapSphere.continuous.comp continuous_subtype_val) _

/-- The winding number around the second component of the complex Hopf link, for the loops in
the complement of a set that contains this component: the number of times that the first complex
coordinate of the loop winds around the origin. -/
def coWinding (hA : Set.range (complexHopf 1) ⊆ A) (x : ↥Aᶜ) :
    FundamentalGroup ↥Aᶜ x →* Multiplicative ℤ :=
  (Sphere3.groupEquivOfEq rfl (coComplMap hA x)).toMonoidHom.comp
    (FundamentalGroup.map (coComplMap hA) x)

/-- The winding number of a loop around the second component of the complex Hopf link, from a
polar form of its first two coordinates: if they are `ρ cos Θ` and `ρ sin Θ` along the loop, with
`ρ > 0` and `Θ` continuous, the winding number is `m` exactly when `Θ 1 = Θ 0 + m * 2π`. -/
theorem coWinding_eq_iff (hA : Set.range (complexHopf 1) ⊆ A) {x : ↥Aᶜ} (γ : Path x x)
    (Θ : C(I, ℝ)) (ρ : I → ℝ) (hρ : ∀ s, 0 < ρ s) (h0 : ∀ s, (γ s).1.1 0 = ρ s * Real.cos (Θ s))
    (h1 : ∀ s, (γ s).1.1 1 = ρ s * Real.sin (Θ s)) (m : ℤ) :
    coWinding hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m ↔ Θ 1 = Θ 0 + m * (2 * Real.pi) := by
  refine Sphere3.groupEquivOfEq_eq_iff rfl (γ.map (coComplMap hA).continuous) Θ ρ hρ
    (fun s => ?_) (fun s => ?_) m
  · rw [← h0 s]
    show (swapSphere (γ s).1).1 2 = _
    rw [coe_swapSphere]
    simp
  · rw [← h1 s]
    show (swapSphere (γ s).1).1 3 = _
    rw [coe_swapSphere]
    simp

/-- On the complement of the second component itself, the winding number is injective: the
fundamental group of this complement is infinite cyclic. -/
theorem coWinding_injective (x : ↥(Set.range (complexHopf 1))ᶜ) :
    Function.Injective (coWinding (subset_refl _) x) := by
  let h : ↥(Set.range (complexHopf 1))ᶜ ≃ₜ ↥Sphere3.greatCircleᶜ :=
    Homeomorph.subtype swapSphere fun y => not_congr (mem_range_complexHopf_one_iff y)
  have hb := (FundamentalGroup.map_homeomorph_bijective h x).1
  exact (Sphere3.groupEquivOfEq rfl _).injective.comp hb

/-- A loop in the complement of a set that contains the second component of the complex Hopf
link, running on the first solid torus of the tube `hopfTube k` with circle coordinate `Φ`,
winds `m` times around the second component as soon as `Φ` increases by `2πm` along the loop. -/
theorem coWinding_hopfTube_zero (k : ℤ) (hA : Set.range (complexHopf 1) ⊆ A) {x : ↥Aᶜ}
    (γ : Path x x) (Φ : C(I, ℝ)) (W : I → ℂ) (hγ : ∀ s : I, (γ s).1 = hopfTube k 0 (Φ s, W s))
    (m : ℤ) (hm : Φ 1 = Φ 0 + m * (2 * Real.pi)) :
    coWinding hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m := by
  refine (coWinding_eq_iff hA γ Φ
    (fun s => (rho (Φ s, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) (W s)))⁻¹)
    (fun s => inv_pos.2 (rho_pos _)) (fun s => ?_) (fun s => ?_) m).2 hm
  · rw [hγ s]
    show hopfTubeFun k 0 (Φ s, W s) 0 = _
    rw [hopfTubeFun_zero, tubeFun_apply_zero]
  · rw [hγ s]
    show hopfTubeFun k 0 (Φ s, W s) 1 = _
    rw [hopfTubeFun_zero, tubeFun_apply_one]

/-- A loop in the complement of a set that contains the second component of the complex Hopf
link, running on the unit torus of the second solid torus of the tube `hopfTube k` with disc
coordinate `e^{iΨ}`, winds `m` times around the second component as soon as `Ψ` increases by
`2πm` along the loop. -/
theorem coWinding_hopfTube_one (k : ℤ) (hA : Set.range (complexHopf 1) ⊆ A) {x : ↥Aᶜ}
    (γ : Path x x) (Φ : I → ℝ) (Ψ : C(I, ℝ))
    (hγ : ∀ s : I, (γ s).1 = hopfTube k 1 (Φ s, Complex.exp (Ψ s * Complex.I))) (m : ℤ)
    (hm : Ψ 1 = Ψ 0 + m * (2 * Real.pi)) :
    coWinding hA x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd m := by
  have hz : ∀ s : I, zCoord ((γ s).1 : EuclideanSpace ℝ (Fin 4)) =
      (((rho (Φ s, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2)
        (Complex.exp (Ψ s * Complex.I))))⁻¹ * (1 / 2 * (√2)⁻¹) : ℝ) : ℂ) *
        Complex.exp (Ψ s * Complex.I) := by
    intro s
    rw [hγ s]
    show zCoord (hopfTubeFun k 1 (Φ s, Complex.exp (Ψ s * Complex.I))) = _
    rw [hopfTubeFun_one, zCoord_coTubeFun]
    simp only
    rw [univBall_zero_apply (by norm_num), Complex.norm_exp_ofReal_mul_I]
    have h2 : (1 : ℝ) + 1 ^ 2 = 2 := by norm_num
    rw [h2]
    push_cast
    ring
  refine (coWinding_eq_iff hA γ Ψ
    (fun s => (rho (Φ s, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2)
      (Complex.exp (Ψ s * Complex.I))))⁻¹ * (1 / 2 * (√2)⁻¹))
    (fun s => mul_pos (inv_pos.2 (rho_pos _)) (by positivity)) (fun s => ?_) (fun s => ?_) m).2 hm
  · have h := congrArg Complex.re (hz s)
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
    exact h
  · have h := congrArg Complex.im (hz s)
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
    exact h

end Kirby
