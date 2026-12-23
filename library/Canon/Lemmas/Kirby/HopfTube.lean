/-
The complex Hopf link of the 3-sphere and tubes of both of its components.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Knot.IntFramed
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Analysis.ThinTube

/-!
# The complex Hopf link and its tubes

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`.  The complex Hopf link consists of the two great
circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})`.  The first one is the great circle of
`Knot.SphereTube`, with its `k` times twisted tubes `(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)`;
exchanging the two complex coordinates gives tubes `(t, w) ↦ (w, e^{it}) / √(1 + |w|²)` of the
second one.  Restricting the first tube to the disc `|w| < √2` and the second one to the disc
`|w| < 1/2`, and reparametrizing the discs by `ℂ`, gives two disjoint solid tori: a tube of the
whole link.  The reparametrization fixes `0` and `1` in the first disc, so the parallel of the
first component is the curve `t ↦ (e^{it}, e^{ikt}) / √2`, as for the tubes of `Knot.SphereTube`.

## Main definitions and results

* `Kirby.coTubeFun`: the tube `(t, w) ↦ (w, e^{it}) / √(1 + |w|²)` of the second great circle.
* `Kirby.complexHopf`: the complex Hopf link, a link with two components in the 3-sphere.
* `Kirby.hopfTube k`: the tube of the complex Hopf link whose first solid torus is twisted `k`
  times.
* `Kirby.corePair_hopfTube`: the first component and its parallel are the great circle and its
  parallel with respect to `Knot.SphereTube.tube k`.
-/

open scoped Manifold ContDiff
open Metric Knot.SphereTube

noncomputable section

namespace Kirby

/-- The first complex coordinate after the exchange of the two complex coordinates. -/
theorem zCoord_swapPairs (u : EuclideanSpace ℝ (Fin 4)) :
    zCoord (Manifold.swapPairs u) = wCoord u := by
  rw [Manifold.swapPairs_apply]
  simp [zCoord, wCoord]

/-- The second complex coordinate after the exchange of the two complex coordinates. -/
theorem wCoord_swapPairs (u : EuclideanSpace ℝ (Fin 4)) :
    wCoord (Manifold.swapPairs u) = zCoord u := by
  rw [Manifold.swapPairs_apply]
  simp [zCoord, wCoord]

/-- Two points of `ℝ⁴ = ℂ²` with the same complex coordinates are equal. -/
theorem ext_zCoord_wCoord {u u' : EuclideanSpace ℝ (Fin 4)} (hz : zCoord u = zCoord u')
    (hw : wCoord u = wCoord u') : u = u' := by
  have h0 : u 0 = u' 0 := congrArg Complex.re hz
  have h1 : u 1 = u' 1 := congrArg Complex.im hz
  have h2 : u 2 = u' 2 := congrArg Complex.re hw
  have h3 : u 3 = u' 3 := congrArg Complex.im hw
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- The modulus of the second complex coordinate of a point of the twisted tube of the great
circle. -/
theorem norm_wCoord_tubeFun (k : ℤ) (p : ℝ × ℂ) :
    ‖wCoord (tubeFun k p)‖ = (rho p)⁻¹ * ‖p.2‖ := by
  rw [wCoord_tubeFun, norm_mul, norm_twist, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (rho_pos p))]

/-- The standard diffeomorphism of `ℂ` onto the disc of radius `√2` fixes `1`. -/
theorem univBall_sqrt_two_one : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 1 = 1 := by
  have h : (0 : ℝ) < √2 := by positivity
  have e : OpenPartialHomeomorph.univBall (0 : ℂ) (√2) 1 =
      (OpenPartialHomeomorph.unitBallBall (0 : ℂ) (√2) h)
        (OpenPartialHomeomorph.univUnitBall (1 : ℂ)) := by
    unfold OpenPartialHomeomorph.univBall
    rw [dif_pos h]
    rfl
  rw [e, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply]
  simp only [norm_one, one_pow, vadd_eq_add, add_zero, Complex.real_smul, mul_one,
    Complex.ofReal_inv]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2]
  exact mul_inv_cancel₀ (by exact_mod_cast h.ne')

/-- The modulus of a point of the disc of radius `r` under the standard diffeomorphism of `ℂ`
onto that disc. -/
theorem norm_univBall_lt {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖OpenPartialHomeomorph.univBall (0 : ℂ) r w‖ < r :=
  mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball hr w)

/-- For `ψ` the standard diffeomorphism of `ℂ` onto a disc, the map `(t, w) ↦ Φ (t, ψ w)` is
smooth if `Φ` is. -/
theorem contDiff_comp_univBall {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} (hΦ : ContDiff ℝ ∞ Φ)
    {c : ℂ} (r : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall c r q.2) :=
  hΦ.comp (contDiff_fst.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))

/-- For `ψ` the standard diffeomorphism of `ℂ` onto a disc of positive radius, the differential
of `(t, w) ↦ Φ (t, ψ w)` is injective wherever the differential of `Φ` is. -/
theorem fderiv_comp_univBall_injective {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)}
    (hΦ : ContDiff ℝ ∞ Φ) {c : ℂ} {r : ℝ} (hr : 0 < r) (p : ℝ × ℂ)
    (hinj : Function.Injective
      (fderiv ℝ Φ (p.1, OpenPartialHomeomorph.univBall c r p.2))) :
    Function.Injective (fderiv ℝ
      (fun q : ℝ × ℂ => Φ (q.1, OpenPartialHomeomorph.univBall c r q.2)) p) := by
  set ψ := OpenPartialHomeomorph.univBall c r with hψ
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ p.2) p.2 :=
    ((OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num)
      p.2).hasFDerivAt
  have hG : HasFDerivAt (fun q : ℝ × ℂ => (q.1, ψ q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    hasFDerivAt_fst.prodMk (hψd.comp p hasFDerivAt_snd)
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ (p.1, ψ p.2)) (p.1, ψ p.2) :=
    ((hΦ.differentiable (by simp)) _).hasFDerivAt
  have hc : fderiv ℝ (fun q : ℝ × ℂ => Φ (q.1, ψ q.2)) p =
      (fderiv ℝ Φ (p.1, ψ p.2)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
    (hΦd.comp p hG).fderiv
  rw [hc]
  intro a b hab
  have h1 : ((a.1, fderiv ℝ ψ p.2 a.2) : ℝ × ℂ) = (b.1, fderiv ℝ ψ p.2 b.2) := hinj hab
  have h2 : a.1 = b.1 := (Prod.mk.inj h1).1
  have h3 : fderiv ℝ ψ p.2 a.2 = fderiv ℝ ψ p.2 b.2 := (Prod.mk.inj h1).2
  exact Prod.ext h2 (ThinTube.injective_fderiv_univBall hr p.2 h3)

/-- The tube `(t, w) ↦ (w, e^{it}) / √(1 + |w|²)` of the great circle `t ↦ (0, e^{it})`, as a map
into `ℝ⁴`: the standard tube of the great circle `t ↦ (e^{it}, 0)` followed by the exchange of the
two complex coordinates. -/
def coTubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := Manifold.swapPairs (tubeFun 0 p)

/-- The tube of the second great circle is a smooth map into `ℝ⁴`. -/
theorem contDiff_coTubeFun : ContDiff ℝ ∞ coTubeFun :=
  Manifold.swapPairs.contDiff.comp (contDiff_tubeFun 0)

/-- The tube of the second great circle takes its values in the unit sphere. -/
theorem coTubeFun_mem_sphere (p : ℝ × ℂ) :
    coTubeFun p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, coTubeFun, LinearIsometryEquiv.norm_map, norm_tubeFun]

/-- The tube of the second great circle has period `2π` in the circle variable. -/
theorem coTubeFun_add_two_pi (t : ℝ) (w : ℂ) :
    coTubeFun (t + 2 * Real.pi, w) = coTubeFun (t, w) := by
  rw [coTubeFun, coTubeFun, tubeFun_add_two_pi]

/-- Two points with the same image under the tube of the second great circle have the same disc
coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem coTubeFun_injective {p q : ℝ × ℂ} (h : coTubeFun p = coTubeFun q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * Real.pi) :=
  tubeFun_injective 0 (Manifold.swapPairs.injective h)

/-- The differential of the tube of the second great circle is injective at every point. -/
theorem fderiv_coTubeFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ coTubeFun p) := by
  have hd : HasFDerivAt (tubeFun 0) (fderiv ℝ (tubeFun 0) p) p :=
    (((contDiff_tubeFun 0).differentiable (by simp)) p).hasFDerivAt
  have hs : HasFDerivAt coTubeFun
      ((Manifold.swapPairs : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (fderiv ℝ (tubeFun 0) p)) p :=
    (Manifold.swapPairs : EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4)).hasFDerivAt.comp p hd
  rw [hs.fderiv]
  intro a b hab
  exact fderiv_tubeFun_injective 0 p (Manifold.swapPairs.injective hab)

/-- The first complex coordinate of a point of the tube of the second great circle. -/
theorem zCoord_coTubeFun (p : ℝ × ℂ) : zCoord (coTubeFun p) = ((rho p)⁻¹ : ℝ) * p.2 := by
  rw [coTubeFun, zCoord_swapPairs, wCoord_tubeFun]
  simp [twist]

/-- The second complex coordinate of a point of the tube of the second great circle. -/
theorem wCoord_coTubeFun (p : ℝ × ℂ) :
    wCoord (coTubeFun p) = ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) := by
  rw [coTubeFun, wCoord_swapPairs, zCoord_tubeFun]

/-- The modulus of the first complex coordinate of a point of the tube of the second great
circle. -/
theorem norm_zCoord_coTubeFun (p : ℝ × ℂ) : ‖zCoord (coTubeFun p)‖ = (rho p)⁻¹ * ‖p.2‖ := by
  rw [coTubeFun, zCoord_swapPairs, norm_wCoord_tubeFun]

/-- The modulus of the second complex coordinate of a point of the tube of the second great
circle. -/
theorem norm_wCoord_coTubeFun (p : ℝ × ℂ) : ‖wCoord (coTubeFun p)‖ = (rho p)⁻¹ := by
  rw [coTubeFun, wCoord_swapPairs, norm_zCoord_tubeFun]

/-- The two solid tori of the complex Hopf link, as maps into `ℝ⁴`: the `k` times twisted tube of
the great circle `t ↦ (e^{it}, 0)` on the disc of radius `√2`, and the tube of the great circle
`t ↦ (0, e^{it})` on the disc of radius `1/2`, both discs being reparametrized by `ℂ`. -/
def hopfTubeFun (k : ℤ) (i : Fin 2) (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then tubeFun k (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2)
  else coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2)

/-- The first solid torus. -/
theorem hopfTubeFun_zero (k : ℤ) (p : ℝ × ℂ) :
    hopfTubeFun k 0 p = tubeFun k (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2) :=
  if_pos rfl

/-- The second solid torus. -/
theorem hopfTubeFun_one (k : ℤ) (p : ℝ × ℂ) :
    hopfTubeFun k 1 p = coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2) :=
  if_neg (by decide)

/-- The radius `√2` is positive. -/
theorem sqrt_two_pos' : (0 : ℝ) < √2 := by positivity

/-- The two solid tori are smooth maps into `ℝ⁴`. -/
theorem contDiff_hopfTubeFun (k : ℤ) (i : Fin 2) : ContDiff ℝ ∞ (hopfTubeFun k i) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h : hopfTubeFun k 0 = fun p : ℝ × ℂ =>
        tubeFun k (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2) :=
      funext (hopfTubeFun_zero k)
    rw [h]
    exact contDiff_comp_univBall (contDiff_tubeFun k) _
  · have h : hopfTubeFun k 1 = fun p : ℝ × ℂ =>
        coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2) :=
      funext (hopfTubeFun_one k)
    rw [h]
    exact contDiff_comp_univBall contDiff_coTubeFun _

/-- The two solid tori lie on the unit sphere. -/
theorem hopfTubeFun_mem_sphere (k : ℤ) (i : Fin 2) (p : ℝ × ℂ) :
    hopfTubeFun k i p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hopfTubeFun_zero]
    exact tubeFun_mem_sphere k _
  · rw [hopfTubeFun_one]
    exact coTubeFun_mem_sphere _

/-- The two solid tori have period `2π` in the circle variable. -/
theorem hopfTubeFun_add_two_pi (k : ℤ) (i : Fin 2) (t : ℝ) (w : ℂ) :
    hopfTubeFun k i (t + 2 * Real.pi, w) = hopfTubeFun k i (t, w) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hopfTubeFun_zero, hopfTubeFun_zero]
    exact tubeFun_add_two_pi k t _
  · rw [hopfTubeFun_one, hopfTubeFun_one]
    exact coTubeFun_add_two_pi t _

/-- The differentials of the two solid tori are injective. -/
theorem fderiv_hopfTubeFun_injective (k : ℤ) (i : Fin 2) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (hopfTubeFun k i) p) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h : hopfTubeFun k 0 = fun p : ℝ × ℂ =>
        tubeFun k (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2) :=
      funext (hopfTubeFun_zero k)
    rw [h]
    exact fderiv_comp_univBall_injective (contDiff_tubeFun k) sqrt_two_pos' p
      (fderiv_tubeFun_injective k _)
  · have h : hopfTubeFun k 1 = fun p : ℝ × ℂ =>
        coTubeFun (p.1, OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) p.2) :=
      funext (hopfTubeFun_one k)
    rw [h]
    exact fderiv_comp_univBall_injective contDiff_coTubeFun (by norm_num) p
      (fderiv_coTubeFun_injective _)

/-- The two solid tori are disjoint: the first one lies in the region `|w| < √2 |z|` and the
second one in the region `2 |z| < |w|` of the sphere. -/
theorem hopfTubeFun_zero_ne_one (k l : ℤ) (p q : ℝ × ℂ) :
    hopfTubeFun k 0 p ≠ hopfTubeFun l 1 q := by
  intro h
  rw [hopfTubeFun_zero, hopfTubeFun_one] at h
  set v := OpenPartialHomeomorph.univBall (0 : ℂ) (√2) p.2 with hv
  set v' := OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 2) q.2 with hv'
  have hvn : ‖v‖ < √2 := norm_univBall_lt sqrt_two_pos' p.2
  have hvn' : ‖v'‖ < 1 / 2 := norm_univBall_lt (by norm_num) q.2
  have hz : (rho (p.1, v))⁻¹ = (rho (q.1, v'))⁻¹ * ‖v'‖ := by
    rw [← norm_zCoord_tubeFun k (p.1, v), ← norm_zCoord_coTubeFun (q.1, v'), h]
  have hw : (rho (p.1, v))⁻¹ * ‖v‖ = (rho (q.1, v'))⁻¹ := by
    rw [← norm_wCoord_tubeFun k (p.1, v), ← norm_wCoord_coTubeFun (q.1, v'), h]
  have hpos : 0 < (rho (q.1, v'))⁻¹ := inv_pos.2 (rho_pos _)
  have h2 : √2 < 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hprod : ‖v'‖ * ‖v‖ < 1 := by
    nlinarith [norm_nonneg v, norm_nonneg v']
  have h3 : (rho (q.1, v'))⁻¹ * (‖v'‖ * ‖v‖) = (rho (q.1, v'))⁻¹ := by
    rw [← mul_assoc, ← hz, hw]
  nlinarith

/-- Two points of the solid tori with the same image lie in the same solid torus, have the same
disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem hopfTubeFun_injective (k : ℤ) (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : hopfTubeFun k i (s, w) = hopfTubeFun k j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  revert i j
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · intro h
    rw [hopfTubeFun_zero, hopfTubeFun_zero] at h
    obtain ⟨h1, h2⟩ := tubeFun_injective k h
    exact ⟨rfl, ThinTube.injective_univBall h1, h2⟩
  · intro h
    exact absurd h (hopfTubeFun_zero_ne_one k k _ _)
  · intro h
    exact absurd h.symm (hopfTubeFun_zero_ne_one k k _ _)
  · intro h
    rw [hopfTubeFun_one, hopfTubeFun_one] at h
    obtain ⟨h1, h2⟩ := coTubeFun_injective h
    exact ⟨rfl, ThinTube.injective_univBall h1, h2⟩

/-- The cores of the solid tori do not depend on the number of twists. -/
theorem hopfTubeFun_core (k : ℤ) (i : Fin 2) (t : ℝ) :
    hopfTubeFun k i (t, 0) = hopfTubeFun 0 i (t, 0) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hopfTubeFun_zero, hopfTubeFun_zero]
    simp only [OpenPartialHomeomorph.univBall_apply_zero]
    rw [tubeFun_zero, tubeFun_zero]
  · rw [hopfTubeFun_one, hopfTubeFun_one]

/-- The two solid tori of the complex Hopf link, as maps into the 3-sphere. -/
def hopfTubeMap (k : ℤ) (i : Fin 2) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Set.codRestrict (hopfTubeFun k i) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hopfTubeFun_mem_sphere k i)

/-- The point of `ℝ⁴` underlying a point of the solid tori. -/
theorem coe_hopfTubeMap (k : ℤ) (i : Fin 2) (p : ℝ × ℂ) :
    ((hopfTubeMap k i p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      hopfTubeFun k i p := rfl

/-- The solid tori are smooth maps into the 3-sphere. -/
theorem contMDiff_hopfTubeMap (k : ℤ) (i : Fin 2) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (hopfTubeMap k i) :=
  contMDiff_codRestrict (contDiff_hopfTubeFun k i) (hopfTubeFun_mem_sphere k i)

/-- The differentials of the solid tori, as maps into the 3-sphere, are injective. -/
theorem mfderiv_hopfTubeMap_injective (k : ℤ) (i : Fin 2) (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (hopfTubeMap k i) p) :=
  mfderiv_codRestrict_injective (contDiff_hopfTubeFun k i) (hopfTubeFun_mem_sphere k i) p
    (fderiv_hopfTubeFun_injective k i p)

/-- Two points of the solid tori with the same image in the sphere lie in the same solid torus,
have the same disc coordinate, and their circle coordinates differ by a multiple of `2π`. -/
theorem hopfTubeMap_injective (k : ℤ) (i j : Fin 2) (s t : ℝ) (w w' : ℂ)
    (h : hopfTubeMap k i (s, w) = hopfTubeMap k j (t, w')) :
    i = j ∧ w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) :=
  hopfTubeFun_injective k i j s t w w' (congrArg Subtype.val h)

/-- The complex Hopf link of the 3-sphere: the component `0` is the great circle
`t ↦ (e^{it}, 0)` and the component `1` is the great circle `t ↦ (0, e^{it})` of the unit sphere
of `ℝ⁴ = ℂ²`. -/
def complexHopf : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 where
  toFun i t := hopfTubeMap 0 i (t, 0)
  contMDiff' i :=
    Knot.Tube.contMDiff_comp_curve (contMDiff_hopfTubeMap 0 i) contDiff_id contDiff_const
  periodic' i t := Subtype.ext (hopfTubeFun_add_two_pi 0 i t 0)
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (contMDiff_hopfTubeMap 0 i) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_hopfTubeMap_injective 0 i _)
  injective' i j s t h :=
    ⟨(hopfTubeMap_injective 0 i j s t 0 0 h).1, (hopfTubeMap_injective 0 i j s t 0 0 h).2.2⟩

/-- The point of `ℝ⁴` at the parameter `t` of the component `0` of the complex Hopf link. -/
theorem coe_complexHopf_zero (t : ℝ) :
    ((complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := by
  change hopfTubeFun 0 0 (t, 0) = _
  rw [hopfTubeFun_zero]
  simp only [OpenPartialHomeomorph.univBall_apply_zero]
  exact tubeFun_zero 0 t

/-- The point of `ℝ⁴` at the parameter `t` of the component `1` of the complex Hopf link. -/
theorem coe_complexHopf_one (t : ℝ) :
    ((complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, Real.cos t, Real.sin t] := by
  change hopfTubeFun 0 1 (t, 0) = _
  rw [hopfTubeFun_one]
  simp only [OpenPartialHomeomorph.univBall_apply_zero]
  rw [coTubeFun, tubeFun_zero, Manifold.swapPairs_apply]
  simp

/-- A link with two components in the 3-sphere whose components are the circles `t ↦ (e^{it}, 0)`
and `t ↦ (0, e^{it})` is the complex Hopf link. -/
theorem eq_complexHopf {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (h₀ : ∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    (h₁ : ∀ t, (K 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) :
    K = complexHopf := by
  refine Knot.Link.ext (Fin.forall_fin_two.2 ⟨fun t => Subtype.ext ?_, fun t => Subtype.ext ?_⟩)
  · rw [h₀, coe_complexHopf_zero]
  · rw [h₁, coe_complexHopf_one]

/-- The component `0` of the complex Hopf link is the great circle of `Knot.SphereTube`. -/
theorem complexHopf_zero (t : ℝ) : complexHopf 0 t = greatCircle 0 t := by
  apply Subtype.ext
  rw [coe_complexHopf_zero, coe_greatCircle]

/-- The tube of the complex Hopf link whose first solid torus is the `k` times twisted tube
`(t, w) ↦ (e^{it}, e^{ikt} w) / √(1 + |w|²)` of the great circle `t ↦ (e^{it}, 0)` on the disc
`|w| < √2`, and whose second solid torus is the tube `(t, w) ↦ (w, e^{it}) / √(1 + |w|²)` of the
great circle `t ↦ (0, e^{it})` on the disc `|w| < 1/2`. -/
def hopfTube (k : ℤ) : Knot.Tube complexHopf where
  toFun := hopfTubeMap k
  contMDiff' := contMDiff_hopfTubeMap k
  periodic' i t w := Subtype.ext (hopfTubeFun_add_two_pi k i t w)
  mfderiv_injective' := mfderiv_hopfTubeMap_injective k
  injective' := hopfTubeMap_injective k
  core' i t := Subtype.ext (hopfTubeFun_core k i t)

/-- The point of `ℝ⁴` underlying a point of the first solid torus of the tube, for the disc
coordinates `0` and `1`: these are fixed by the reparametrization of the disc. -/
theorem coe_hopfTube_zero_natCast (k : ℤ) (j : Fin 2) (t : ℝ) :
    ((hopfTube k 0 (t, ((j : ℕ) : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = tubeFun k (t, ((j : ℕ) : ℂ)) := by
  change hopfTubeFun k 0 (t, ((j : ℕ) : ℂ)) = _
  rw [hopfTubeFun_zero]
  revert j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp
  · simp [univBall_sqrt_two_one]

/-- The first component of the complex Hopf link together with its parallel with respect to the
tube `hopfTube k` is the great circle together with its parallel with respect to the `k` times
twisted tube of `Knot.SphereTube`. -/
theorem corePair_hopfTube (k : ℤ) : (hopfTube k).corePair 0 = (tube k).corePair 0 := by
  refine Knot.Link.ext fun j t => ?_
  apply Subtype.ext
  exact coe_hopfTube_zero_natCast k j t

/-- The parallel of the first component of the complex Hopf link with respect to the tube
`hopfTube k` is the curve `t ↦ (e^{it}, e^{ikt}) / √2`. -/
theorem coe_parallel_hopfTube (k : ℤ) (t : ℝ) :
    (((hopfTube k).parallel 0 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = tubeFun k (t, 1) := by
  have h := coe_hopfTube_zero_natCast k 1 t
  simp only [Fin.val_one, Nat.cast_one] at h
  exact h

end Kirby
