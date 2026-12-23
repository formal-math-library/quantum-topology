/-
Oriented lens spaces as surgeries on the great circle.
-/
import Canon.Manifold3.OrientedLensSpace
import Canon.Lemmas.Kirby.FullTwist
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold3.LensSurgery
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Projection

/-!
# Oriented lens spaces as surgeries on the great circle

Let `π` be an orientation-preserving projection of the sphere of `ℂ²` onto `L(n, q)` and let
`q a + 1 = b n`.  Off the circle `w = 0` the sphere is parametrized by
`(t, ζ) ↦ (ζ, e^{it}) / √(1 + |ζ|²)`, and `(t, ζ) ↦ π ((ζ e^{-iat/n}, e^{it/n}) / √(1 + |ζ|²))`
descends to an embedding of this complement into the lens space.  A neighbourhood of the image of
the circle is parametrized by the `q` times twisted tube, run at the speed `1 / n`.  So the lens
space is the surgery with slope `n / a` on the great circle.

## Main results

* `FloerLinks.Greene.exists_isOrientedDehnSurgery_greatCircle`: the surgery.
-/

open scoped Manifold ContDiff
open Metric Manifold3 Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

namespace FloerLinks.Greene

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four
  finrank_real_complexPlane_eq_three_add_one

/-- The exchange of the two pairs of coordinates exchanges the complex coordinates. -/
theorem swapPairs_eq_swapFun (x : EuclideanSpace ℝ (Fin 4)) :
    Manifold.swapPairs x = swapFun x := by
  rw [Manifold.swapPairs_apply]
  ext i
  fin_cases i <;> simp [swapFun, ofCoords, zCoord, wCoord]

/-- The `k` times twisted tube of the other circle `z = 0`. -/
def sideMap (k : ℤ) (p : ℝ × ℂ) : S3 := Manifold.sphereEquiv Manifold.swapPairs (tubeMap k p)

/-- The first coordinate of the twisted tube of the circle `z = 0`. -/
theorem zCoord_sideMap (k : ℤ) (p : ℝ × ℂ) :
    zCoord (sideMap k p : EuclideanSpace ℝ (Fin 4)) = ((rho p)⁻¹ : ℝ) * twist k p := by
  show zCoord (Manifold.swapPairs (tubeFun k p)) = _
  rw [swapPairs_eq_swapFun]
  rw [swapFun, zCoord_ofCoords, wCoord_tubeFun]

/-- The second coordinate of the twisted tube of the circle `z = 0`. -/
theorem wCoord_sideMap (k : ℤ) (p : ℝ × ℂ) :
    wCoord (sideMap k p : EuclideanSpace ℝ (Fin 4)) =
      ((rho p)⁻¹ : ℝ) * Complex.exp (p.1 * Complex.I) := by
  show wCoord (Manifold.swapPairs (tubeFun k p)) = _
  rw [swapPairs_eq_swapFun]
  rw [swapFun, wCoord_ofCoords, zCoord_tubeFun]

/-- The twisted tube of the circle `z = 0` is smooth. -/
theorem contMDiff_sideMap (k : ℤ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sideMap k) :=
  ((Manifold.contMDiff_sphereEquiv Manifold.swapPairs).of_le le_top).comp
    ((tube k).contMDiff_self 0)

/-- The twisted tube of the circle `z = 0` preserves the orientation. -/
theorem preserves_sideMap (k : ℤ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (sideMap k) := fun x =>
  Manifold.Orientation.PreservesAt.comp (g := Manifold.sphereEquiv Manifold.swapPairs)
    (f := tubeMap k)
    ((Manifold.preserves_sphereEquiv_iff 3 Manifold.swapPairs).2
      (by rw [Kirby.det_swapPairs]; exact one_pos) _)
    (Knot.SphereTube.preserves_sphereOrientation k 0 x)
    (((Manifold.contMDiff_sphereEquiv Manifold.swapPairs).of_le le_top _).mdifferentiableAt
      one_ne_zero)
    (((tube k).contMDiff_self 0).mdifferentiableAt (by simp))

/-- At no twist the tube of the circle `z = 0` parametrizes the complement of the great circle. -/
theorem sideMap_zero : sideMap 0 = Subtype.val ∘ complMap :=
  funext fun _ => Subtype.ext (swapPairs_eq_swapFun _)

/-- The parametrization of the complement of the great circle is smooth. -/
theorem contMDiff_complMap : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ complMap := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact sideMap_zero ▸ contMDiff_sideMap 0

/-- A smooth orientation-preserving map of `ℝ × ℂ` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_preserves {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {ψ : ℝ × ℂ → M}
    (hψ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ ψ)
    (hψo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o ψ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ ψ := fun x => by
  obtain ⟨A, hA, -⟩ := hψo x
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hψ.contMDiffAt) ?_
  rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ψ x) = ⇑A from funext fun v => (hA v).symm]
  exact A.bijective

/-- The parametrization of the complement preserves the orientation. -/
theorem preserves_complMap :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens Knot.SphereTube.greatCircle.complement)
      complMap := fun x => by
  obtain ⟨A, hA, hAo⟩ := (sideMap_zero ▸ preserves_sideMap 0) x
  refine ⟨A, fun v => (hA v).trans ?_, hAo⟩
  have hval : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Subtype.val : Knot.SphereTube.greatCircle.complement → S3) (complMap x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  rw [mfderiv_comp x hval (contMDiff_complMap.mdifferentiableAt (by simp)),
    Manifold.mfderiv_opens_subtype_val]
  rfl

/-- Two points of `ℝ × ℂ` go to one point of the complement when they differ by whole turns. -/
theorem complMap_eq_iff (p p' : ℝ × ℂ) :
    complMap p = complMap p' ↔ p.2 = p'.2 ∧ ∃ m : ℤ, p.1 - p'.1 = m * (2 * Real.pi) := by
  refine ⟨fun h => tubeMap_injective 0 ((Manifold.sphereEquiv Manifold.swapPairs).injective
    (show sideMap 0 p = sideMap 0 p' by
      rw [sideMap_zero, Function.comp_apply, h]; rfl)), ?_⟩
  rintro ⟨h2, m, hm⟩
  refine Subtype.ext (Subtype.ext (LensSurgery.ext_coords ?_ ?_))
  · show zCoord (sideMap 0 p : EuclideanSpace ℝ (Fin 4)) = zCoord (sideMap 0 p' : _)
    simp only [zCoord_sideMap, twist_zero, rho, h2]
  · show wCoord (sideMap 0 p : EuclideanSpace ℝ (Fin 4)) = wCoord (sideMap 0 p' : _)
    simp only [wCoord_sideMap, rho, h2]
    rw [show p.1 = p'.1 + m * (2 * Real.pi) by linarith]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc (m : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {n : ℕ} {q : ℤ}

/-- The fibres of a projection of the sphere onto a lens space, in complex coordinates. -/
theorem apply_eq_iff {π : S3 → L}
    (hπ : IsLensSpaceProjection (𝓡 3) n q (π ∘ complexCoordinates)) (x y : S3) :
    π x = π y ↔ ∃ k : ℤ,
      zCoord (y : EuclideanSpace ℝ (Fin 4)) =
          Complex.exp (((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I) *
            zCoord (x : EuclideanSpace ℝ (Fin 4)) ∧
        wCoord (y : EuclideanSpace ℝ (Fin 4)) =
          Complex.exp (((2 * Real.pi * (q * k : ℤ) / n : ℝ) : ℂ) * Complex.I) *
            wCoord (x : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨x, rfl⟩ := coordSphere.toEquiv.surjective x
  obtain ⟨y, rfl⟩ := coordSphere.toEquiv.surjective y
  have hpow : ∀ j : ℤ, ((Circle.exp (2 * Real.pi / n) ^ j : Circle) : ℂ) =
      Complex.exp (((2 * Real.pi * j / n : ℝ) : ℂ) * Complex.I) := fun j => by
    rw [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hz : ∀ v, zCoord (coordSphere v : EuclideanSpace ℝ (Fin 4)) =
      (v : EuclideanSpace ℂ (Fin 2)) 0 := fun v => by
    apply Complex.ext <;> simp [coe_coordSphere, zCoord]
  have hw : ∀ v, wCoord (coordSphere v : EuclideanSpace ℝ (Fin 4)) =
      (v : EuclideanSpace ℂ (Fin 2)) 1 := fun v => by
    apply Complex.ext <;> simp [coe_coordSphere, wCoord]
  show (π ∘ complexCoordinates) x = (π ∘ complexCoordinates) y ↔ _
  rw [hπ.2.2]
  rw [show LensSpace.mk n q x = LensSpace.mk n q y ↔ (lensSetoid n q) x y from Quotient.eq]
  simp only [Diffeomorph.coe_toEquiv, hz, hw]
  show (∃ k : ℤ, _ ∧ _) ↔ _
  simp only [hpow]

variable {π : S3 → L}

/-- The map of `ℝ × ℂ` into the lens space that descends to the complement of the circle. -/
def upMap (π : S3 → L) (n : ℕ) (a : ℤ) (p : ℝ × ℂ) : L :=
  π (sideMap (-a) (angleChange (1 / n : ℝ) 0 0 1 p))

/-- The new solid torus. -/
def coreMap (π : S3 → L) (n : ℕ) (q : ℤ) (p : ℝ × ℂ) : L :=
  π (tubeMap q (angleChange (1 / n : ℝ) 0 0 1 p))

/-- Dividing the angle by `n`. -/
theorem angleChange_scale (n : ℕ) (p : ℝ × ℂ) :
    angleChange (1 / n : ℝ) 0 0 1 p = (p.1 / n, p.2) := by
  rw [angleChange_apply]
  refine Prod.ext (by simp; ring) ?_
  simp [Complex.re_add_im]

/-- The coordinates of the point whose projection is `upMap`. -/
theorem upMap_coords (n : ℕ) (a : ℤ) (p : ℝ × ℂ) :
    zCoord (sideMap (-a) (angleChange (1 / n : ℝ) 0 0 1 p) : EuclideanSpace ℝ (Fin 4)) =
        ((Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) *
          (Complex.exp (((-(a * (p.1 / n)) : ℝ) : ℂ) * Complex.I) * p.2) ∧
      wCoord (sideMap (-a) (angleChange (1 / n : ℝ) 0 0 1 p) : EuclideanSpace ℝ (Fin 4)) =
        ((Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹ : ℝ) * Complex.exp (((p.1 / n : ℝ) : ℂ) * Complex.I) := by
  rw [zCoord_sideMap, wCoord_sideMap, angleChange_scale]
  refine ⟨?_, rfl⟩
  simp only [rho, twist]
  congr 3
  push_cast
  ring

/-- `upMap` has the fibres of the parametrization of the complement. -/
theorem upMap_eq_iff (hπ : IsLensSpaceProjection (𝓡 3) n q (π ∘ complexCoordinates)) (hn : 0 < n)
    {a b : ℤ} (hab : q * a + 1 = b * n) (p p' : ℝ × ℂ) :
    upMap π n a p = upMap π n a p' ↔ complMap p = complMap p' := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have habR : (q : ℝ) * a + 1 = b * n := by exact_mod_cast hab
  obtain ⟨hz, hw⟩ := upMap_coords n a p
  obtain ⟨hz', hw'⟩ := upMap_coords n a p'
  rw [upMap, upMap, apply_eq_iff hπ, complMap_eq_iff, hz, hw, hz', hw']
  set r := (Real.sqrt (1 + ‖p.2‖ ^ 2))⁻¹
  set r' := (Real.sqrt (1 + ‖p'.2‖ ^ 2))⁻¹
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hr' : 0 < r' := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  constructor
  · rintro ⟨k, hzk, hwk⟩
    have hrr : r' = r := by
      have := congrArg norm hwk
      simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, abs_of_pos hr', one_mul, mul_one] using this
    rw [hrr, mul_left_comm (Complex.exp _)] at hwk hzk
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    replace hwk := mul_left_cancel₀ hrC hwk
    replace hzk := mul_left_cancel₀ hrC hzk
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hwk
    obtain ⟨m, hm⟩ := hwk
    have hm' : p'.1 / n = 2 * Real.pi * (q * k : ℤ) / n + p.1 / n + m * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simpa using this
    have hp : p'.1 = p.1 + (q * k + m * n : ℤ) * (2 * Real.pi) := by
      push_cast at hm' ⊢
      field_simp at hm'
      linarith
    refine ⟨?_, -(q * k + m * n), by push_cast at hp ⊢; linarith⟩
    rw [← mul_assoc, ← Complex.exp_add] at hzk
    have he : Complex.exp (((2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I +
          ((-(a * (p.1 / n)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(a * (p'.1 / n)) : ℝ) : ℂ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨b * k + a * m, ?_⟩
      have hreal : 2 * Real.pi * k / n + -(a * (p.1 / n)) =
          -(a * (p'.1 / n)) + (b * k + a * m : ℤ) * (2 * Real.pi) := by
        rw [hp]
        push_cast
        field_simp
        linear_combination (2 * Real.pi * k) * habR
      rw [← add_mul, ← Complex.ofReal_add, hreal]
      push_cast
      ring
    rw [he] at hzk
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) hzk).symm
  · rintro ⟨h2, m, hm⟩
    have hrr : r' = r := by simp only [r, r', h2]
    have hp : p.1 = p'.1 + m * (2 * Real.pi) := by linarith
    have hE : Complex.exp (((2 * Real.pi * (a * m : ℤ) / n : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(a * (p.1 / n)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-(a * (p'.1 / n)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      congr 3
      rw [hp]
      push_cast
      field_simp
      ring
    have hF : Complex.exp (((2 * Real.pi * (q * (a * m) : ℤ) / n : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((p.1 / n : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((p'.1 / n : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨b * m, ?_⟩
      have hreal : 2 * Real.pi * (q * (a * m) : ℤ) / n + p.1 / n =
          p'.1 / n + (b * m : ℤ) * (2 * Real.pi) := by
        rw [hp]
        push_cast
        field_simp
        linear_combination (2 * Real.pi * m) * habR
      rw [hreal]
      push_cast
      ring
    refine ⟨a * m, ?_, ?_⟩
    · rw [hrr, ← hE, h2]
      ring
    · rw [hrr, ← hF]
      ring

/-- The projection of an oriented map run at the speed `1 / n` is smooth and oriented. -/
theorem contMDiff_and_preserves {o : Manifold.Orientation (𝓡 3) L}
    (hπ : IsLensSpaceProjection (𝓡 3) n q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) (hn : 0 < n) {f : ℝ × ℂ → S3}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f)
    (hfo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) f) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p => π (f (angleChange (1 / n : ℝ) 0 0 1 p))) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o
        (fun p => π (f (angleChange (1 / n : ℝ) 0 0 1 p))) := by
  have hπd : ContMDiff (𝓡 3) (𝓡 3) ∞ π :=
    (isLocalDiffeomorph_of_comp_coordSphere (π := π) (p := n) (q := q) hπ).contMDiff
  refine ⟨hπd.comp (hf.comp (angleChange _ 0 0 1).contDiff.contMDiff), fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := π)
    (f := fun p => f (angleChange (1 / n : ℝ) 0 0 1 p)) (ho _)
    (Manifold.Orientation.PreservesAt.comp (g := f) (f := angleChange (1 / n : ℝ) 0 0 1)
      (hfo _) (preservesAt_angleChange (by simpa using hn) x)
      (hf.mdifferentiableAt (by simp))
      (angleChange _ 0 0 1).differentiableAt.mdifferentiableAt)
    (hπd.mdifferentiableAt (by simp))
    ((hf.comp (angleChange _ 0 0 1).contDiff.contMDiff).mdifferentiableAt (by simp))

/-- For `q a + 1 = b n` the map `e` of the complement of the great circle that descends from
`upMap` and the solid torus `coreMap` make the lens space by the rule of the slope `n / a`. -/
theorem exists_surgeryMap_greatCircle {o : Manifold.Orientation (𝓡 3) L} (hn : 0 < n)
    (hπ : IsLensSpaceProjection (𝓡 3) n q (π ∘ complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) {a b : ℤ} (hab : q * a + 1 = b * n) :
    ∃ e : Knot.SphereTube.greatCircle.complement → L,
      (∀ p, e (complMap p) = upMap π n a p) ∧ Topology.IsOpenEmbedding e ∧
      ContMDiff (𝓡 3) (𝓡 3) ∞ e ∧
      (∃ oU : Manifold.Orientation (𝓡 3) Knot.SphereTube.greatCircle.complement,
        oU.Preserves (Manifold.sphereOrientation 3) Subtype.val ∧ oU.Preserves o e) ∧
      Set.range e ∪ Set.range (coreMap π n q) = Set.univ ∧
      ∀ (y : Knot.SphereTube.greatCircle.complement) (t u θ : ℝ),
        (y : S3) = Knot.SphereTube.tube 0 0 ((a : ℝ) * θ + (b : ℝ) * t,
          Complex.exp ((u : ℂ) + (((n : ℝ) * θ + (q : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
        e y = coreMap π n q (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  classical
  obtain ⟨hg, hgo⟩ :=
    contMDiff_and_preserves hπ ho hn (contMDiff_sideMap (-a)) (preserves_sideMap (-a))
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (upMap π n a) :=
    isLocalDiffeomorph_of_preserves hg hgo
  have hsl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ complMap :=
    isLocalDiffeomorph_of_preserves contMDiff_complMap preserves_complMap
  let e : Knot.SphereTube.greatCircle.complement → L := fun y =>
    upMap π n a (Function.surjInv surjective_complMap y)
  have he : ∀ p, e (complMap p) = upMap π n a p := fun p =>
    (upMap_eq_iff hπ hn hab _ _).2 (Function.surjInv_eq surjective_complMap _)
  have hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e := by
    intro y
    obtain ⟨p, rfl⟩ := surjective_complMap y
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (upMap π n a ∘ (hsl p).localInverse) (complMap p) :=
      (hg _).comp _ (hsl p).localInverse_contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hsl p).localInverse_eventuallyEq_right] with y hy
    show e y = upMap π n a ((hsl p).localInverse y)
    rw [← he]
    exact congrArg e hy.symm
  have hinj : Function.Injective e := by
    intro y y'
    obtain ⟨p, rfl⟩ := surjective_complMap y
    obtain ⟨p', rfl⟩ := surjective_complMap y'
    rw [he, he]
    exact (upMap_eq_iff hπ hn hab _ _).1
  have hopen : IsOpenMap e := fun U hU => by
    have e1 : e '' U = upMap π n a '' (complMap ⁻¹' U) := by
      rw [← (funext he : e ∘ complMap = upMap π n a), Set.image_comp,
        Set.image_preimage_eq U surjective_complMap]
    rw [e1]
    exact hgl.isLocalHomeomorph.isOpenMap _ (hU.preimage contMDiff_complMap.continuous)
  have hrange : Set.range e = Set.range (upMap π n a) := by
    rw [← surjective_complMap.range_comp e]
    exact congrArg Set.range (funext he)
  refine ⟨e, he,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hes.continuous hinj hopen, hes,
    ⟨_, Manifold.Orientation.restrictOpens_preserves _ _, fun y => ?_⟩, ?_, fun y t u θ hy => ?_⟩
  · obtain ⟨p, rfl⟩ := surjective_complMap y
    have h2 := hgo p
    rw [show (fun p => π (sideMap (-a) (angleChange (1 / n : ℝ) 0 0 1 p))) = e ∘ complMap from
      funext fun p => (he p).symm] at h2
    exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_complMap p) h2
      (hes.mdifferentiableAt (by simp)) (contMDiff_complMap.mdifferentiableAt (by simp))
  · rw [hrange]
    ext l
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ : ∃ x, π x = l := (hπ.2.1 l).imp' _ fun _ h => h
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    by_cases hx : x ∈ Knot.SphereTube.greatCircle.complement
    · obtain ⟨p, hp⟩ := surjective_complMap ⟨x, hx⟩
      refine Or.inl ⟨((n : ℝ) * p.1, Complex.exp (((a * p.1 : ℝ) : ℂ) * Complex.I) * p.2),
        congrArg π ?_⟩
      have hx' : sideMap 0 p = x :=
        (congrFun sideMap_zero p).trans (congrArg Subtype.val hp)
      obtain ⟨hz, hw⟩ := upMap_coords n a
        ((n : ℝ) * p.1, Complex.exp (((a * p.1 : ℝ) : ℂ) * Complex.I) * p.2)
      simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        mul_div_cancel_left₀ _ hn'] at hz hw
      refine Subtype.ext (LensSurgery.ext_coords ?_ ?_) <;> rw [← hx']
      · rw [hz, zCoord_sideMap, twist_zero, ← mul_assoc (Complex.exp _), ← Complex.exp_add,
          ← add_mul, ← Complex.ofReal_add, neg_add_cancel, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, one_mul]
        rfl
      · rw [hw, wCoord_sideMap]
        rfl
    · right
      rw [Knot.Link.mem_complement] at hx
      push Not at hx
      obtain ⟨i, T, hT⟩ := hx
      refine ⟨((n : ℝ) * T, 0), congrArg π ?_⟩
      show tubeMap q (angleChange (1 / n : ℝ) 0 0 1 ((n : ℝ) * T, 0)) = x
      rw [angleChange_scale, mul_div_cancel_left₀ _ hn', tubeMap_zero]
      exact hT
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have habR : (q : ℝ) * a + 1 = b * n := by exact_mod_cast hab
    set ζ : ℂ := Complex.exp (((-u : ℝ) : ℂ) + ((a * θ + b * t : ℝ) : ℂ) * Complex.I) with hζ
    have hnorm : ∀ c d : ℝ, ‖Complex.exp ((c : ℂ) + (d : ℂ) * Complex.I)‖ = Real.exp c :=
      fun c d => by simp [Complex.norm_exp]
    set r := (Real.sqrt (1 + ‖ζ‖ ^ 2))⁻¹ with hr
    have hrr : r = Real.exp u * (Real.sqrt (1 + Real.exp u ^ 2))⁻¹ := by
      have h1 : Real.sqrt (1 + Real.exp u ^ 2) =
          Real.exp u * Real.sqrt (1 + Real.exp (-u) ^ 2) := by
        conv_rhs => rw [← Real.sqrt_sq (Real.exp_pos u).le]
        rw [← Real.sqrt_mul (sq_nonneg _)]
        congr 1
        rw [mul_add, ← mul_pow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        ring
      rw [hr, hζ, hnorm, h1, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos u).ne', one_mul]
    have hy' : y = complMap ((n : ℝ) * θ + q * t, ζ) := by
      refine Subtype.ext ?_
      rw [hy]
      refine Subtype.ext (LensSurgery.ext_coords ?_ ?_)
      · show zCoord (tubeFun 0 _) = zCoord (sideMap 0 _ : EuclideanSpace ℝ (Fin 4))
        rw [zCoord_sideMap, zCoord_tubeFun, twist_zero]
        simp only [rho, hnorm]
        rw [← hr, hrr, hζ, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul,
          Real.exp_neg, Complex.ofReal_inv]
        field_simp
        rw [← Complex.ofReal_mul, mul_one_div, div_self (Real.exp_pos u).ne', Complex.ofReal_one]
      · show wCoord (tubeFun 0 _) = wCoord (sideMap 0 _ : EuclideanSpace ℝ (Fin 4))
        rw [wCoord_sideMap, wCoord_tubeFun, twist_zero]
        simp only [rho, hnorm]
        rw [← hr, hrr, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul]
        push_cast
        ring
    rw [hy', he]
    obtain ⟨hz, hw⟩ := upMap_coords n a ((n : ℝ) * θ + q * t, ζ)
    rw [← hr] at hz hw
    refine congrArg π (Subtype.ext (LensSurgery.ext_coords ?_ ?_)) <;>
      rw [angleChange_scale (n := n) (p := (t, _))]
    · rw [hz, hrr, coe_tubeMap, zCoord_tubeFun]
      simp only [rho, hnorm]
      rw [hζ, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul, Real.exp_neg,
        Complex.ofReal_inv]
      have he2 : Complex.exp (((-(a * (((n : ℝ) * θ + q * t) / n)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((a * θ + b * t : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((t / n : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
        congr 3
        field_simp
        linear_combination -t * habR
      rw [← he2]
      field_simp
      rw [← Complex.ofReal_mul, mul_one_div, div_self (Real.exp_pos u).ne', Complex.ofReal_one]
    · rw [hw, hrr, coe_tubeMap, wCoord_tubeFun]
      simp only [rho, hnorm, twist]
      rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul]
      have he2 : Complex.exp ((q : ℂ) * ((t / n : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (((((n : ℝ) * θ + q * t) / n : ℝ) : ℂ) * Complex.I) := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        rw [← Complex.exp_add]
        congr 1
        push_cast
        field_simp
        ring
      rw [← he2]
      ring

/-- For `q a + 1 = b n` the oriented lens space `L(n, q)` is the surgery with slope `n / a` on the
great circle. -/
theorem exists_isOrientedDehnSurgery_greatCircle {o : Manifold.Orientation (𝓡 3) L}
    (hL : IsOrientedLensSpace n q o) {a b : ℤ} (hab : q * a + 1 = b * n) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => (n : ℤ)) (fun _ => a) o := by
  obtain ⟨hn, π, hπ, ho⟩ := hL
  obtain ⟨e, -, heo, hes, hor, hcov, hglue⟩ := exists_surgeryMap_greatCircle hn hπ ho hab
  obtain ⟨hh, hho⟩ := contMDiff_and_preserves hπ ho hn ((tube q).contMDiff_self 0)
    (Knot.SphereTube.preserves_sphereOrientation q 0)
  exact ⟨hπ.t2Space hn, fun i => Knot.SphereTube.preserves_sphereOrientation 0 i, e,
    fun _ => coreMap π n q, fun _ => q, fun _ => b, heo, hes, hor, fun _ => hh, fun _ => hho,
    by rwa [Set.iUnion_const], fun _ => by linear_combination -hab, fun i y t u θ hy =>
      hglue y t u θ (by rw [hy, Subsingleton.elim i 0]; norm_num)⟩

end FloerLinks.Greene

end
