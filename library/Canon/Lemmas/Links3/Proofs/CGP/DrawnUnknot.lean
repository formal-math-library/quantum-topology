import Canon.Bridge.Proofs.CGP.Graph.Recolour
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.Skein.CubeChart
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Published3.RibbonGraph.Unknot

/-!
# The circle drawn by a minimum and a maximum is the round unknot

The proofs on coloured triples draw the unknot by a minimum and a maximum: it is a circle in a
vertical plane, framed in this plane.  The official `Published3.RibbonGraph.unknot` is a round
circle in a horizontal plane, whose band lies in this plane as well.  A plane that turns about,
with a closed curve in it that is deformed into a circle, carries the one to the other.

## Main definitions

* `Published3.Links.DrawnUnknot.roundCircle`: the round circle as a framed knot of period one.
* `Published3.Links.DrawnUnknot.realisation`: the official unknot in normal form.

## Main results

* `Published3.Links.DrawnUnknot.exists_isCarriedBy_roundCircle`: an ambient isotopy carries the
  coloured circle of the proofs to the round one.
* `Published3.Links.DrawnUnknot.isCarriedBy_embedded`: the round circle is the unknot in normal
  form.
-/

open Set Real Canon Canon.SlicedTangle Canon.RibbonGraphExamples Function
open scoped ContDiff Manifold

noncomputable section

namespace Published3.Links.DrawnUnknot

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The first coordinate, in its plane, of the closed curve at the time `s`. -/
private def across (s t : ℝ) : ℝ :=
  (1 - s) * swell (2 * t) + s * ((1 - cos (2 * π * t)) / 2) - 1 / 2

/-- The derivative of the first coordinate. -/
private def across' (s t : ℝ) : ℝ :=
  (1 - s) * (deriv swell (2 * t) * 2) + s * (π * sin (2 * π * t))

private theorem hasDerivAt_across (s t : ℝ) : HasDerivAt (across s) (across' s t) t := by
  have h1 : HasDerivAt (fun u => swell (2 * u)) (deriv swell (2 * t) * (2 * 1)) t :=
    (contDiff_swell.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).const_mul 2)
  rw [mul_one] at h1
  have h2 : HasDerivAt (fun u : ℝ => (1 - cos (2 * π * u)) / 2) (π * sin (2 * π * t)) t := by
    refine (((((hasDerivAt_id t).const_mul (2 * π)).cos).const_sub 1).div_const 2).congr_deriv ?_
    simp
    ring
  exact ((h1.const_mul (1 - s)).add (h2.const_mul s)).sub_const _

private theorem hasDerivAt_up (t : ℝ) :
    HasDerivAt (fun t => sin (2 * π * t) / 4) (π / 2 * cos (2 * π * t)) t := by
  refine ((((hasDerivAt_id t).const_mul (2 * π)).sin).div_const 4).congr_deriv ?_
  simp
  ring

private theorem exists_int_of_eq {s t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : across s t = across s t') (hy : sin (2 * π * t) = sin (2 * π * t')) :
    ∃ k : ℤ, t' = t + k := by
  have hm : ∀ x : ℝ, (1 - cos x) / 2 ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [cos_le_one x], by linarith [neg_one_le_cos x]⟩
  have hmono : StrictMonoOn (fun w => (1 - s) * smoothTransition w + s * w) (Icc 0 1) := by
    intro a ha b hb hab
    have h1 := smoothTransition_strictMonoOn ha hb hab
    have h2 : 0 ≤ 1 - s := by linarith [hs.2]
    show (1 - s) * smoothTransition a + s * a < (1 - s) * smoothTransition b + s * b
    rcases h2.eq_or_lt with h | h
    · obtain rfl : s = 1 := by linarith
      simpa using hab
    · nlinarith [hs.1]
  have hc := hmono.injOn (hm (2 * π * t)) (hm (2 * π * t')) (by
    simp only [across, swell, show π * (2 * t) = 2 * π * t by ring,
      show π * (2 * t') = 2 * π * t' by ring] at hx
    linarith)
  have := Real.Angle.cos_sin_inj (by linarith : cos (2 * π * t) = cos (2 * π * t')) hy
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at this
  obtain ⟨k, hk⟩ := this
  refine ⟨-k, ?_⟩
  push_cast
  nlinarith [Real.pi_pos]

private theorem across'_ne_zero {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : cos (2 * π * t) = 0) :
    across' s t ≠ 0 := by
  have hsin : sin (2 * π * t) ^ 2 = 1 := by
    rw [sin_sq, h]; simp
  have hin : HasDerivAt (fun u : ℝ => (1 - cos (π * u)) / 2) (sin (π * (2 * t)) * π / 2)
      (2 * t) := by
    simpa using ((((hasDerivAt_id (2 * t)).const_mul π).cos).const_sub 1).div_const 2
  have hout : HasDerivAt smoothTransition 2 ((1 - cos (π * (2 * t))) / 2) := by
    rw [show π * (2 * t) = 2 * π * t by ring, h]
    simpa using Canon.smoothTransition_hasDerivAt_half
  have : HasDerivAt swell (2 * (sin (π * (2 * t)) * π / 2)) (2 * t) := hout.comp (2 * t) hin
  rw [across', this.deriv, show π * (2 * t) = 2 * π * t by ring]
  intro h0
  have h1 : (2 - s) * π * sin (2 * π * t) = 0 := by linear_combination h0
  have h2 : sin (2 * π * t) = 0 := (mul_eq_zero.1 h1).resolve_left
    (mul_pos (by linarith [hs.2]) pi_pos).ne'
  rw [h2] at hsin
  norm_num at hsin

/-- The point of the plane at the time `s` with the given coordinates, seen from its centre. -/
private def place (s x y : ℝ) : E3 := !₂[(1 - 3 / 2 * s) * x, s * (1 - s) * x + s * y, (1 - s) * y]

private theorem eq_zero_of_place {s x y : ℝ} (h : place s x y = 0) : x = 0 ∧ y = 0 := by
  have h0 : (1 - 3 / 2 * s) * x = 0 := congrArg (fun p : E3 => p 0) h
  have h1 : s * (1 - s) * x + s * y = 0 := congrArg (fun p : E3 => p 1) h
  have h2 : (1 - s) * y = 0 := congrArg (fun p : E3 => p 2) h
  rcases eq_or_ne s 1 with rfl | hs
  · norm_num at h0 h1
    exact ⟨h0, h1⟩
  · have hy : y = 0 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hs.symm)
    refine ⟨?_, hy⟩
    rw [hy, mul_zero, add_zero] at h1
    rcases mul_eq_zero.1 h0 with h | h
    · have : s = 2 / 3 := by linarith
      rw [this] at h1
      linarith
    · exact h

/-- The vector product. -/
private def cross (n v : E3) : E3 :=
  !₂[n 1 * v 2 - n 2 * v 1, n 2 * v 0 - n 0 * v 2, n 0 * v 1 - n 1 * v 0]

private theorem eq_zero_of_sum_sq {v : E3} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0) : v = 0 := by
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

/-- A vector at right angles to `v` is not a multiple of it, in whatever direction. -/
private theorem turned_ne_smul {n v : E3} (hn : n ≠ 0) (hv : v ≠ 0)
    (h : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0) {c d : ℝ} (hcd : c ^ 2 + d ^ 2 = 1) (a : ℝ) :
    c • cross n v + d • n ≠ a • v := fun e => by
  have e0 : c * (n 1 * v 2 - n 2 * v 1) + d * n 0 = a * v 0 := congrArg (fun p : E3 => p 0) e
  have e1 : c * (n 2 * v 0 - n 0 * v 2) + d * n 1 = a * v 1 := congrArg (fun p : E3 => p 1) e
  have e2 : c * (n 0 * v 1 - n 1 * v 0) + d * n 2 = a * v 2 := congrArg (fun p : E3 => p 2) e
  have hN : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 ≠ 0 := fun h => hn (eq_zero_of_sum_sq h)
  have hV : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≠ 0 := fun h => hv (eq_zero_of_sum_sq h)
  have hd : d * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = 0 := by
    linear_combination n 0 * e0 + n 1 * e1 + n 2 * e2 + a * h
  have hc : c * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) = 0 := by
    linear_combination (n 1 * v 2 - n 2 * v 1) * e0 + (n 2 * v 0 - n 0 * v 2) * e1 +
      (n 0 * v 1 - n 1 * v 0) * e2 + c * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * h
  rw [(mul_eq_zero.1 hd).resolve_right hN, (mul_eq_zero.1 hc).resolve_right (mul_ne_zero hN hV)]
    at hcd
  norm_num at hcd

/-- A normal of the plane at the time `s`. -/
private def normal (s : ℝ) : E3 :=
  !₂[s * (1 - s) * (1 - s), -((1 - 3 / 2 * s) * (1 - s)), (1 - 3 / 2 * s) * s]

private theorem normal_ne_zero (s : ℝ) : normal s ≠ 0 := fun h => by
  have h0 : s * (1 - s) * (1 - s) = 0 := congrArg (fun p : E3 => p 0) h
  have h1 : -((1 - 3 / 2 * s) * (1 - s)) = 0 := congrArg (fun p : E3 => p 1) h
  have h2 : (1 - 3 / 2 * s) * s = 0 := congrArg (fun p : E3 => p 2) h
  have h3 : s = 0 ∨ s = 1 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact (mul_eq_zero.1 h).imp_right fun h => by linarith
    · exact Or.inr (by linarith)
  rcases h3 with rfl | rfl
  · norm_num at h1
  · norm_num at h2

/-- The closed curve at the time `s`. -/
private def path (s t : ℝ) : E3 :=
  !₂[3 / 2 - s, s / 2, 1 - s / 2] + place s (across s t) (sin (2 * π * t) / 4)

private theorem deriv_path (s t : ℝ) :
    deriv (path s) t = place s (across' s t) (π / 2 * cos (2 * π * t)) := by
  have hx := hasDerivAt_across s t
  have hy := hasDerivAt_up t
  have h : path s = fun t => !₂[3 / 2 - s, s / 2, 1 - s / 2] +
      place s (across s t) (sin (2 * π * t) / 4) := rfl
  rw [h, deriv_const_add]
  exact deriv_vec (hx.const_mul _) ((hx.const_mul _).add (hy.const_mul _)) (hy.const_mul _)

/-- The framing of the closed curve at the time `s`. -/
private def field (s t : ℝ) : E3 :=
  cos (π * s) • cross (normal s) (place s (across' s t) (π / 2 * cos (2 * π * t))) +
    sin (π * s) • normal s

private theorem contDiff_coords {f g h : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ fun p => (!₂[f p, g p, h p] : E3) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simpa

private theorem contDiff_path : ContDiff ℝ ∞ fun p : ℝ × ℝ => path p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => swell (2 * p.2) := contDiff_swell.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => across p.1 p.2 := by
    unfold across
    fun_prop
  exact (contDiff_coords (by fun_prop) (by fun_prop) (by fun_prop)).add
    (contDiff_coords (by fun_prop) (by fun_prop) (by fun_prop))

private theorem contDiff_field : ContDiff ℝ ∞ fun p : ℝ × ℝ => field p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv swell (2 * p.2) :=
    (contDiff_infty_iff_deriv.mp contDiff_swell).2.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => across' p.1 p.2 := by
    unfold across'
    fun_prop
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      cross (normal p.1) (place p.1 (across' p.1 p.2) (π / 2 * cos (2 * π * p.2))) := by
    refine contDiff_coords ?_ ?_ ?_ <;> simp only [normal, place] <;> simp <;> fun_prop
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => normal p.1 :=
    contDiff_coords (by fun_prop) (by fun_prop) (by fun_prop)
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos (π * p.1) := by fun_prop
  have h6 : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin (π * p.1) := by fun_prop
  exact (h5.smul h3).add (h6.smul h4)

private theorem periodic_path (s : ℝ) : Periodic (path s) 1 := fun t => by
  have h : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
  simp [path, across, swell, show π * (2 * (t + 1)) = 2 * π * t + 2 * π by ring, h,
    show π * (2 * t) = 2 * π * t by ring]

private theorem velocity_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    place s (across' s t) (π / 2 * cos (2 * π * t)) ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := eq_zero_of_place h
  exact across'_ne_zero hs ((mul_eq_zero.1 h2).resolve_left (by positivity)) h1

private theorem periodic_field (s : ℝ) : Periodic (field s) 1 := fun t => by
  have h1 : deriv (path s) (t + 1) = deriv (path s) t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext (periodic_path s))
  rw [deriv_path, deriv_path] at h1
  exact congrArg (fun v => cos (π * s) • cross (normal s) v + sin (π * s) • normal s) h1

private theorem field_ne_smul {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t a : ℝ) :
    field s t ≠ a • deriv (path s) t := by
  rw [deriv_path]
  refine turned_ne_smul (normal_ne_zero s) (velocity_ne_zero hs t) ?_
    (cos_sq_add_sin_sq (π * s)) a
  simp [normal, place]
  ring

private theorem contDiff_field_right (s : ℝ) : ContDiff ℝ ∞ (field s) :=
  contDiff_field.comp (f := fun t : ℝ => (s, t)) (contDiff_const.prodMk contDiff_id)

private theorem isFraming_field {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsFraming (path s) (field s) :=
  ⟨contDiff_field_right s, periodic_field s, field_ne_smul hs⟩

private theorem exists_int_of_path_eq {s t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : path s t = path s t') : ∃ k : ℤ, t' = t + k := by
  have h1 : place s (across s t - across s t')
      (sin (2 * π * t) / 4 - sin (2 * π * t') / 4) = 0 := by
    have h2 := sub_eq_zero.2 (add_left_cancel h)
    rw [← h2]
    ext i
    fin_cases i <;> simp [place] <;> ring
  obtain ⟨h2, h3⟩ := eq_zero_of_place h1
  exact exists_int_of_eq hs (sub_eq_zero.1 h2) (by linarith)

private theorem smoothTransition_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

private theorem deriv_path_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (path s) t ≠ 0 := by
  rw [deriv_path]
  exact velocity_ne_zero hs t

private theorem path_zero : path 0 = circleCurve := by
  funext t
  ext i
  fin_cases i <;> simp [path, place, across, circleCurve]
  ring

private theorem path_one : path 1 = fun t => Skein.ofCoords3 (RibbonGraphB.roundStrand t) := by
  funext t
  rw [Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [path, place, across, RibbonGraphB.roundStrand] <;> ring

private theorem field_zero : field 0 = fun t => planeFraming (deriv circleCurve t) := by
  funext t
  rw [← path_zero, deriv_path, field]
  ext i
  fin_cases i <;> simp [cross, normal, place, planeFraming]

/-- The vector of length `π/4` from the point of the round circle towards its centre. -/
def inward (t : ℝ) : ℝ × ℝ × ℝ := (-(π / 4 * cos (2 * π * t)), -(π / 4 * sin (2 * π * t)), 0)

private theorem field_one : field 1 = fun t => Skein.ofCoords3 (inward t) := by
  funext t
  rw [field, Skein.ofCoords3_apply]
  ext i
  fin_cases i <;> simp [cross, normal, place, across', inward] <;> ring

/-- The circle drawn by a minimum and a maximum, framed in its plane. -/
def drawnCircle : SpatialFramedLink where
  numComponents := 1
  curve _ := circleCurve
  smooth _ := contDiff_circleCurve
  periodic _ := periodic_circleCurve
  deriv_ne_zero _ := deriv_circleCurve_ne_zero
  eq_imp i j _ _ h := ⟨Subsingleton.elim i j, circleCurve_injective h⟩
  framing _ t := planeFraming (deriv circleCurve t)
  isFraming _ := field_zero ▸ path_zero ▸ isFraming_field ⟨le_rfl, zero_le_one⟩

/-- The round circle of the cube, framed in its plane. -/
def roundCircle : SpatialFramedLink where
  numComponents := 1
  curve _ t := Skein.ofCoords3 (RibbonGraphB.roundStrand t)
  smooth _ := Skein.ofCoords3.contDiff.comp RibbonGraphB.contDiff_roundStrand
  periodic _ := path_one ▸ periodic_path 1
  deriv_ne_zero _ := path_one ▸ deriv_path_ne_zero ⟨zero_le_one, le_rfl⟩
  eq_imp i j _ _ h := ⟨Subsingleton.elim i j,
    exists_int_of_path_eq ⟨zero_le_one, le_rfl⟩ (path_one ▸ h)⟩
  framing _ t := Skein.ofCoords3 (inward t)
  isFraming _ := field_one ▸ path_one ▸ isFraming_field ⟨zero_le_one, le_rfl⟩

/-- **The drawn circle is isotopic to the round one**, as framed knots. -/
theorem isIsotopicVia_roundCircle :
    drawnCircle.IsIsotopicVia roundCircle (Equiv.refl (Fin 1)) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (smoothTransition p.1, p.2) :=
    (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hH := contDiff_path.comp h
  have hW := contDiff_field.comp h
  exact SpatialFramedLink.isIsotopicVia_of_family (F := drawnCircle) (G := roundCircle)
    (Equiv.refl (Fin 1)) (H := fun _ u => path (smoothTransition u))
    (W := fun _ u => field (smoothTransition u))
    (fun _ => hH) (fun _ => hW) (fun _ u => periodic_path _)
    (fun _ u => deriv_path_ne_zero (smoothTransition_mem u))
    (fun u i j _ _ h => ⟨Subsingleton.elim (α := Fin 1) i j,
      exists_int_of_path_eq (smoothTransition_mem u) h⟩)
    (fun _ u => isFraming_field (smoothTransition_mem u))
    (fun _ => (congrArg path smoothTransition.zero).trans path_zero)
    (fun _ => (congrArg field smoothTransition.zero).trans field_zero)
    (fun _ => (congrArg path smoothTransition.one).trans path_one)
    (fun _ => (congrArg field smoothTransition.one).trans field_one)

/-- An ambient isotopy carries the coloured circle of the proofs onto the round one. -/
theorem exists_isCarriedBy_roundCircle {r : ℕ} [r.AtLeastTwo] (U : UnrolledWeightModule r) :
    ∃ Φ : AmbientIsotopy, EmbeddedRibbonGraph.IsCarriedBy (Φ.toFun 1) (planeGraph U)
      (roundCircle.toFramedLink.toRibbonGraph fun _ => U).1 := by
  obtain ⟨Φ, h, hc, hf⟩ := isIsotopicVia_roundCircle
  exact ⟨Φ, drawnCircle.isCarriedBy_toRibbonGraph roundCircle (Equiv.refl (Fin 1)) _
    (fun i => ⟨h i, hc i, hf i⟩) fun _ => U⟩

variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.MonoidalCategory C]
  [CategoryTheory.RightRigidCategory C]

/-- The unknot in normal form: its band lies in the plane of the circle. -/
def realisation (X : C) : (RibbonGraph.unknot X).Realisation where
  g c := c.elim0
  side _ := inward
  isSquareShear := ⟨fun c => c.elim0, fun c => c.elim0, fun c => c.elim0, fun l => l.coupon.elim0,
    fun l => l.coupon.elim0⟩
  side_contDiff _ := by
    unfold inward
    fun_prop
  side_periodic _ _ t := by
    simp [inward, mul_add]
  side_pos ρ t _ := by
    have h : (RibbonGraph.unknot X).dirVel ρ t = deriv RibbonGraphB.roundStrand t := by
      show (RibbonGraphB.outward true) • deriv RibbonGraphB.roundStrand t = _
      simp [RibbonGraphB.outward]
    rw [h, RibbonGraphB.deriv_roundStrand]
    show 0 < RibbonGraphB.det3 _ (inward t) (0, 0, 1)
    simp only [RibbonGraphB.det3, inward]
    refine lt_of_lt_of_eq (show 0 < π ^ 2 / 8 by positivity) ?_
    linear_combination -(π ^ 2 / 8) * sin_sq_add_cos_sq (2 * π * t)
  side_leg l := l.coupon.elim0

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- A map of space carries the round circle onto every diagram in normal form that is drawn as the
unknot. -/
theorem isCarriedBy_embedded {f : E3 → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    {D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} (R : D.Realisation) (Λ : D.graph.Labelling κ Coupon)
    {V : Set (ℝ × ℝ × ℝ)}
    (hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) (fun p => f (Skein.ofCoords3 p)) V)
    (hV : D.support ⊆ V) (hfree : ∀ b, ¬ D.graph.IsFree b) (hr : D.graph.ribbons = 1)
    (hc : D.graph.coupons = 0) (ha : ∀ i, D.graph.annular i = true) (hd : ∀ i, D.graph.dir i = true)
    (hs : ∀ i, D.strand i = RibbonGraphB.roundStrand) (hi : ∀ i, R.side i = inward) {U : κ}
    (hU : ∀ i, Λ.col i = U) :
    EmbeddedRibbonGraph.IsCarriedBy f (roundCircle.toFramedLink.toRibbonGraph fun _ => U).1
      (R.embedded Λ hψ hV hfree).1 := by
  have h1 : Fintype.card {i // D.graph.annular i = true} = 1 := by
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv ha), Fintype.card_fin, hr]
  have h2 : Fintype.card {i // D.graph.annular i = false} = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun i => Bool.noConfusion ((ha i.1).symm.trans i.2)⟩
  refine EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (finCongr h1.symm) (finCongr h2.symm)
    (finCongr hc.symm) (fun i => hU _) (fun i => i.elim0) (fun c => c.elim0) (fun i t => ?_)
    (fun i => i.elim0) fun c => c.elim0
  have h : ∀ ρ, R.band (𝓡 3) (fun p => f (Skein.ofCoords3 p)) ρ t =
      tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun p => f (Skein.ofCoords3 p))
        ⟨RibbonGraphB.roundStrand t, inward t⟩ := fun ρ => by
    rw [RibbonGraphB.Diagram.Realisation.band, hd, hs, hi]
    rfl
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun p => f (Skein.ofCoords3 p))
      (RibbonGraphB.roundStrand t) = (mfderiv (𝓡 3) (𝓡 3) f
        (Skein.ofCoords3 (RibbonGraphB.roundStrand t))).comp Skein.ofCoords3 :=
    (HasMFDerivAt.comp (g := f) (RibbonGraphB.roundStrand t)
      (hf.mdifferentiable (by simp) _).hasMFDerivAt
      Skein.ofCoords3.hasFDerivAt.hasMFDerivAt).mfderiv
  refine Eq.trans ?_ (h _).symm
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun h3 (inward t)).symm)

end Published3.Links.DrawnUnknot
