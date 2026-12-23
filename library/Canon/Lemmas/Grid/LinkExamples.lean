/-
The grid diagrams of the unknot and of the Hopf link: their standard links.
-/
import Canon.Lemmas.Grid.HopfFour
import Canon.Lemmas.Grid.NearGrid
import Canon.Lemmas.Grid.UnknotTwo
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Reparam
import Canon.Knot.Standard

/-!
# The links of two small grid diagrams

The standard link of the grid diagram of grid number two, `Grid.Diagram.unknotTwo`, is isotopic to
the standard unknot, and the standard link of the grid diagram `Grid.Diagram.hopfFour` of grid
number four is isotopic to the standard Hopf link `Knot.hopfLink`, the one whose two circles have
linking number `-1`.

Both diagrams have components with two columns only, so that their standard links are isotopic to
their round links (`Grid.Diagram.isotopic_gridLink_roundLink`), made of ellipses through the
centres of the decorated squares at the height `sin 2s`.  The round link of the first diagram is
joined to the plane circle by a segment of curves whose projections are round circles.  The round
link of the second is joined by a vertical motion to a copy of the Hopf link, which is the image
of the standard one under a linear map, a translation and a change of the base points.

## Main results

* `Grid.Diagram.isotopic_gridLink_unknotTwo`: the link of the diagram of grid number two is the
  unknot.
* `Grid.Diagram.isotopic_gridLink_hopfFour`: the link of the diagram `Grid.Diagram.hopfFour` of
  grid number four is the Hopf link.
-/

open scoped Manifold ContDiff

namespace Grid

namespace Diagram

/-! ### The grid diagram of the unknot -/

theorem unknotTwo_next_zero : unknotTwo.next 0 = 1 := by decide

theorem unknotTwo_X_zero : unknotTwo.X 0 = 1 := by decide

theorem unknotTwo_O_zero : unknotTwo.O 0 = 0 := rfl

theorem unknotTwo_next_next (i : Fin 2) : unknotTwo.next (unknotTwo.next i) = i := by
  revert i
  decide

theorem unknotTwo_injective : Function.Injective (unknotTwo.comp ∘ ![0]) :=
  Function.injective_of_subsingleton _

theorem unknotTwo_bijective : Function.Bijective (unknotTwo.comp ∘ ![0]) := by
  decide

theorem unknotTwo_minimalPeriod (k : Fin 1) :
    Function.minimalPeriod unknotTwo.next ((![0] : Fin 1 → Fin 2) k) = 2 :=
  minimalPeriod_eq_two unknotTwo (unknotTwo_next_next _)

theorem unknotTwo_width (k : Fin 1) :
    |((unknotTwo.next ((![0] : Fin 1 → Fin 2) k) : ℕ) : ℝ) -
      (((![0] : Fin 1 → Fin 2) k : Fin 2) : ℕ)| ≤ 2 := by
  fin_cases k
  simp [unknotTwo_next_zero]

theorem unknotTwo_height (k : Fin 1) :
    |((unknotTwo.X ((![0] : Fin 1 → Fin 2) k) : ℕ) : ℝ) -
      ((unknotTwo.O ((![0] : Fin 1 → Fin 2) k) : Fin 2) : ℕ)| ≤ 2 := by
  fin_cases k
  simp [unknotTwo_X_zero, unknotTwo_O_zero]

theorem unknotTwo_roundCurve (s : ℝ) :
    unknotTwo.roundCurve 0 s = !₂[1 - (Real.cos s + Real.sin s) / 2,
      1 + (Real.cos s - Real.sin s) / 2, Real.sin (2 * s)] := by
  ext j
  fin_cases j
  · simp [roundCurve, unknotTwo_next_zero]
    ring
  · simp [roundCurve, unknotTwo_X_zero, unknotTwo_O_zero]
    ring
  · simp [roundCurve]

/-- The round link of the grid diagram of the unknot. -/
noncomputable def unknotRound :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  unknotTwo.roundLink ![0] unknotTwo_injective unknotTwo_minimalPeriod unknotTwo_width
    unknotTwo_height

theorem unknotRound_apply (k : Fin 1) (s : ℝ) :
    unknotRound k s = !₂[1 - (Real.cos s + Real.sin s) / 2,
      1 + (Real.cos s - Real.sin s) / 2, Real.sin (2 * s)] := by
  rw [Subsingleton.elim k 0]
  exact unknotTwo_roundCurve s

theorem unknot_apply (k : Fin 1) (s : ℝ) :
    Knot.unknot k s = !₂[Real.cos s, Real.sin s, 0] := rfl

/-- A linear map of the plane of the form `(x, y) ↦ (p x - r y, r x + p y)` with
`p = (3 a - 1) / 2` and `r = (1 - a) / 2` is injective. -/
theorem eq_zero_of_similarity {a x y : ℝ}
    (h0 : (3 * a - 1) / 2 * x - (1 - a) / 2 * y = 0)
    (h1 : (1 - a) / 2 * x + (3 * a - 1) / 2 * y = 0) : x = 0 ∧ y = 0 := by
  have hpos : 0 < ((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2 := by
    nlinarith [sq_nonneg (5 * a - 2)]
  have hx : (((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2) * x = 0 := by
    linear_combination (3 * a - 1) / 2 * h0 + (1 - a) / 2 * h1
  have hy : (((3 * a - 1) / 2) ^ 2 + ((1 - a) / 2) ^ 2) * y = 0 := by
    linear_combination (3 * a - 1) / 2 * h1 - (1 - a) / 2 * h0
  exact ⟨(mul_eq_zero.1 hx).resolve_left hpos.ne', (mul_eq_zero.1 hy).resolve_left hpos.ne'⟩

/-- The round link of the grid diagram of the unknot is isotopic to the standard unknot: the
projection of every curve of the segment between them is a round circle. -/
theorem isotopic_unknotRound_unknot : unknotRound.IsotopicB Knot.unknot := by
  refine Knot.Link.isotopic_of_segment unknotRound Knot.unknot (fun a _ k t h => ?_)
    (fun a _ i j s t h => ?_)
  · have hR : DifferentiableAt ℝ (unknotRound k) t :=
      (unknotRound.contDiff k).differentiable (by simp) t
    have hU : DifferentiableAt ℝ (Knot.unknot k) t :=
      (Knot.unknot.contDiff k).differentiable (by simp) t
    have dR0 : deriv (fun s => unknotRound k s 0) t = -((-Real.sin t + Real.cos t) / 2) := by
      simp only [unknotRound_apply]
      exact ((((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).div_const 2).const_sub
        1).deriv
    have dR1 : deriv (fun s => unknotRound k s 1) t = (-Real.sin t - Real.cos t) / 2 := by
      simp only [unknotRound_apply]
      exact ((((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).div_const 2).const_add
        1).deriv
    have dU0 : deriv (fun s => Knot.unknot k s 0) t = -Real.sin t := by
      simp only [unknot_apply]
      exact (Real.hasDerivAt_cos t).deriv
    have dU1 : deriv (fun s => Knot.unknot k s 1) t = Real.cos t := by
      simp only [unknot_apply]
      exact (Real.hasDerivAt_sin t).deriv
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      deriv_euclidean_apply hR, deriv_euclidean_apply hU, dR0, dR1, dU0, dU1] at h0 h1
    obtain ⟨hs, hc⟩ := eq_zero_of_similarity (a := a) (x := -Real.sin t) (y := Real.cos t)
      (by linear_combination h0) (by linear_combination h1)
    have e := Real.sin_sq_add_cos_sq t
    rw [hc, neg_eq_zero.1 hs] at e
    norm_num at e
  · refine ⟨Subsingleton.elim i j, ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unknotRound_apply, unknot_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    obtain ⟨hc, hs⟩ := eq_zero_of_similarity (a := a) (x := Real.cos s - Real.cos t)
      (y := Real.sin s - Real.sin t) (by linear_combination h0) (by linear_combination h1)
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (sub_eq_zero.1 hc) (sub_eq_zero.1 hs)

/-- **The standard link of the grid diagram of the unknot is the unknot**, up to isotopy. -/
theorem isotopic_gridLink_unknotTwo :
    (unknotTwo.gridLink ![0] unknotTwo_injective).IsotopicB Knot.unknot :=
  (isotopic_gridLink_roundLink unknotTwo ![0] unknotTwo_injective unknotTwo_minimalPeriod
    unknotTwo_width unknotTwo_height).trans isotopic_unknotRound_unknot

/-! ### The grid diagram of the Hopf link -/

theorem hopfFour_next_zero : hopfFour.next 0 = 2 := by decide

theorem hopfFour_next_one : hopfFour.next 1 = 3 := by decide

theorem hopfFour_X_zero : hopfFour.X 0 = 2 := by decide

theorem hopfFour_X_one : hopfFour.X 1 = 3 := by decide

theorem hopfFour_O_apply (i : Fin 4) : hopfFour.O i = i := rfl

theorem hopfFour_next_next (i : Fin 4) : hopfFour.next (hopfFour.next i) = i := by
  revert i
  decide

theorem hopfFour_injective : Function.Injective (hopfFour.comp ∘ ![0, 1]) := by
  decide

theorem hopfFour_bijective : Function.Bijective (hopfFour.comp ∘ ![0, 1]) := by
  decide

theorem hopfFour_minimalPeriod (k : Fin 2) :
    Function.minimalPeriod hopfFour.next ((![0, 1] : Fin 2 → Fin 4) k) = 2 :=
  minimalPeriod_eq_two hopfFour (hopfFour_next_next _)

theorem hopfFour_width (k : Fin 2) :
    |((hopfFour.next ((![0, 1] : Fin 2 → Fin 4) k) : ℕ) : ℝ) -
      (((![0, 1] : Fin 2 → Fin 4) k : Fin 4) : ℕ)| ≤ 2 := by
  fin_cases k
  · simp [hopfFour_next_zero]
  · simp [hopfFour_next_one]
    norm_num

theorem hopfFour_height (k : Fin 2) :
    |((hopfFour.X ((![0, 1] : Fin 2 → Fin 4) k) : ℕ) : ℝ) -
      ((hopfFour.O ((![0, 1] : Fin 2 → Fin 4) k) : Fin 4) : ℕ)| ≤ 2 := by
  fin_cases k
  · simp [hopfFour_X_zero, hopfFour_O_apply]
  · simp [hopfFour_X_one, hopfFour_O_apply]
    norm_num

theorem hopfFour_roundCurve_zero (s : ℝ) :
    hopfFour.roundCurve 0 s = !₂[3 / 2 - Real.cos s - Real.sin s,
      3 / 2 + Real.cos s - Real.sin s, Real.sin (2 * s)] := by
  ext j
  fin_cases j
  · simp [roundCurve, hopfFour_next_zero]
    ring
  · simp [roundCurve, hopfFour_X_zero, hopfFour_O_apply]
    ring
  · simp [roundCurve]

theorem hopfFour_roundCurve_one (s : ℝ) :
    hopfFour.roundCurve 1 s = !₂[5 / 2 - Real.cos s - Real.sin s,
      5 / 2 + Real.cos s - Real.sin s, Real.sin (2 * s)] := by
  ext j
  fin_cases j
  · simp [roundCurve, hopfFour_next_one]
    ring
  · simp [roundCurve, hopfFour_X_one, hopfFour_O_apply]
    ring
  · simp [roundCurve]
/-- The linear map `(x, y, z) ↦ (x - u y - u z, u x + y + u z, z)` of `ℝ³`: a rotation of the
plane of the first two coordinates, a dilation of it and a shear along it. -/
noncomputable def hopfTurn (u : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[p 0 - u * p 1 - u * p 2, u * p 0 + p 1 + u * p 2, p 2]
      map_add' := fun p q => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
          ring
        · simp
      map_smul' := fun c p => by
        ext i
        fin_cases i
        · simp
          ring
        · simp
          ring
        · simp }

theorem hopfTurn_apply (u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    hopfTurn u p = !₂[p 0 - u * p 1 - u * p 2, u * p 0 + p 1 + u * p 2, p 2] := rfl

theorem hopfTurn_zero (p : EuclideanSpace ℝ (Fin 3)) : hopfTurn 0 p = p := by
  ext i
  fin_cases i <;> simp [hopfTurn_apply]

theorem hopfTurn_injective (u : ℝ) : Function.Injective (hopfTurn u) := by
  intro p q h
  have h0 : p 0 - u * p 1 - u * p 2 = q 0 - u * q 1 - u * q 2 := by
    simpa [hopfTurn_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : u * p 0 + p 1 + u * p 2 = u * q 0 + q 1 + u * q 2 := by
    simpa [hopfTurn_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : p 2 = q 2 := by
    simpa [hopfTurn_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  have hb : (1 + u ^ 2) * (p 1 - q 1) = 0 := by
    rw [h2] at h0 h1
    linear_combination h1 - u * h0
  have hb' : p 1 = q 1 := by
    rcases mul_eq_zero.1 hb with h | h
    · nlinarith [sq_nonneg u]
    · linarith
  have ha : p 0 = q 0 := by
    rw [h2, hb'] at h0
    linarith
  ext i
  fin_cases i
  · exact ha
  · exact hb'
  · exact h2

theorem contDiff_hopfTurn :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => hopfTurn p.1 p.2 := by
  have hc : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.1 := contDiff_fst
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact ((hc 0).sub (hu.mul (hc 1))).sub (hu.mul (hc 2))
  · exact ((hu.mul (hc 0)).add (hc 1)).add (hu.mul (hc 2))
  · exact hc 2

/-- The standard Hopf link moved by the linear map `(x, y, z) ↦ (x - y - z, x + y + z, z)` and a
translation, each circle being run from a quarter of a turn later: its projection to the plane of
the first two coordinates consists of two round circles. -/
noncomputable def hopfFlat :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  (Knot.hopfLink.mapAffine (hopfTurn 1) (hopfTurn_injective 1) !₂[3 / 2, 3 / 2, 0]).reparam
    (fun _ t => t + Real.pi / 2) (fun _ => contDiff_id.add contDiff_const)
    (fun _ t => by
      have hd : HasDerivAt (fun t : ℝ => t + Real.pi / 2) 1 t := (hasDerivAt_id t).add_const _
      rw [hd.deriv]
      exact one_pos)
    (fun _ t => by ring)

theorem hopfFlat_zero (s : ℝ) :
    hopfFlat 0 s = !₂[3 / 2 - Real.cos s - Real.sin s, 3 / 2 + Real.cos s - Real.sin s, 0] := by
  have h : hopfFlat 0 s =
      hopfTurn 1 (Knot.hopfCurve 0 (s + Real.pi / 2)) + !₂[3 / 2, 3 / 2, 0] := rfl
  rw [h]
  ext j
  fin_cases j
  · simp [hopfTurn_apply, Knot.hopfCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · simp [hopfTurn_apply, Knot.hopfCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · simp [hopfTurn_apply, Knot.hopfCurve]

theorem hopfFlat_one (s : ℝ) :
    hopfFlat 1 s =
      !₂[5 / 2 - Real.cos s - Real.sin s, 5 / 2 + Real.cos s - Real.sin s, Real.cos s] := by
  have h : hopfFlat 1 s =
      hopfTurn 1 (Knot.hopfCurve 1 (s + Real.pi / 2)) + !₂[3 / 2, 3 / 2, 0] := rfl
  rw [h]
  ext j
  fin_cases j
  · simp [hopfTurn_apply, Knot.hopfCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · simp [hopfTurn_apply, Knot.hopfCurve, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  · simp [hopfTurn_apply, Knot.hopfCurve, Real.sin_add_pi_div_two]

/-- The standard Hopf link is isotopic to its flattened copy. -/
theorem isotopic_hopfLink_hopfFlat : Knot.hopfLink.IsotopicB hopfFlat :=
  (Knot.Link.isotopic_of_linearFamily Knot.hopfLink Knot.hopfLink
    (Knot.hopfLink.mapAffine (hopfTurn 1) (hopfTurn_injective 1) !₂[3 / 2, 3 / 2, 0])
    hopfTurn (fun u => u • !₂[3 / 2, 3 / 2, 0]) contDiff_hopfTurn
    (contDiff_id.smul contDiff_const) (fun u _ => hopfTurn_injective u)
    (fun i t => by simp [hopfTurn_zero]) (fun i t => by simp)).trans
    (Knot.Link.isotopic_reparam _ _ _ _ _)

/-- The round link of the grid diagram of the Hopf link. -/
noncomputable def hopfRound :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  hopfFour.roundLink ![0, 1] hopfFour_injective hopfFour_minimalPeriod hopfFour_width
    hopfFour_height

theorem hopfRound_zero (s : ℝ) :
    hopfRound 0 s = !₂[3 / 2 - Real.cos s - Real.sin s, 3 / 2 + Real.cos s - Real.sin s,
      Real.sin (2 * s)] :=
  hopfFour_roundCurve_zero s

theorem hopfRound_one (s : ℝ) :
    hopfRound 1 s = !₂[5 / 2 - Real.cos s - Real.sin s, 5 / 2 + Real.cos s - Real.sin s,
      Real.sin (2 * s)] :=
  hopfFour_roundCurve_one s

/-- The two first coordinates of a point of the round link of the Hopf diagram and of the
corresponding point of the flattened Hopf link agree. -/
theorem hopfFlat_apply_zero (k : Fin 2) (s : ℝ) : hopfFlat k s 0 = hopfRound k s 0 := by
  fin_cases k
  · simp [hopfFlat_zero, hopfRound_zero]
  · simp [hopfFlat_one, hopfRound_one]

theorem hopfFlat_apply_one (k : Fin 2) (s : ℝ) : hopfFlat k s 1 = hopfRound k s 1 := by
  fin_cases k
  · simp [hopfFlat_zero, hopfRound_zero]
  · simp [hopfFlat_one, hopfRound_one]

theorem deriv_hopfRound_zero (k : Fin 2) (s : ℝ) :
    deriv (fun t => hopfRound k t 0) s = Real.sin s - Real.cos s := by
  have h : ∀ c : ℝ, HasDerivAt (fun t => c - Real.cos t - Real.sin t)
      (Real.sin s - Real.cos s) s := fun c =>
    (((Real.hasDerivAt_cos s).const_sub c).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring)
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · simp only [hopfRound_zero]
    exact (h _).deriv
  · simp only [hopfRound_one]
    exact (h _).deriv

theorem deriv_hopfRound_one (k : Fin 2) (s : ℝ) :
    deriv (fun t => hopfRound k t 1) s = -Real.sin s - Real.cos s := by
  have h : ∀ c : ℝ, HasDerivAt (fun t => c + Real.cos t - Real.sin t)
      (-Real.sin s - Real.cos s) s := fun c =>
    ((Real.hasDerivAt_cos s).const_add c).sub (Real.hasDerivAt_sin s)
  revert k
  rw [Fin.forall_fin_two]
  constructor
  · simp only [hopfRound_zero]
    exact (h _).deriv
  · simp only [hopfRound_one]
    exact (h _).deriv

/-- The round link of the Hopf diagram is isotopic to the flattened Hopf link: on the segment
between them the points move vertically, and the two circles stay disjoint. -/
theorem isotopic_hopfRound_hopfFlat : hopfRound.IsotopicB hopfFlat := by
  refine Knot.Link.isotopic_of_segment hopfRound hopfFlat (fun a _ k t h => ?_)
    (fun a ha i j s t h => ?_)
  · have hR : DifferentiableAt ℝ (hopfRound k) t :=
      (hopfRound.contDiff k).differentiable (by simp) t
    have hF : DifferentiableAt ℝ (hopfFlat k) t :=
      (hopfFlat.contDiff k).differentiable (by simp) t
    have e0 : (fun s => hopfFlat k s 0) = fun s => hopfRound k s 0 :=
      funext (hopfFlat_apply_zero k)
    have e1 : (fun s => hopfFlat k s 1) = fun s => hopfRound k s 1 :=
      funext (hopfFlat_apply_one k)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      deriv_euclidean_apply hR, deriv_euclidean_apply hF, e0, e1, deriv_hopfRound_zero,
      deriv_hopfRound_one] at h0 h1
    have hs : Real.sin t = 0 := by linarith
    have hc : Real.cos t = 0 := by linarith
    have e := Real.sin_sq_add_cos_sq t
    rw [hs, hc] at e
    norm_num at e
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hopfFlat_apply_zero,
      hopfFlat_apply_one] at h0 h1 h2
    have h0' : hopfRound i s 0 = hopfRound j t 0 := by linear_combination h0
    have h1' : hopfRound i s 1 = hopfRound j t 1 := by linear_combination h1
    have es := Real.sin_sq_add_cos_sq s
    have et := Real.sin_sq_add_cos_sq t
    clear h h0 h1
    revert i j
    rw [Fin.forall_fin_two]
    constructor
    · rw [Fin.forall_fin_two]
      constructor
      · intro h2 h0' h1'
        simp only [hopfRound_zero, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          at h0' h1'
        exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)⟩
      · intro h2 h0' h1'
        exfalso
        simp only [hopfRound_zero, hopfRound_one, hopfFlat_zero, hopfFlat_one, PiLp.toLp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons] at h0' h1' h2
        have hc : Real.cos s = Real.cos t := by linarith
        have hs : Real.sin t - Real.sin s = 1 := by linarith
        have hm : (Real.sin t - Real.sin s) * (Real.sin t + Real.sin s) = 0 := by
          linear_combination et - es + (Real.cos s + Real.cos t) * hc
        rw [hs, one_mul] at hm
        have hst : Real.sin t = 1 / 2 := by linarith
        have hss : Real.sin s = -1 / 2 := by linarith
        rw [Real.sin_two_mul, Real.sin_two_mul, hss, hst, hc] at h2
        have hg : (2 - a) * Real.cos t = 0 := by linear_combination -h2
        have hg' : Real.cos t = 0 := by
          rcases mul_eq_zero.1 hg with h | h
          · linarith [ha.2]
          · exact h
        rw [hst, hg'] at et
        norm_num at et
    · rw [Fin.forall_fin_two]
      constructor
      · intro h2 h0' h1'
        exfalso
        simp only [hopfRound_zero, hopfRound_one, hopfFlat_zero, hopfFlat_one, PiLp.toLp_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons] at h0' h1' h2
        have hc : Real.cos s = Real.cos t := by linarith
        have hs : Real.sin s - Real.sin t = 1 := by linarith
        have hm : (Real.sin s - Real.sin t) * (Real.sin s + Real.sin t) = 0 := by
          linear_combination es - et - (Real.cos s + Real.cos t) * hc
        rw [hs, one_mul] at hm
        have hss : Real.sin s = 1 / 2 := by linarith
        have hst : Real.sin t = -1 / 2 := by linarith
        rw [Real.sin_two_mul, Real.sin_two_mul, hss, hst, hc] at h2
        have hg : (2 - a) * Real.cos t = 0 := by linear_combination h2
        have hg' : Real.cos t = 0 := by
          rcases mul_eq_zero.1 hg with h | h
          · linarith [ha.2]
          · exact h
        rw [hst, hg'] at et
        norm_num at et
      · intro h2 h0' h1'
        simp only [hopfRound_one, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          at h0' h1'
        exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (by linarith) (by linarith)⟩

/-- **The standard link of the grid diagram of the Hopf link is the Hopf link**, up to isotopy:
it is isotopic to its round link, that to the flattened Hopf link by a vertical motion, and that to
the standard Hopf link by a family of linear maps, a translation and a change of base points. -/
theorem isotopic_gridLink_hopfFour :
    (hopfFour.gridLink ![0, 1] hopfFour_injective).IsotopicB Knot.hopfLink :=
  (isotopic_gridLink_roundLink hopfFour ![0, 1] hopfFour_injective hopfFour_minimalPeriod
    hopfFour_width hopfFour_height).trans
    (isotopic_hopfRound_hopfFlat.trans isotopic_hopfLink_hopfFlat.symm)

end Diagram

end Grid
