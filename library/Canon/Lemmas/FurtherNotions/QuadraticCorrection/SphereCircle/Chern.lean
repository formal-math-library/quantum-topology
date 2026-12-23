/-
The Chern number of the sphere in the product of the 2-sphere and the disc.
-/
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Discs
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Turning

/-!
# The Chern number of `S² × 0`

The left multiplication by the point of the sphere is an almost complex structure of `S² × D²`.
Over each of two caps of the sphere the constant vector `1` and a tangent field are independent for
it, and along the equator the two tangent fields differ by a double turn.  So the first Chern class
has the value two on the sphere.

## Main results

* `FurtherNotions.SphereDisc.exists_isChernClass`: the first Chern class has a cocycle.
* `FurtherNotions.SphereDisc.capValue_eq_two`: its value on the sphere.
-/

open Metric Set Function Module Kirby Kirby.UnknotZeroTrace AlgebraicTopology FloerAnalysis
  FloerTheory.NegativeDefinite
open FloerAnalysis.QuaternionModel (mulUnit mulUnit_apply)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The value of a two-cochain on a disc with a section by independent pairs is the value of its
primitive by pairs on the rim. -/
theorem discValue_eq_loopValue {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX} {ψ : singularCochain X ℚ 2}
    {η : singularCochain S.Pairs ℚ 1} (h : IsPairPrimitive S ψ η)
    {s : C(closedBall (0 : ℂ) 1, S.Pairs)} (hs : ∀ a, s a ∈ S.independentPairs) :
    QuadraticCorrection.discValue ψ ((pairPoint S).comp s) = loopValue η (s.comp discRim) := by
  rw [← (pairPoint S |>.comp s).comp_id, ← QuadraticCorrection.discValue_map ℚ,
    ← h.coboundary s hs, QuadraticCorrection.discValue_coboundary, loopValue_map,
    ContinuousMap.id_comp]

/-- The vector `g - i y g` of `ℂ⁴`. -/
def complexVec (y : Fin 3 → ℝ) (g : R4) : Fin 4 → ℂ :=
  fun i => (g i : ℂ) - Complex.I * (mulUnit y g i : ℂ)

theorem continuous_complexVec : Continuous fun p : (Fin 3 → ℝ) × R4 => complexVec p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun p : (Fin 3 → ℝ) × R4 => mulUnit p.1 p.2 := by
    unfold mulUnit
    simp only [add_apply, smul_apply]
    fun_prop
  unfold complexVec
  fun_prop

variable {S : AlmostComplexPair orientation}

theorem complexDiff_place (hS : IsTurning S) {x : Filling} {v : TangentSpace (𝓡∂ 4) x} {g : R4}
    (hv : mfderiv (𝓡∂ 4) (𝓡 4) place x v = g) :
    S.complexDiff place x v = complexVec (fun i => (toFilling.symm x).1.1 i) g := by
  funext i
  have h1 : differentialAt place x v = g := hv
  have h2 : differentialAt place x (S.J x v) =
      mulUnit (fun i => (toFilling.symm x).1.1 i) g := by
    rw [← hv]
    exact hS.2 x v
  show (differentialAt place x v i : ℂ) - Complex.I * (differentialAt place x (S.J x v) i : ℂ) = _
  rw [h1, h2]
  rfl

theorem complexVec_mem (hS : IsTurning S) (x : Filling) (g : R4) :
    complexVec (fun i => (toFilling.symm x).1.1 i) g ∈ range (S.complexDiff place x) := by
  obtain ⟨v, hv⟩ := (mfderiv_place_bijective x).2 g
  exact ⟨v, complexDiff_place hS hv⟩

/-- The point of the sphere `S² × 0` over a point of a cap. -/
def capPoint (s : ℝ) (hs : s ^ 2 = 1) (z : ℂ) : Filling := toFilling (cap s hs z, toDisc 0)

theorem continuous_capPoint (s : ℝ) (hs : s ^ 2 = 1) : Continuous (capPoint s hs) :=
  toFilling.continuous.comp ((contMDiff_cap hs).continuous.prodMk continuous_const)

/-- A field tangent to the sphere along a cap. -/
def capField (s : ℝ) (z : ℂ) : R4 :=
  !₂[0, 1 + z.im ^ 2 - z.re ^ 2, -2 * z.re * z.im, -2 * s * z.re]

theorem continuous_capField (s : ℝ) : Continuous (capField s) := by
  unfold capField
  fun_prop

theorem complexVec_capField {s : ℝ} (hs : s ^ 2 = 1) (z : ℂ) :
    complexVec (fun i => capVec s z i) (capField s z) 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := capVec_apply s z
  have hn : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h : mulUnit (fun i => capVec s z i) (capField s z) 0 = 0 := by
    simp only [mulUnit_apply, h0, h1, h2, capField]
    simp
    linear_combination (1 + ‖z‖ ^ 2)⁻¹ * (2 * z.re) * ((1 - ‖z‖ ^ 2) * hs - hn)
  rw [complexVec, h]
  simp [capField]

theorem complexVec_one (y : Fin 3 → ℝ) : complexVec y !₂[1, 0, 0, 0] 0 = 1 := by
  simp [complexVec, mulUnit_apply]

/-- The two vectors are independent. -/
theorem plucker_ne_zero {s : ℝ} (hs : s ^ 2 = 1) (z : ℂ) :
    plucker (complexVec (fun i => capVec s z i) !₂[1, 0, 0, 0])
      (complexVec (fun i => capVec s z i) (capField s z)) ≠ 0 := by
  intro h
  have h1 : ∀ k, (capField s z) k = 0 := fun k => by
    have h2 := congrFun (congrFun h 0) k
    simp only [plucker, complexVec_one, complexVec_capField hs, one_mul, mul_zero, sub_zero] at h2
    simpa [complexVec] using congrArg Complex.re h2
  have h2 : 1 + z.im ^ 2 - z.re ^ 2 = 0 := by simpa [capField] using h1 1
  have h3 : s * z.re = 0 := by simpa [capField] using h1 3
  have h4 : z.re ^ 2 = 0 := by
    linear_combination s * z.re * h3 - z.re ^ 2 * hs
  nlinarith [sq_nonneg z.im]

theorem capVec_circle (s : ℝ) (z : Circle) : capVec s z = !₂[(z : ℂ).re, (z : ℂ).im, 0] := by
  ext i
  fin_cases i <;> simp [capVec, Circle.norm_coe] <;> ring

/-- On the equator the fields of the two caps differ by a double turn. -/
theorem complexVec_equator (z : Circle) :
    complexVec (fun i => capVec (-1) z i) (capField (-1) z) =
      -((z : ℂ) ^ 2) • complexVec (fun i => capVec 1 z i) (capField 1 z) := by
  have h : ((z : ℂ).re : ℂ) ^ 2 + ((z : ℂ).im : ℂ) ^ 2 = 1 := by
    have h := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    exact_mod_cast (by linarith : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1)
  rw [capVec_circle, capVec_circle]
  generalize (z : ℂ) = z at h
  obtain ⟨u, v⟩ := z
  have e : (⟨u, v⟩ : ℂ) = u + v * Complex.I := (Complex.re_add_im ⟨u, v⟩).symm
  have hI := Complex.I_sq
  funext i
  rw [Pi.smul_apply, e]
  fin_cases i
  all_goals simp [complexVec, mulUnit_apply, capField]
  · linear_combination -(Complex.I * u * (1 + (u + v * Complex.I) ^ 2)) * h
  · linear_combination (-(1 + (u + v * Complex.I) ^ 2) +
      2 * Complex.I * v * (u + v * Complex.I)) * h +
        (2 * v ^ 2 * (1 + (u + v * Complex.I) ^ 2) -
          2 * Complex.I * v ^ 3 * (u + v * Complex.I)) * hI
  · linear_combination -2 * Complex.I * u * (u + v * Complex.I) * h +
      (2 * Complex.I * u * v ^ 2 * (u + v * Complex.I) -
        2 * u * v * (1 + (u + v * Complex.I) ^ 2)) * hI
  · linear_combination (-2 * (u + v * Complex.I) +
      Complex.I * v * (1 + (u + v * Complex.I) ^ 2)) * h + 2 * v ^ 2 * (u + v * Complex.I) * hI

theorem capPoint_equator (z : Circle) :
    capPoint (-1) (by norm_num) z = capPoint 1 (by norm_num) z := by
  refine congrArg toFilling (Prod.ext (Subtype.ext ?_) rfl)
  show capVec _ _ = capVec _ _
  simp [capVec, Circle.norm_coe]

/-- The sphere `S² × 0` with the vector `1` and the tangent field, as pairs of complex vectors. -/
def capPlanes (hS : IsTurning S) (s : ℝ) (hs : s ^ 2 = 1) :
    C(closedBall (0 : ℂ) 1, (S.planeFamily place contMDiff_place
      fun x => (mfderiv_place_bijective x).1).Pairs) where
  toFun z := ⟨(⟨capPoint s hs z, by simp [hS.1]⟩, complexVec (fun i => capVec s z i) !₂[1, 0, 0, 0],
    complexVec (fun i => capVec s z i) (capField s z)),
    complexVec_mem hS (capPoint s hs z) _, complexVec_mem hS (capPoint s hs z) _⟩
  continuous_toFun := by
    have h1 : Continuous fun z : closedBall (0 : ℂ) 1 => fun i => capVec s z i :=
      continuous_pi fun i => (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := 0)).continuous.comp
        ((contDiff_capVec s).continuous.comp continuous_subtype_val)
    refine Continuous.subtype_mk ((((continuous_capPoint s hs).comp
      continuous_subtype_val).subtype_mk _).prodMk (Continuous.prodMk ?_ ?_)) _
    · exact continuous_complexVec.comp (h1.prodMk continuous_const)
    · exact continuous_complexVec.comp
        (h1.prodMk ((continuous_capField s).comp continuous_subtype_val))

/-- The sphere `S² × 0` with a section by independent pairs over each cap. -/
def capSection (hS : IsTurning S) (s : ℝ) (hs : s ^ 2 = 1) : C(closedBall (0 : ℂ) 1, S.Pairs) :=
  (S.pairsOfPlanes contMDiff_place fun x => (mfderiv_place_bijective x).1).comp (capPlanes hS s hs)

theorem capSection_mem (hS : IsTurning S) (s : ℝ) (hs : s ^ 2 = 1) (z : closedBall (0 : ℂ) 1) :
    capSection hS s hs z ∈ S.independentPairs :=
  S.mapsTo_pairsOfPlanes _ _ (plucker_ne_zero hs z)

/-- Along the equator the sections over the two caps differ by a double turn. -/
theorem capSection_equator (hS : IsTurning S) (z : Circle) :
    (capSection hS (-1) (by norm_num) (discRim z)).1 =
      ⟨(capSection hS 1 (by norm_num) (discRim z)).1.proj,
        (S.complexComb (capSection hS 1 (by norm_num) (discRim z)).1.2.1
          (capSection hS 1 (by norm_num) (discRim z)).1.2.2 (1, 0),
        S.complexComb (capSection hS 1 (by norm_num) (discRim z)).1.2.1
          (capSection hS 1 (by norm_num) (discRim z)).1.2.2 (0, -(z : ℂ) ^ 2))⟩ := by
  have hι := fun x => (mfderiv_place_bijective x).1
  have e := S.pairsToPlanes_pairsOfPlanes contMDiff_place hι
    (capPlanes hS 1 (by norm_num) (discRim z))
  set p := capSection hS 1 (by norm_num) (discRim z)
  have e1 : S.complexDiff place p.1.proj p.1.2.1 =
    complexVec (fun i => capVec 1 z i) !₂[1, 0, 0, 0] := congrArg (fun a => a.1.2.1) e
  have e2 : S.complexDiff place p.1.proj p.1.2.2 =
    complexVec (fun i => capVec 1 z i) (capField 1 z) := congrArg (fun a => a.1.2.2) e
  let q : S.Pairs := ⟨⟨p.1.proj, (S.complexComb p.1.2.1 p.1.2.2 (1, 0),
    S.complexComb p.1.2.1 p.1.2.2 (0, -(z : ℂ) ^ 2))⟩, p.2⟩
  have hq : S.pairsToPlanes contMDiff_place hι q =
      capPlanes hS (-1) (by norm_num) (discRim z) := by
    refine Subtype.ext (Prod.ext (Subtype.ext (capPoint_equator z).symm) (Prod.ext ?_ ?_))
    · refine (S.complexDiff_complexComb p.2 _ _ _).trans ?_
      show _ = complexVec (fun i => capVec (-1) z i) _
      rw [e1, e2, one_smul, zero_smul, add_zero, capVec_circle, capVec_circle]
    · refine (S.complexDiff_complexComb p.2 _ _ _).trans ?_
      show _ = complexVec (fun i => capVec (-1) z i) _
      rw [e1, e2, zero_smul, zero_add]
      exact (complexVec_equator z).symm
  have := S.pairsOfPlanes_pairsToPlanes contMDiff_place hι q
  rw [hq] at this
  exact congrArg Subtype.val this

theorem loopValue_capSection (hS : IsTurning S) {ψ : singularCochain Filling ℚ 2}
    {η : singularCochain S.Pairs ℚ 1} (h : IsPairPrimitive S ψ η) :
    loopValue η ((capSection hS (-1) (by norm_num)).comp discRim) -
      loopValue η ((capSection hS 1 (by norm_num)).comp discRim) = -2 := by
  refine h.turn ((capSection hS 1 (by norm_num)).comp discRim)
    ((capSection hS (-1) (by norm_num)).comp discRim)
    (fun z => capSection_mem hS 1 (by norm_num) (discRim z))
    (fun θ => ((1, 0), (0, -(Circle.exp θ : ℂ) ^ 2))) (fun θ => capSection_equator hS _) 2 ?_
  refine ⟨fun θ => (Real.pi + 2 * θ) * Complex.I, by fun_prop, fun θ => ?_, ?_⟩
  · have e : ((Circle.exp θ : Circle) : ℂ) = Complex.exp (θ * Complex.I) := Circle.coe_exp θ
    show Complex.exp ((Real.pi + 2 * θ) * Complex.I) =
      (1 : ℂ) * -((Circle.exp θ : Circle) : ℂ) ^ 2 - 0 * 0
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, e, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · push_cast
    ring

/-- The cone on the great circle is the flat disc. -/
theorem coneDisc_apply (z : closedBall (0 : ℂ) 1) :
    (QuadraticCorrection.coneDisc (Knot.SphereTube.tube 0) 0 0 z : R4) =
      !₂[(z : ℂ).re, (z : ℂ).im, 0, 0] := by
  show ‖(z : ℂ)‖ • Knot.SphereTube.tubeFun 0 (Complex.arg z, 0) = _
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist,
      Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

/-- The flat disc of the ball is a cap of the sphere. -/
theorem ballMap_flat {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ballMap !₂[u.re, u.im, 0, 0] = (cap 1 (by norm_num) u, toDisc 0) := by
  have hn : ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h1 : fstSq !₂[u.re, u.im, 0, 0] = ‖u‖ ^ 2 := by
    rw [hn]
    simp [fstSq, sq]
  have h2 : sndSq !₂[u.re, u.im, 0, 0] = 0 := by simp [sndSq]
  have h3 : vSq !₂[u.re, u.im, 0, 0] = 0 := by
    have h4 : disc !₂[u.re, u.im, 0, 0] = (2 - ‖u‖ ^ 2) ^ 2 := by
      rw [disc, h1, h2]
      ring
    have h5 : 0 ≤ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    rw [vSq, h4, h1, h2, Real.sqrt_sq h5]
    ring
  have h6 : uCoord !₂[u.re, u.im, 0, 0] = u := by
    rw [uCoord, h3]
    simp [cmk]
  have h7 : vCoord !₂[u.re, u.im, 0, 0] = 0 := by
    ext i
    fin_cases i <;> simp [vCoord, toPlane]
  rw [ballMap, h6, h7]

/-- The cone on the great circle is the northern cap of the sphere. -/
theorem ballMap_comp_coneDisc (hS : IsTurning S) :
    (QuadraticCorrection.ballMap fillingHomeomorph).comp
      (QuadraticCorrection.coneDisc (Knot.SphereTube.tube 0) 0 0) =
        (pairPoint S).comp (capSection hS 1 (by norm_num)) := by
  ext1 z
  show toFilling (traceHomeomorph (Trace.ball _ _)) = toFilling _
  rw [← traceHomeomorph_ball, coneDisc_apply, ballMap_flat (mem_closedBall_zero_iff.1 z.2)]

/-- The core of the handle is the southern cap of the sphere. -/
theorem coreDisc_eq (hS : IsTurning S) :
    QuadraticCorrection.coreDisc fillingHomeomorph 0 ⟨0, mem_closedBall_self zero_le_one⟩ =
      (pairPoint S).comp (capSection hS (-1) (by norm_num)) := by
  ext1 z
  show toFilling (traceHomeomorph (Trace.handle _ 0 (z, _))) = toFilling _
  rw [← traceHomeomorph_handle]
  have h : stretch 0 = 0 := by
    ext i
    fin_cases i <;> simp [stretch, toPlane]
  rw [handleMap, h]

/-- The almost complex structure has a first Chern class. -/
theorem exists_isChernClass (S : AlmostComplexPair orientation) :
    ∃ c : relativeCocycles ℤ Filling ℤ (∅ : Set Filling) 2,
      S.IsChernClass (Submodule.Quotient.mk c) := by
  obtain ⟨c, hc⟩ := S.existsUnique_isChernClass.exists
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ⟨c, hc⟩

/-- **The first Chern class has the value two on the sphere.** -/
theorem capValue_eq_two (hS : IsTurning S)
    {c : relativeCocycles ℤ Filling ℤ (∅ : Set Filling) 2}
    (hc : S.IsChernClass (Submodule.Quotient.mk c)) :
    QuadraticCorrection.capValue fillingHomeomorph c.1 0 = 2 := by
  obtain ⟨η, hη⟩ := exists_isPairPrimitive S hc c rfl
  have h := loopValue_capSection hS hη
  rw [← discValue_eq_loopValue hη (capSection_mem hS _ _),
    ← discValue_eq_loopValue hη (capSection_mem hS _ _), ← ballMap_comp_coneDisc,
    ← coreDisc_eq] at h
  have e := QuadraticCorrection.discValue_comp (Int.castAddHom ℚ) c.1
  simp only [Int.coe_castAddHom] at e
  rw [e, e] at h
  have h' : QuadraticCorrection.capValue fillingHomeomorph c.1 0 = (2 : ℚ) := by
    rw [QuadraticCorrection.capValue]
    push_cast
    linarith
  exact_mod_cast h'

end FurtherNotions.SphereDisc

end
