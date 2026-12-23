/-
The products of formula (27) for the product of the 2-sphere and the circle.
-/
import Canon.Lemmas.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.SurgeryProducts
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Chern
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Handlebody
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.SphereCircle.Restriction
import Canon.Lemmas.SingularCohomology.One

/-!
# The products of `S² × S¹`

The class of `H¹(S² × S¹; ℂ/aℤ)` with the value `t` on the circles has a lift `x` in `S² × D²` with
`x · x = 0` and `x · c = 2t`, for the complex spin structure that restricts to the class of minus
the field of the circles.

## Main definitions

* `FurtherNotions.SphereDisc.circleClass a t`: the class with the value `t` on the circles.

## Main results

* `FurtherNotions.SphereDisc.exists_lift`: its lift.
* `FurtherNotions.SphereDisc.exists_products`: its products.
-/

open Metric Set Function Module Kirby Kirby.UnknotZeroTrace AlgebraicTopology
open FloerTheory.NegativeDefinite FurtherNotions.QuadraticCorrection
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.SphereDisc

/-- The second coordinate of `S² × S¹`. -/
def angle : C(BordismB.SphereCircle.Carrier, Circle) :=
  ⟨fun p => (BordismB.SphereCircle.prod p).2,
    (continuous_snd.comp BordismB.SphereCircle.prod.contMDiff.continuous)⟩

/-- The circle at a point of the sphere. -/
def circleAt (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    C(Circle, BordismB.SphereCircle.Carrier) where
  toFun z := BordismB.SphereCircle.prod.symm (y, z)
  continuous_toFun := BordismB.SphereCircle.prod.symm.contMDiff.continuous.comp (by fun_prop)

/-- The class of `S² × S¹` with the value `t` on the circles. -/
def circleClass (a t : ℂ) :
    singularCohomologyB ℤ BordismB.SphereCircle.Carrier (ℂ ⧸ AddSubgroup.zmultiples a) 1 :=
  singularCohomologyB.map ℤ _ 1 angle ((singularCohomologyOneCircle ℤ _).symm t)

/-- The value of a cocycle on the circle is that of its class. -/
theorem loopValue_id {R G : Type} [CommRing R] [AddCommGroup G] [Module R G]
    (v : singularCocyclesB R Circle G 1) : loopValue v.1 (ContinuousMap.id Circle) =
      singularCohomologyOneCircle R G (Submodule.Quotient.mk v) := by
  rw [singularCohomologyOneCircle_mk]
  refine congrArg v.1 (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
  show Circle.exp _ = Circle.exp _
  congr 1
  simp

/-- The second coordinate runs once along each circle. -/
theorem angle_comp_circleAt (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    angle.comp (circleAt y) = ContinuousMap.id Circle :=
  ContinuousMap.ext fun z => congrArg Prod.snd (BordismB.SphereCircle.prod.apply_symm_apply (y, z))

/-- The value of the class on the circles. -/
theorem evalLoop_circleClass (a t : ℂ) (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples a)
      (FundamentalGroup.circleLoop (circleAt y)) (circleClass a t) =
        (t : ℂ ⧸ AddSubgroup.zmultiples a) := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneCircle ℤ (ℂ ⧸ AddSubgroup.zmultiples a)).symm t)
  rw [circleClass, ← hv, singularCohomologyB.map_mk, evalLoop_circleLoop_mk]
  refine (loopValue_map (R := ℤ) v.1 angle (circleAt y)).trans ?_
  rw [angle_comp_circleAt, loopValue_id, hv, LinearEquiv.apply_symm_apply]

/-- A map of the coefficients takes the value of the class with the value `t` on the circles to
that of the class with the image of `t` as value. -/
theorem evalLoop_circleClass_map {a b s t : ℂ}
    {f : ℂ ⧸ AddSubgroup.zmultiples a →+ ℂ ⧸ AddSubgroup.zmultiples b} (hf : f t = s)
    {x : BordismB.SphereCircle.Carrier} (γ : Path x x) :
    singularCohomologyB.evalLoop ℤ _ γ (circleClass b s) =
      f (singularCohomologyB.evalLoop ℤ _ γ (circleClass a t)) := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneCircle ℤ (ℂ ⧸ AddSubgroup.zmultiples a)).symm t)
  let v' : singularCocyclesB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples b) 1 := ⟨f ∘ v.1, by
    refine LinearMap.mem_ker.2
      ((singularCoboundary_comp_addMonoidHom_ringChange ℤ ℤ f v.1).trans ?_)
    rw [show singularCoboundary ℤ Circle _ 1 v.1 = 0 from v.2]
    exact funext fun _ => map_zero f⟩
  have hv' : Submodule.Quotient.mk v' =
      (singularCohomologyOneCircle ℤ (ℂ ⧸ AddSubgroup.zmultiples b)).symm s := by
    refine (LinearEquiv.eq_symm_apply _).2 ((loopValue_id v').symm.trans (Eq.trans ?_ hf))
    refine congrArg f ((loopValue_id v).trans ?_)
    rw [hv, LinearEquiv.apply_symm_apply]
  rw [circleClass, circleClass, ← hv, ← hv', singularCohomologyB.map_mk, singularCohomologyB.map_mk]
  rfl

/-- The class vanishes for the values in `aℤ`. -/
theorem circleClass_self (a : ℂ) : circleClass a a = 0 := by
  rw [circleClass, (QuotientAddGroup.eq_zero_iff a).2 (AddSubgroup.mem_zmultiples a), map_zero,
    map_zero]

/-- A complex cocycle of `S² × S¹` with the value `t` on the circles gives the class. -/
theorem exists_cocycle (t : ℂ) :
    ∃ v : singularCocyclesB ℂ BordismB.SphereCircle.Carrier ℂ 1,
      (∀ y, loopValue v.1 (circleAt y) = t) ∧
      ∀ a : ℂ, ∃ v' : singularCocyclesB ℤ BordismB.SphereCircle.Carrier
          (ℂ ⧸ AddSubgroup.zmultiples a) 1,
        Submodule.Quotient.mk v' = circleClass a t ∧
          ∀ s, v'.1 s = ((v.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ ((singularCohomologyOneCircle ℂ ℂ).symm t)
  have hvt : loopValue v.1 (ContinuousMap.id Circle) = t := by
    rw [loopValue_id, hv, LinearEquiv.apply_symm_apply]
  refine ⟨singularCocycleMap ℂ ℂ 1 angle v, fun y => ?_, fun a => ?_⟩
  · refine (loopValue_map (R := ℂ) v.1 angle (circleAt y)).trans ?_
    rw [angle_comp_circleAt, hvt]
  let π : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples a := QuotientAddGroup.mk' (AddSubgroup.zmultiples a)
  let v' : singularCocyclesB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples a) 1 := ⟨π ∘ v.1, by
    refine LinearMap.mem_ker.2
      ((singularCoboundary_comp_addMonoidHom_ringChange ℂ ℤ π v.1).trans ?_)
    rw [show singularCoboundary ℂ Circle ℂ 1 v.1 = 0 from v.2]
    exact funext fun _ => map_zero π⟩
  refine ⟨singularCocycleMap ℤ _ 1 angle v', ?_, fun s => rfl⟩
  rw [circleClass, ← singularCohomologyB.map_mk]
  refine congrArg _ ((LinearEquiv.eq_symm_apply _).2 ?_)
  exact (loopValue_id v').symm.trans (congrArg π hvt)

/-- The rim of the disc across the tube is a circle. -/
theorem crossDisc_rim (z : Circle) : QuadraticCorrection.ballMap fillingHomeomorph
    (crossDisc (Knot.SphereTube.tube 0) 0 2 (discRim z)) =
      boundaryIncl (circleAt (cap 1 (by norm_num) (√(2 / 5) : ℝ)) z) := by
  set p : EuclideanSpace ℝ (Fin 4) := Knot.SphereTube.tubeFun 0 (0, 2 * (z : ℂ)) with hpd
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    linarith
  have hr : Knot.SphereTube.rho (0, 2 * (z : ℂ)) = √5 := by
    rw [Knot.SphereTube.rho, norm_mul, Circle.norm_coe]
    norm_num
  have h5 : (√5)⁻¹ ^ 2 = (1 / 5 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h0 : p 0 = (√5)⁻¹ := by
    rw [hpd, Knot.SphereTube.tubeFun_apply_zero, hr, Real.cos_zero, mul_one]
  have h1 : p 1 = 0 := by
    rw [hpd, Knot.SphereTube.tubeFun_apply_one, Real.sin_zero, mul_zero]
  have h2 : p 2 = (√5)⁻¹ * (2 * (z : ℂ).re) := by
    rw [hpd, Knot.SphereTube.tubeFun_apply_two, hr]
    simp [Knot.SphereTube.twist]
  have h3 : p 3 = (√5)⁻¹ * (2 * (z : ℂ).im) := by
    rw [hpd, Knot.SphereTube.tubeFun_apply_three, hr]
    simp [Knot.SphereTube.twist]
  have hA : fstSq p = 1 / 5 := by
    rw [fstSq, h0, h1, h5]
    norm_num
  have hB : sndSq p = 4 / 5 := by
    rw [sndSq, h2, h3]
    linear_combination 4 * ((z : ℂ).re ^ 2 + (z : ℂ).im ^ 2) * h5 + 4 / 5 * hz
  have hd : √(disc p) = 3 / 5 := by
    rw [disc, hA, hB]
    norm_num
  have hu : uCoord p = ((√(2 / 5) : ℝ) : ℂ) := by
    have hv1 : vSq p = 1 := by
      rw [vSq, hA, hB, hd]
      norm_num
    rw [uCoord, hv1, h0, h1]
    have e : (√(1 - 1 / 2) : ℝ)⁻¹ * (√5)⁻¹ = √(2 / 5) := by
      rw [← mul_inv, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_inv]
      norm_num
    rw [smul_cmk, e, mul_zero]
    rfl
  have hv : vCoord p = toPlane z := by
    have hu1 : uSq p = 2 / 5 := by
      rw [uSq, hA, hB, hd]
      norm_num
    have e : (√(1 - 2 / 5 / 2) : ℝ)⁻¹ * ((√5)⁻¹ * 2) = 1 := by
      rw [← mul_assoc, ← mul_inv, ← Real.sqrt_mul (by norm_num),
        show ((1 : ℝ) - 2 / 5 / 2) * 5 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [vCoord, hu1, h2, h3]
    ext i
    fin_cases i
    · show _ * ((√5)⁻¹ * (2 * (z : ℂ).re)) = (z : ℂ).re
      linear_combination (z : ℂ).re * e
    · show _ * ((√5)⁻¹ * (2 * (z : ℂ).im)) = (z : ℂ).im
      linear_combination (z : ℂ).im * e
  show toFilling (UnknotZeroTrace.ballMap p) = toFilling _
  rw [UnknotZeroTrace.ballMap, hu, hv, circleAt, ContinuousMap.coe_mk, Diffeomorph.apply_symm_apply]

/-- The class with the value `t` on the circles has a lift in `S² × D²` with the value `t` on the
disc across the tube. -/
theorem exists_lift (a t : ℂ) : ∃ x : relativeCocycles ℂ Filling ℂ ((𝓡∂ 4).boundary Filling) 2,
    (∃ (b : singularCochain Filling (ℂ ⧸ AddSubgroup.zmultiples a) 1)
      (v : singularCocyclesB ℤ BordismB.SphereCircle.Carrier (ℂ ⧸ AddSubgroup.zmultiples a) 1),
      singularCochainMap ℤ _ 1 boundaryIncl b = v ∧ Submodule.Quotient.mk v = circleClass a t ∧
        ∀ s, singularCoboundary ℤ Filling _ 1 b s =
          ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a)) ∧
    ∀ i, crossValue fillingHomeomorph x.1 i = t := by
  obtain ⟨v, hv, hva⟩ := exists_cocycle t
  obtain ⟨v', hv', hvv⟩ := hva a
  have hj := isBoundary
  let b := singularCochainExtend ℂ ℂ 1 boundaryIncl v.1
  have hb : singularCochainMap ℂ ℂ 1 boundaryIncl b = v.1 :=
    singularCochainMap_singularCochainExtend 1 boundaryIncl hj.2.1.injective v.1
  have hδb : singularCoboundary ℂ Filling ℂ 1 b ∈
      relativeCocycles ℂ Filling ℂ ((𝓡∂ 4).boundary Filling) 2 := by
    refine mem_relativeCocycles_iff.2 ⟨?_, singularCoboundary_singularCoboundary _ _⟩
    rw [← hj.2.2.1]
    refine mem_relativeCochains_range_of_singularCochainMap_eq_zero (R := ℂ) hj.2.1 ?_
    rw [singularCochainMap_singularCoboundary, hb]
    exact v.2
  let π : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples a := QuotientAddGroup.mk' (AddSubgroup.zmultiples a)
  refine ⟨⟨_, hδb⟩, ⟨π ∘ b, v', funext fun s => ?_, hv', fun s => ?_⟩, fun i => ?_⟩
  · rw [hvv, ← hb]
    rfl
  · exact congrFun (singularCoboundary_comp_addMonoidHom_ringChange ℂ ℤ π b) s
  · obtain rfl := Subsingleton.elim i 0
    rw [crossValue, discValue_coboundary, ← hv (cap 1 (by norm_num) (√(2 / 5) : ℝ)), ← hb,
      loopValue_map]
    exact congrArg (loopValue b) (ContinuousMap.ext crossDisc_rim)

/-- **The products of `S² × S¹`.**  Some complex spin structure of `S² × D²` restricts to the class
of minus the field of the circles and has a Chern class `c`, and the class with the value `t` on
the circles has a lift `x` with `x · x = 0` and `x · c = 2t`. -/
theorem exists_products (a t : ℂ) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (S : FloerAnalysis.AlmostComplexPair orientation)
      (c : relativeCocycles ℤ Filling ℤ (∅ : Set Filling) 2)
      (x : relativeCocycles ℂ Filling ℂ ((𝓡∂ 4).boundary Filling) 2)
      (z : singularChain Filling (2 + 2)),
      IsTwoHandlebody L Filling orientation ∧
      BordismB.SphereCircle.manifold.orientation.IsBoundary boundaryIncl orientation ∧
      FloerAnalysis.RestrictsTo (-BordismB.SphereCircle.manifold.orientation) boundaryIncl S.spinC
        (Manifold.VectorFieldClass.mk _ isRelativeVectorField_neg_circleField) ∧
      S.IsChernClass (Submodule.Quotient.mk c) ∧
      (∃ (b : singularCochain Filling (ℂ ⧸ AddSubgroup.zmultiples a) 1)
        (v : singularCocyclesB ℤ BordismB.SphereCircle.Carrier (ℂ ⧸ AddSubgroup.zmultiples a) 1),
        singularCochainMap ℤ _ 1 boundaryIncl b = v ∧ Submodule.Quotient.mk v = circleClass a t ∧
          ∀ s, singularCoboundary ℤ Filling _ 1 b s =
            ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a)) ∧
      Manifold.IsFundamentalCycle orientation z ∧
      0 = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 x.1) z ∧
      2 * t = Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.mul ℂ ℂ) 2 2 x.1 fun s => ((c.1 s : ℤ) : ℂ)) z := by
  obtain ⟨L, hL⟩ := exists_isTwoHandlebody
  obtain ⟨S, hS⟩ := exists_isTurning
  obtain ⟨c, hc⟩ := exists_isChernClass S
  have : T2Space Filling := inferInstanceAs (T2Space Space)
  have : CompactSpace Filling := inferInstanceAs (CompactSpace Space)
  obtain ⟨z, hz⟩ := @Manifold.exists_isFundamentalCycle_halfSpace 3 Filling _ _
    (inferInstanceAs (IsManifold (𝓡∂ 4) ∞ Filling)) _ _ orientation
  obtain ⟨x, hx, hcross⟩ := exists_lift a t
  have hT := Knot.SphereTube.preservesOrientation_tube 0
  refine ⟨L, S, c, x, z, hL, isBoundary, restrictsTo hS, hc, hx, hz, ?_, ?_⟩
  · rw [linearCombination_cochainCup_self hT isTwoHandlebodyData hz]
    simp [Knot.SphereTube.sphereLinkingNumber_corePair_tube]
  · rw [linearCombination_cochainCup_intCast hT isTwoHandlebodyData hz _
      (mem_relativeCocycles_iff.1 c.2).2]
    simp only [hcross, Fin.sum_univ_one]
    rw [capValue_eq_two hS hc]
    norm_num

end FurtherNotions.SphereDisc

end
