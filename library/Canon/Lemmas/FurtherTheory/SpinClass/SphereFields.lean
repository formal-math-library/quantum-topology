/-
Vector fields without zeros on the 3-sphere that are not homotopic.
-/
import Canon.Lemmas.Brouwer.HopfMap
import Canon.Lemmas.EulerStructure.ExteriorSpinor
import Canon.Lemmas.EulerStructure.SphereField

/-!
# Fields on the 3-sphere that are not homotopic

In the quaternion frame the vector fields `x ↦ x i` and `x ↦ i x` have the coefficients `i` and
`x̄ i x`.  The second is the Hopf map, which is essential, so no homotopy of fields without zeros on
the whole sphere joins the two, although one does off any point.

## Main results

* `SmoothEulerStructure.exists_quot_mk_ne_sphereThree`: homotopy on the whole sphere has more than
  one class.
-/

open scoped Manifold ContDiff Quaternion unitInterval
open Set Metric

noncomputable section

namespace SmoothEulerStructure

/-- The quaternion `i`. -/
def imagQuat : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

/-- The quaternion `x̄ i x` of a vector `x` of four-space. -/
def hopfQuat (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ] :=
  star (Quaternion.linearIsometryEquivTuple.symm x : ℍ[ℝ]) * imagQuat *
    Quaternion.linearIsometryEquivTuple.symm x

/-- It is imaginary. -/
theorem re_hopfQuat (x : EuclideanSpace ℝ (Fin 4)) : (hopfQuat x).re = 0 := by
  simp only [hopfQuat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  simp only [imagQuat]
  ring

/-- It depends continuously on the vector. -/
theorem continuous_hopfQuat : Continuous hopfQuat := by
  have hq : Continuous (Quaternion.linearIsometryEquivTuple.symm :
    EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]) := LinearIsometryEquiv.continuous _
  exact ((continuous_star.comp hq).mul continuous_const).mul hq

/-- On the sphere it is not zero. -/
theorem hopfQuat_ne_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : hopfQuat x ≠ 0 := by
  have hn : (Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4)) : ℍ[ℝ]) ≠ 0 :=
    fun h => ne_of_mem_sphere x.2 one_ne_zero ((LinearIsometryEquiv.map_eq_zero_iff _).1 h)
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.2 hn) fun h =>
    one_ne_zero (α := ℝ) (congrArg (fun w : ℍ[ℝ] => w.imI) h)) hn

/-- The field `x ↦ i x`, with the coefficients `x̄ i x` in the quaternion frame. -/
def hopfField (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : TangentSpace (𝓡 3) x :=
  Manifold.quatFrame x !₂[(hopfQuat x).imI, (hopfQuat x).imJ, (hopfQuat x).imK]

/-- It is continuous and has no zeros. -/
theorem isRelativeVectorField_hopfField : IsRelativeVectorField (𝓡 3) hopfField := by
  have hq : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => hopfQuat x :=
    continuous_hopfQuat.comp continuous_subtype_val
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_id.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))), fun x h => ?_, fun x hx => ?_⟩
  · fin_cases i
    · exact Quaternion.continuous_imI.comp hq
    · exact Quaternion.continuous_imJ.comp hq
    · exact Quaternion.continuous_imK.comp hq
  · have h0 := (Manifold.quatFrame x).map_eq_zero_iff.1 h
    exact hopfQuat_ne_zero x (Quaternion.ext _ _ (re_hopfQuat x)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

/-- The coefficients of a field without zeros, as a map to the non-zero vectors. -/
def coeffMap (u : {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x //
    IsRelativeVectorField (𝓡 3) u}) :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, {v : ℝ × ℂ // v ≠ 0}) where
  toFun x := ⟨Manifold3.ChargeDetermined.fieldCoord x (u.1 x), fun h =>
    u.2.2.1 x (Manifold3.ChargeDetermined.fieldCoord_eq_zero_iff.1 h)⟩
  continuous_toFun := (continuousOn_univ.1 (Manifold3.ChargeDetermined.continuousOn_fieldCoord_comp
    (F := fun _ => u.1) continuousOn_id u.2.1.continuousOn)).subtype_mk _

/-- Fields that are homotopic on the whole sphere have homotopic coefficients. -/
theorem homotopic_coeffMap
    {u v : {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x //
      IsRelativeVectorField (𝓡 3) u}}
    {F : ℝ → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (hF : ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (Icc 0 1 ×ˢ univ))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x ≠ 0) (h0 : ∀ x, F 0 x = u.1 x)
    (h1 : ∀ x, F 1 x = v.1 x) : (coeffMap u).Homotopic (coeffMap v) := by
  have hcont : ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold3.ChargeDetermined.fieldCoord p.2 (F p.1 p.2)) (Icc 0 1 ×ˢ univ) :=
    Manifold3.ChargeDetermined.continuousOn_fieldCoord_comp
      (F := fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F p.1) (γ := Prod.snd)
      continuous_snd.continuousOn hF
  have hk : Continuous fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      Manifold3.ChargeDetermined.fieldCoord p.2 (F p.1 p.2) :=
    hcont.comp_continuous (f := fun p : I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((p.1 : ℝ), p.2)) (by fun_prop) fun p => ⟨p.1.2, trivial⟩
  exact ⟨{
    toFun := fun p => ⟨Manifold3.ChargeDetermined.fieldCoord p.2 (F p.1 p.2), fun h =>
      hF0 _ p.1.2 p.2 (Manifold3.ChargeDetermined.fieldCoord_eq_zero_iff.1 h)⟩
    continuous_toFun := hk.subtype_mk _
    map_zero_left := fun x => Subtype.ext
      (congrArg (Manifold3.ChargeDetermined.fieldCoord x) (h0 x))
    map_one_left := fun x => Subtype.ext
      (congrArg (Manifold3.ChargeDetermined.fieldCoord x) (h1 x)) }⟩

/-- The imaginary quaternion of a vector. -/
def quatOf (v : ℝ × ℂ) : ℍ[ℝ] :=
  Quaternion.linearIsometryEquivTuple.symm !₂[0, v.1, v.2.re, v.2.im]

/-- The coefficients of a field given in the quaternion frame. -/
theorem quatOf_fieldCoord (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    quatOf (Manifold3.ChargeDetermined.fieldCoord x (Manifold.quatFrame x a)) =
      ⟨0, a 0, a 1, a 2⟩ := by
  simp [quatOf, Manifold3.ChargeDetermined.fieldCoord, Manifold3.ChargeDetermined.pairOf]
  rfl

/-- The coefficients of the field `x ↦ i x` are not homotopic to those of the field `x ↦ x i`. -/
theorem not_homotopic_coeffMap_hopfField :
    ¬ (coeffMap ⟨_, Manifold3.isRelativeVectorField_quatFrame_single⟩).Homotopic
      (coeffMap ⟨hopfField, isRelativeVectorField_hopfField⟩) := by
  rintro ⟨H⟩
  have hpt : ∀ q : sphere (0 : ℍ[ℝ]) 1, Quaternion.linearIsometryEquivTuple (q : ℍ[ℝ]) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => by
    simpa only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map] using q.2
  let pt : C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun q => ⟨Quaternion.linearIsometryEquivTuple (q : ℍ[ℝ]), hpt q⟩,
      ((LinearIsometryEquiv.continuous _).comp continuous_subtype_val).subtype_mk hpt⟩
  have hc : Continuous quatOf := by
    refine (LinearIsometryEquiv.continuous _).comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i <;> simp <;> fun_prop
  refine Brouwer.not_homotopic_hopf_const (fun z => quatOf (H (z.1, pt z.2)).1) ?_ (fun z => ?_)
    (fun z h => ?_) (fun q => ?_) fun q => ?_
  · exact hc.comp (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (pt.continuous.comp continuous_snd))))
  · simp [quatOf]
  · have h0 := (LinearIsometryEquiv.map_eq_zero_iff _).1 h
    exact (H (z.1, pt z.2)).2 (Prod.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h0)
      (Complex.ext (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h0)
        (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h0)))
  · show quatOf (H (0, pt q)).1 = _
    rw [H.apply_zero]
    exact (quatOf_fieldCoord _ _).trans (by simp; rfl)
  · show quatOf (H (1, pt q)).1 = _
    rw [H.apply_one]
    refine (quatOf_fieldCoord _ _).trans ?_
    have e : hopfQuat (pt q) = star (q : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * q := by
      show star (Quaternion.linearIsometryEquivTuple.symm (Quaternion.linearIsometryEquivTuple
        (q : ℍ[ℝ]))) * imagQuat * Quaternion.linearIsometryEquivTuple.symm
          (Quaternion.linearIsometryEquivTuple (q : ℍ[ℝ])) = _
      rw [LinearIsometryEquiv.symm_apply_apply]
      rfl
    rw [← e]
    exact Quaternion.ext _ _ (re_hopfQuat _).symm rfl rfl rfl

/-- **Homotopy on the whole sphere has more than one class.**  A relation which holds only between
fields without zeros that are homotopic on the whole 3-sphere through such fields does not
generate the relation that joins all of them. -/
theorem exists_quot_mk_ne_sphereThree
    {r : {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x //
        IsRelativeVectorField (𝓡 3) u} →
      {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x //
        IsRelativeVectorField (𝓡 3) u} → Prop}
    (hr : ∀ u v, r u v →
      ∃ F : ℝ → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x,
        ContinuousOn (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (⟨p.2, F p.1 p.2⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) (Icc 0 1 ×ˢ univ) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t x ≠ 0) ∧ ∀ x, F 0 x = u.1 x ∧ F 1 x = v.1 x) :
    ∃ u v, Quot.mk r u ≠ Quot.mk r v := by
  refine ⟨⟨_, Manifold3.isRelativeVectorField_quatFrame_single⟩,
    ⟨hopfField, isRelativeVectorField_hopfField⟩, fun h => not_homotopic_coeffMap_hopfField ?_⟩
  have hh : ∀ u v, r u v → (coeffMap u).Homotopic (coeffMap v) := fun u v huv => by
    obtain ⟨F, hF, hF0, h01⟩ := hr u v huv
    exact homotopic_coeffMap hF hF0 (fun x => (h01 x).1) fun x => (h01 x).2
  have key := congrArg (Quot.lift (fun u => (coeffMap ⟨_,
    Manifold3.isRelativeVectorField_quatFrame_single⟩).Homotopic (coeffMap u))
    fun u v huv => propext ⟨fun h => h.trans (hh u v huv), fun h => h.trans (hh u v huv).symm⟩) h
  exact key.mp (ContinuousMap.Homotopic.refl _)

end SmoothEulerStructure
