/-
The equivariant cohomology of the punctured plane.
-/
import Canon.Lemmas.BorelConstruction.FreeContractible
import Canon.Lemmas.BorelConstruction.ShortGysin
import Canon.Lemmas.BorelConstruction.UnitaryFrame
import Canon.Lemmas.Khovanov.Equivariant.Bundles
import Canon.Lemmas.SingularCohomology.GysinPolynomial
import Canon.Lemmas.SingularCohomology.Zero

/-!
# The equivariant cohomology of the punctured plane

A vector `v ≠ 0` of the plane and a vector `z ≠ 0` of the determinant line have exactly one frame
in `U(2)`, so the part off the zero section of the determinant line over the punctured plane is
free and its Borel construction is contractible.  The Gysin sequence of that line then makes
`H^*_{U(2)}(ℂ² ∖ 0)` the polynomial ring on the Euler class of the determinant.

## Main results

* `KhovanovB.contractibleSpace_borel_detNonzero`: the contractibility.
* `KhovanovB.bijective_aeval_detEuler`: the polynomial ring.
-/

open AlgebraicTopology MulAction Topology Bundle BorelChart Set

namespace OpenCochains

/-- On a path connected space the unit class spans the classes of degree zero freely. -/
theorem bijective_smul_one {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]
    [PathConnectedSpace Y] :
    Function.Bijective fun r : R =>
      r • (GradedMonoid.GOne.one : singularCohomologyB R Y R 0) := by
  have h : (singularCohomologyZeroEquivOfPathConnected R Y R) ∘
      (fun r : R => r • (GradedMonoid.GOne.one : singularCohomologyB R Y R 0)) = id := by
    funext r
    rw [Function.comp_apply, map_smul]
    refine (congrArg (r • ·) (singularCohomologyZeroEquivOfPathConnected_mk (R := R) (A := R)
      (constantCocycle R Y (1 : R)) (Classical.arbitrary Y))).trans ?_
    exact mul_one r
  refine ⟨Function.Injective.of_comp (h.symm ▸ Function.injective_id), fun y => ?_⟩
  exact ⟨singularCohomologyZeroEquivOfPathConnected R Y R y,
    (singularCohomologyZeroEquivOfPathConnected R Y R).injective (congrFun h _)⟩

end OpenCochains

namespace KhovanovB

/-- The vectors of the determinant line over the punctured plane that are not zero. -/
def detNonzero : SubMulAction (Matrix.unitaryGroup (Fin 2) ℂ)
    (TotalSpace ℂ (detBundle puncturedPlane).Fiber) where
  carrier := {z | z.snd ≠ 0}
  smul_mem' g z hz := (LineCover.smul_mem_iff g z).2 hz

/-- The action on the vectors that are not zero is continuous. -/
instance continuousSMul_detNonzero :
    ContinuousSMul (Matrix.unitaryGroup (Fin 2) ℂ) detNonzero :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The base vector and the coordinate of a point are continuous. -/
theorem continuous_detCoord :
    Continuous fun z : TotalSpace ℂ (detBundle puncturedPlane).Fiber =>
      ((z.proj : puncturedPlane), (z.snd : Fin 1 → ℂ)) :=
  continuous_induced_dom

/-- The vectors that are not zero form an open set. -/
theorem isOpen_detNonzero :
    IsOpen {z : TotalSpace ℂ (detBundle puncturedPlane).Fiber | z.snd ≠ 0} :=
  isOpen_ne.preimage ((continuous_snd (X := puncturedPlane) (Y := Fin 1 → ℂ)).comp
    continuous_detCoord)

/-- The vector and the number of a point off the zero section. -/
noncomputable def detPair :
    C(detNonzero, {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :=
  ⟨fun d => (⟨d.1.proj.1, d.1.proj.2⟩, ⟨d.1.snd 0, fun h => d.2 (funext fun k => by
      rw [Subsingleton.elim k 0]; exact h)⟩), by
    have hc := continuous_detCoord.comp (continuous_subtype_val (p := fun z => z ∈ detNonzero))
    exact ((continuous_subtype_val.comp (continuous_fst.comp hc)).subtype_mk _).prodMk
      (((continuous_apply 0).comp (continuous_snd.comp hc)).subtype_mk _)⟩

/-- The action on the pairs: the matrix on the vector, the determinant on the number. -/
theorem detPair_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (d : detNonzero) :
    (detPair (g • d)).1.1 = g.1.mulVec (detPair d).1.1 ∧
      (detPair (g • d)).2.1 = g.1.det * (detPair d).2.1 :=
  ⟨rfl, rfl⟩

/-- The point of a pair. -/
noncomputable def detPoint :
    C({v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}, detNonzero) :=
  ⟨fun p => ⟨⟨⟨p.1.1, p.1.2⟩, fun _ => p.2.1⟩, fun h => p.2.2 (congrFun h 0)⟩, by
    refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
      (continuous_pi fun _ => continuous_subtype_val.comp continuous_snd)⟩

/-- A point is determined by its pair. -/
theorem detPair_injective : Function.Injective detPair := by
  rintro ⟨⟨v, c⟩, hc⟩ ⟨⟨v', c'⟩, hc'⟩ h
  obtain rfl : v = v' := Subtype.ext (congrArg (fun p => p.1.1) h)
  obtain rfl : c = c' := funext fun k => by
    rw [Subsingleton.elim k 0]
    exact congrArg (fun p => p.2.1) h
  rfl

/-- The pair of the point of a pair. -/
theorem detPair_detPoint (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :
    detPair (detPoint p) = p := rfl

/-- The scalar that carries a positive length to the segment from it to `1`. -/
noncomputable def scaleFactor (t : unitInterval) (l : ℝ) : ℂ :=
  (((1 - (t : ℝ)) / l + t : ℝ) : ℂ)

/-- The scalar is not zero. -/
theorem scaleFactor_ne_zero (t : unitInterval) {l : ℝ} (hl : 0 < l) : scaleFactor t l ≠ 0 := by
  refine Complex.ofReal_ne_zero.2 (ne_of_gt ?_)
  rcases eq_or_lt_of_le t.2.1 with h | h
  · rw [← h, sub_zero, add_zero]; positivity
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 t.2.2) hl.le) h

/-- The straight deformation of the pairs onto those of unit length. -/
noncomputable def normalisation :
    C(unitInterval × ({v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}),
      {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :=
  ⟨fun p => (⟨scaleFactor p.1 (UnitaryFrame.length p.2.1.1) • p.2.1.1,
      smul_ne_zero (scaleFactor_ne_zero _ (UnitaryFrame.length_pos p.2.1.2)) p.2.1.2⟩,
    ⟨scaleFactor p.1 ‖p.2.2.1‖ * p.2.2.1,
      mul_ne_zero (scaleFactor_ne_zero _ (norm_pos_iff.2 p.2.2.2)) p.2.2.2⟩), by
    have ht : Continuous fun p : unitInterval × ({v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) =>
        (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hv : Continuous fun p : unitInterval × ({v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) =>
        p.2.1.1 := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have hz : Continuous fun p : unitInterval × ({v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) =>
        p.2.2.1 := continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    refine (Continuous.subtype_mk ?_ _).prodMk (Continuous.subtype_mk ?_ _)
    · exact (Complex.continuous_ofReal.comp (((continuous_const.sub ht).div₀
        (UnitaryFrame.continuous_length.comp hv)
        fun p => (UnitaryFrame.length_pos p.2.1.2).ne').add ht)).smul hv
    · exact (Complex.continuous_ofReal.comp (((continuous_const.sub ht).div₀
        (continuous_norm.comp hz) fun p => norm_ne_zero_iff.2 p.2.2.2).add ht)).mul hz⟩

/-- The frame of a point off the zero section. -/
noncomputable def detFrame : C(detNonzero, Matrix.unitaryGroup (Fin 2) ℂ) :=
  ⟨fun d => UnitaryFrame.frame (detPair d), UnitaryFrame.continuous_frame.comp detPair.continuous⟩

/-- The frame is equivariant. -/
theorem detFrame_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (d : detNonzero) :
    detFrame (g • d) = g * detFrame d :=
  UnitaryFrame.frame_mulVec g _ _ (detPair_smul g d).1 (detPair_smul g d).2

/-- The normalisation commutes with an action that keeps lengths. -/
theorem normalisation_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (t : unitInterval)
    (p q : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) (hv : q.1.1 = g.1.mulVec p.1.1)
    (hz : q.2.1 = g.1.det * p.2.1) :
    (normalisation (t, q)).1.1 = g.1.mulVec (normalisation (t, p)).1.1 ∧
      (normalisation (t, q)).2.1 = g.1.det * (normalisation (t, p)).2.1 := by
  constructor
  · change scaleFactor t (UnitaryFrame.length q.1.1) • q.1.1 =
      g.1.mulVec (scaleFactor t (UnitaryFrame.length p.1.1) • p.1.1)
    rw [hv, UnitaryFrame.length_mulVec, Matrix.mulVec_smul]
  · change scaleFactor t ‖q.2.1‖ * q.2.1 = g.1.det * (scaleFactor t ‖p.2.1‖ * p.2.1)
    rw [hz, norm_mul, UnitaryFrame.norm_det, one_mul, mul_left_comm]

/-- The start of the normalisation is the frame applied to the standard pair. -/
theorem normalisation_zero (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :
    (normalisation (0, p)).1.1 = (UnitaryFrame.frame p).1.mulVec ![1, 0] ∧
      (normalisation (0, p)).2.1 = (UnitaryFrame.frame p).1.det * 1 := by
  constructor
  · funext i
    fin_cases i <;>
      simp [normalisation, scaleFactor, UnitaryFrame.frame, UnitaryFrame.frameMatrix,
        Matrix.mulVec, dotProduct, div_eq_inv_mul]
  · rw [UnitaryFrame.det_frame, mul_one]
    simp [normalisation, scaleFactor, div_eq_inv_mul]

/-- The end of the normalisation is the identity. -/
theorem normalisation_one (p : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}) :
    normalisation (1, p) = p := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> simp [normalisation, scaleFactor]

/-- Pairs are equal when their vectors and numbers are. -/
theorem pair_ext {p q : {v : Fin 2 → ℂ // v ≠ 0} × {z : ℂ // z ≠ 0}} (h₁ : p.1.1 = q.1.1)
    (h₂ : p.2.1 = q.2.1) : p = q :=
  Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

/-- The deformation of the points off the zero section. -/
noncomputable def detDeformation : C(unitInterval × detNonzero, detNonzero) :=
  detPoint.comp (normalisation.comp ((ContinuousMap.id unitInterval).prodMap detPair))

/-- The pair of a deformed point. -/
theorem detPair_detDeformation (t : unitInterval) (d : detNonzero) :
    detPair (detDeformation (t, d)) = normalisation (t, detPair d) :=
  detPair_detPoint _

/-- The deformation is equivariant. -/
theorem detDeformation_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (t : unitInterval)
    (d : detNonzero) : detDeformation (t, g • d) = g • detDeformation (t, d) := by
  obtain ⟨h₁, h₂⟩ := detPair_smul g d
  obtain ⟨k₁, k₂⟩ := normalisation_smul g t _ _ h₁ h₂
  obtain ⟨l₁, l₂⟩ := detPair_smul g (detDeformation (t, d))
  have e₁ := detPair_detDeformation t (g • d)
  have e₂ := detPair_detDeformation t d
  exact detPair_injective (pair_ext
    ((congrArg (fun p => p.1.1) e₁).trans (k₁.trans
      ((congrArg (fun p => g.1.mulVec p.1.1) e₂.symm).trans l₁.symm)))
    ((congrArg (fun p => p.2.1) e₁).trans (k₂.trans
      ((congrArg (fun p => g.1.det * p.2.1) e₂.symm).trans l₂.symm))))

/-- The standard point off the zero section. -/
noncomputable def detBasePoint : detNonzero :=
  detPoint (⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩, ⟨1, one_ne_zero⟩)

/-- The deformation starts at the orbit of the standard point. -/
theorem detDeformation_zero (d : detNonzero) :
    detDeformation (0, d) = detFrame d • detBasePoint := by
  obtain ⟨h₁, h₂⟩ := normalisation_zero (detPair d)
  obtain ⟨l₁, l₂⟩ := detPair_smul (detFrame d) detBasePoint
  exact detPair_injective (pair_ext
    ((congrArg (fun p => p.1.1) (detPair_detDeformation 0 d)).trans (h₁.trans l₁.symm))
    ((congrArg (fun p => p.2.1) (detPair_detDeformation 0 d)).trans (h₂.trans l₂.symm)))

/-- The deformation ends at the identity. -/
theorem detDeformation_one (d : detNonzero) : detDeformation (1, d) = d :=
  detPair_injective ((detPair_detDeformation 1 d).trans (normalisation_one _))

/-- **The Borel construction of the determinant line off zero over the punctured plane is
contractible.** -/
theorem contractibleSpace_borel_detNonzero :
    ContractibleSpace (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) detNonzero) :=
  contractibleSpace_of_equivariant detFrame detFrame_smul detBasePoint UnitaryFrame.frame_basis
    detDeformation detDeformation_smul detDeformation_zero detDeformation_one

/-- The inclusion of the points off the zero section. -/
noncomputable def detInclusion :
    C(detNonzero, TotalSpace ℂ (detBundle puncturedPlane).Fiber) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion is equivariant. -/
theorem detInclusion_smul (g : Matrix.unitaryGroup (Fin 2) ℂ) (d : detNonzero) :
    detInclusion (g • d) = g • detInclusion d :=
  SubMulAction.val_smul g d

/-- The inclusion is an open embedding. -/
theorem isOpenEmbedding_detInclusion : IsOpenEmbedding detInclusion :=
  isOpen_detNonzero.isOpenEmbedding_subtypeVal

/-- **The cohomology of the punctured plane.**  `H^*_{U(2)}(ℂ² ∖ 0; ℤ)` is the polynomial ring on
the Euler class of the determinant. -/
theorem bijective_aeval_detEuler :
    Function.Bijective (Polynomial.aeval (R := ℤ)
      (DirectSum.of (fun n => singularCohomologyB ℤ
        (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) puncturedPlane) ℤ n) 2
          (detEuler puncturedPlane))) := by
  have := contractibleSpace_borel_detNonzero
  let φ := imageHomeomorph isOpenEmbedding_detInclusion detInclusion_smul
    (D := {z | z.snd ≠ 0}) Subtype.range_val
  let A := (detCover puncturedPlane).borelAtlas
  obtain ⟨η, hη, he⟩ := A.exists_gysinData ℤ
  have h := (OpenCochains.hasThomIso_of_thomHom hη).isShortGysin A.comp_zeroSection
    A.zeroSection_comp_homotopic φ
    (f := (mapSpace (detBundle puncturedPlane).projMap (detBundle puncturedPlane).projMap_smul).comp
      (mapSpace detInclusion detInclusion_smul))
    (fun _ => rfl) (OpenCochains.surjective_map_of_contractible _) he
  exact bijective_aeval_of_acyclic ℤ even_two two_pos h.low h.ker h.inj
    OpenCochains.bijective_smul_one fun n hn =>
      subsingleton_singularCohomology_of_contractibleSpace ℤ _ ℤ hn.ne'

end KhovanovB
