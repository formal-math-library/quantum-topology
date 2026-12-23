import Canon.Lemmas.FloerAnalysis.SpinClass.HomotopyOffFinite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.TubeReading

/-!
# The class of a pair on a framed end

Along a piece `j : Y → X` of the boundary with a positive frame of `Y`, completed to one of `X`,
every pair has the field `endField`: that of the vectors `upright M` of its reading `M`.  The
positive normals of a pair are the fields with a positive upright part, a convex condition, so
they all have the class of that field; an isotopy of pairs off a one-manifold moves it off
finitely many points only.  So a structure restricts to exactly one class.

## Main definitions

* `FloerAnalysis.IsEndFrame oX oY j e A`: the frames.
* `FloerAnalysis.endField j e A J`: the field of a structure.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.IsEndFrame.restrictsTo_iff`: the restriction of a
  structure. -/

open Set Function Module

open scoped Manifold ContDiff

open FloerAnalysis.LoopSurgery FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {Y : Type} [TopologicalSpace Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y]

/-- The frame `e` of `Y` is positive and continuous and is the slice `t = 0` of the frame `A` of
`X` along `j`. -/
structure IsEndFrame (oX : Manifold.Orientation (𝓡∂ 4) X) (oY : Manifold.Orientation (𝓡 3) Y)
    (j : Y → X) (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y)
    (A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)) : Prop where
  reading : IsTubeReading oX j A
  continuous : Continuous fun p : Y × E3 => (⟨p.1, e p.1 p.2⟩ : TangentBundle (𝓡 3) Y)
  bijective : ∀ y, Bijective (e y)
  positive : ∀ y (B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)),
    (∀ i, B i = e y (EuclideanSpace.basisFun (Fin 3) ℝ i)) →
      (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y
  tangent : ∀ y x, A y (x, 0) = mfderiv (𝓡 3) (𝓡∂ 4) j y (e y x)

/-- The field of a structure on a framed piece of the boundary. -/
def endField (j : Y → X) (e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y)
    (A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y))
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y) :
    TangentSpace (𝓡 3) y :=
  e y (upright (tubeRead (A y) (J (j y))))

/-- The upright part of the image of a vector of a piece of the boundary. -/
def normalHeight (j : Y → X) (A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y))
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y) :
    TangentSpace (𝓡 3) y →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ E3 ℝ).comp
    ((A y).inverse.comp ((J (j y)).comp (mfderiv (𝓡 3) (𝓡∂ 4) j y))).toLinearMap

variable {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
  {e : ∀ y : Y, E3 →L[ℝ] TangentSpace (𝓡 3) y}
  {A : ∀ y : Y, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡 3) ∞ Y] in
/-- The set of a one-manifold meets a piece of the boundary in finitely many points. -/
theorem finite_preimage_oneManifold (hj : IsBoundaryPiece j) {C : Set X}
    (hC : IsEmbeddedOneManifold C) : (j ⁻¹' C).Finite := by
  obtain ⟨m, n, a, c, -, -, hai, hci, -, rfl⟩ := hC
  have hfin : (range fun p : Fin m × Bool => a p.1 (if p.2 then 1 else 0)).Finite :=
    finite_range _
  refine (hfin.preimage hj.2.1.injective.injOn).subset fun y hy => ?_
  have hb : ¬(𝓡∂ 4).IsInteriorPoint (j y) := fun hi =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi (hj.2.2.2 y)
  obtain ⟨⟨i, s, hs⟩ | ⟨i, z⟩, he⟩ := hy
  · simp only [Sum.elim_inl] at he
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · exact ⟨(i, false), by simpa [h0] using he⟩
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · exact ⟨(i, true), by simpa [← h1] using he⟩
    exact absurd (he ▸ hai i s ⟨h0, h1⟩) hb
  · exact absurd (he ▸ hci i z) hb

namespace IsEndFrame

variable (h : IsEndFrame oX oY j e A)

include h

/-- The upright part in coordinates of the frame. -/
theorem normalHeight_apply
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y) (x : E3) :
    normalHeight j A J y (e y x) = (tubeRead (A y) (J (j y)) (x, 0)).2 := by
  show ((A y).inverse (J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y x)))).2 = _
  rw [← h.tangent]
  rfl

/-- A vector of the frame in the slice. -/
theorem apply_tubeRead_slice
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y) (q p : E3) :
    tubeRead (A y) (J (j y)) (q, 0) = (p, 0) ↔
      J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y q)) = mfderiv (𝓡 3) (𝓡∂ 4) j y (e y p) := by
  rw [← h.tangent, ← h.tangent, ← h.reading.apply_tubeRead]
  exact (h.reading.bijective y).1.eq_iff.symm

/-- A basis of `Y` read in the frame. -/
theorem orientation_eq_iff (y : Y) (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y)) (x : Fin 3 → E3)
    (hx : ∀ i, b i = e y (x i)) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det x := by
  let E := LinearEquiv.ofBijective (e y).toLinearMap (h.bijective y)
  let B : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map E
  rw [← h.positive y B (fun i => rfl), eq_comm, Basis.orientation_eq_iff_det_pos,
    Basis.det_reindex]
  refine iff_of_eq (congrArg (0 < ·) ?_)
  rw [Basis.det_map]
  congr 1
  funext i
  simp only [comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply, hx]
  exact E.symm_apply_apply (x i)

/-- **The positive normals are the fields of positive height.** -/
theorem isPositiveNormal_iff
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hsq : ∀ y v, J (j y) (J (j y) v) = -v)
    (hor : ∀ y, InducesOrientationAt oX (j y) (J (j y)))
    (v : ∀ y : Y, TangentSpace (𝓡 3) y) :
    IsPositiveNormal oY j J v ↔ ∀ y, 0 < normalHeight j A J y (v y) := by
  have hM : ∀ y v, tubeRead (A y) (J (j y)) (tubeRead (A y) (J (j y)) v) = -v := fun y =>
    h.reading.tubeRead_sq y (hsq y)
  have hMpos : ∀ y, IsPositiveTubeMap (tubeRead (A y) (J (j y))) := fun y =>
    (h.reading.isPositiveTubeMap_iff y (hsq y)).2 (hor y)
  -- the sign of a quadruple of the slice
  have key : ∀ y x q p, tubeRead (A y) (J (j y)) (q, 0) = (p, 0) →
      0 ≤ (tubeRead (A y) (J (j y)) (x, 0)).2 *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![x, q, p] := fun y x q p hqp => by
    rw [← tubeBasis_det_slice x q p (tubeRead (A y) (J (j y)) (x, 0)).1, ← hqp]
    exact hMpos y (x, 0) (q, 0)
  refine ⟨fun hv y => ?_, fun hv y => ⟨fun w hw => ?_, fun b hb0 hb => ?_⟩⟩
  · obtain ⟨hne, hb⟩ := hv y
    obtain ⟨x, hx⟩ := (h.bijective y).2 (v y)
    rw [← hx, h.normalHeight_apply]
    have hx0 : (tubeRead (A y) (J (j y)) (x, 0)).2 ≠ 0 := fun h0 => by
      refine hne (e y (tubeRead (A y) (J (j y)) (x, 0)).1) ?_
      rw [← hx]
      exact (h.apply_tubeRead_slice J y x _).1 (Prod.ext rfl h0)
    obtain ⟨q, hq, hq2⟩ := exists_slice_complexLine (tubeRead (A y) (J (j y)))
    have hli := linearIndependent_slice (hM y) hx0 hq hq2
    let c : Basis (Fin 3) ℝ E3 :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    let b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y) :=
      c.map (LinearEquiv.ofBijective (e y).toLinearMap (h.bijective y))
    have hbi : ∀ i, b i = e y (![x, q, (tubeRead (A y) (J (j y)) (q, 0)).1] i) := fun i => by
      simp [b, c]
    have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        ![x, q, (tubeRead (A y) (J (j y)) (q, 0)).1] :=
      (h.orientation_eq_iff y b _ hbi).1 (hb b ((hbi 0).trans hx) (by
        rw [hbi 1, hbi 2]
        exact (h.apply_tubeRead_slice J y q _).1 (Prod.ext rfl hq2)))
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (key y x q _ (Prod.ext rfl hq2)) hdet)
      (Ne.symm hx0)
  · obtain ⟨x, hx⟩ := (h.bijective y).2 (v y)
    obtain ⟨p, rfl⟩ := (h.bijective y).2 w
    rw [← hx] at hw
    have h0 := hv y
    rw [← hx, h.normalHeight_apply, (h.apply_tubeRead_slice J y x p).2 hw] at h0
    exact lt_irrefl _ h0
  · obtain ⟨x, hx⟩ := (h.bijective y).2 (b 0)
    obtain ⟨q, hq⟩ := (h.bijective y).2 (b 1)
    obtain ⟨p, hp⟩ := (h.bijective y).2 (b 2)
    have hbi : ∀ i, b i = e y (![x, q, p] i) := fun i => by fin_cases i <;> simp [hx, hq, hp]
    refine (h.orientation_eq_iff y b _ hbi).2 ?_
    rw [← hq, ← hp] at hb
    have hpos := hv y
    rw [← hb0, ← hx, h.normalHeight_apply] at hpos
    refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right
      (key y x q p ((h.apply_tubeRead_slice J y q p).2 hb)) hpos) (Ne.symm fun h0 => ?_)
    let E := LinearEquiv.ofBijective (e y).toLinearMap (h.bijective y)
    have h1 : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (b.map E.symm) = 0 := by
      rw [← h0]
      congr 1
      funext i
      rw [Basis.map_apply, hbi]
      exact E.symm_apply_apply _
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det (b.map E.symm)).ne_zero h1

/-- The height of the field of a structure. -/
theorem normalHeight_endField_pos
    {J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x} {y : Y}
    (hsq : ∀ v, J (j y) (J (j y) v) = -v) : 0 < normalHeight j A J y (endField j e A J y) := by
  rw [endField, h.normalHeight_apply]
  exact snd_apply_upright_pos (h.reading.tubeRead_sq y hsq)

/-- The fields of a continuous family of structures depend continuously on the parameters. -/
theorem continuousOn_endField {U : Set X}
    {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn oX U H) :
    ContinuousOn (fun p : ℝ × Y => (⟨p.2, endField j e A (H p.1) p.2⟩ : TangentBundle (𝓡 3) Y))
      (Icc 0 1 ×ˢ (j ⁻¹' U)) := by
  have hR := h.reading.comp (continuous_snd : Continuous (Prod.snd : ℝ × Y → Y))
  have hM : ContinuousOn (fun p : ℝ × Y => tubeRead (A p.2) (H p.1 (j p.2)))
      (Icc 0 1 ×ˢ (j ⁻¹' U)) :=
    hR.continuousOn_tubeRead fun v => hH.1.comp
      (f := fun p : ℝ × Y => (p.1, (⟨j p.2, A p.2 v⟩ : TangentBundle (𝓡∂ 4) X)))
      (continuous_fst.prodMk (h.reading.continuous.comp
        (continuous_snd.prodMk continuous_const))).continuousOn
      fun p hp => ⟨hp.1, hp.2⟩
  exact h.continuous.comp_continuousOn (f := fun p : ℝ × Y =>
      (p.2, upright (tubeRead (A p.2) (H p.1 (j p.2)))))
    (continuous_snd.continuousOn.prodMk (hM.clm_apply continuousOn_const).fst.neg)

variable (hj : IsBoundaryPiece j)

include hj

omit h in
omit [IsManifold (𝓡 3) ∞ Y] in
/-- The punctures of a pair are off the boundary. -/
theorem notMem_punctures (S : AlmostComplexPair oX) (y : Y) : j y ∉ S.punctures := fun hy =>
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hy) (hj.2.2.2 y)

omit h in
omit [IsManifold (𝓡 3) ∞ Y] in
/-- A pair is a complex structure along the boundary. -/
theorem J_sq (S : AlmostComplexPair oX) (y : Y) (v : TangentSpace (𝓡∂ 4) (j y)) :
    S.J (j y) (S.J (j y) v) = -v :=
  (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) (j y) (notMem_punctures hj S y)).1 v

/-- The field of a pair is a field without zeros. -/
theorem isRelativeVectorField_endField (S : AlmostComplexPair oX) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) (endField j e A S.J) := by
  refine ⟨?_, fun y h0 => ?_, fun y hy => ?_⟩
  · exact (h.continuousOn_endField S.isAlmostComplex).comp_continuous
      (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)
      fun y => ⟨left_mem_Icc.2 zero_le_one, notMem_punctures hj S y⟩
  · have hp := h.normalHeight_endField_pos (fun v => J_sq hj S y v)
    rw [h0, map_zero] at hp
    exact lt_irrefl _ hp
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact hy.elim

/-- The field of a pair is a positive normal. -/
theorem isPositiveNormal_endField (S : AlmostComplexPair oX) :
    IsPositiveNormal oY j S.J (endField j e A S.J) :=
  (h.isPositiveNormal_iff (J_sq hj S)
    (fun y => (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ (notMem_punctures hj S y)).2)
    _).2 fun y => h.normalHeight_endField_pos (fun v => J_sq hj S y v)

variable [T2Space Y] [CompactSpace Y]

/-- Every positive normal of a pair has the class of its field. -/
theorem mk_eq_mk_endField {S : AlmostComplexPair oX} {v : ∀ y : Y, TangentSpace (𝓡 3) y}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v) (hn : IsPositiveNormal oY j S.J v) :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk _
      (h.isRelativeVectorField_endField hj S) := by
  have hpos := (h.isPositiveNormal_iff (J_sq hj S) (fun y =>
    (S.isAlmostComplex.2 0 (left_mem_Icc.2 zero_le_one) _ (notMem_punctures hj S y)).2) v).1 hn
  refine Quotient.sound (SpinClass.homologous_of_homotopy_off_finite hv
    (h.isRelativeVectorField_endField hj S) finite_empty
    (H := fun t y => (1 - t) • v y + t • endField j e A S.J y) ?_ (fun t ht y _ h0 => ?_)
    fun y _ => by simp)
  · exact Manifold.continuousOn_tangent_smul_add_smul
      (σ := fun p : ℝ × Y => v p.2) (τ := fun p : ℝ × Y => endField j e A S.J p.2)
      (hv.1.comp continuous_snd).continuousOn
      ((h.isRelativeVectorField_endField hj S).1.comp continuous_snd).continuousOn
      (by fun_prop) (by fun_prop)
  · have h1 := congrArg (normalHeight j A S.J y) h0
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at h1
    have h2 := h.normalHeight_endField_pos (fun v => J_sq hj S y v)
    rcases ht.1.eq_or_lt with rfl | h3
    · linarith [hpos y]
    · nlinarith [mul_pos h3 h2, mul_nonneg (sub_nonneg.2 ht.2) (hpos y).le]

/-- Homologous pairs have one class on the end. -/
theorem mk_endField_eq_of_homologous {S S' : AlmostComplexPair oX} (hSS : S.Homologous S') :
    Manifold.VectorFieldClass.mk _ (h.isRelativeVectorField_endField hj S) =
      Manifold.VectorFieldClass.mk _ (h.isRelativeVectorField_endField hj S') := by
  obtain ⟨C, H, hC, -, hH, hH01⟩ := hSS
  refine Quotient.sound (SpinClass.homologous_of_homotopy_off_finite
    (h.isRelativeVectorField_endField hj S) (h.isRelativeVectorField_endField hj S')
    (finite_preimage_oneManifold hj hC) (H := fun t y => endField j e A (H t) y)
    ((h.continuousOn_endField hH).mono fun p hp => hp) (fun t ht y hy h0 => ?_) fun y hy => ?_)
  · have hp := h.normalHeight_endField_pos (y := y) (J := H t) (hH.2 t ht (j y) hy).1
    rw [h0, map_zero] at hp
    exact lt_irrefl _ hp
  · obtain ⟨e₀, e₁⟩ := hH01 (j y) hy
    exact ⟨by simp only [endField, e₀], by simp only [endField, e₁]⟩

/-- **A structure restricts to exactly the class of the field of any of its pairs.** -/
theorem restrictsTo_iff (S : AlmostComplexPair oX) (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    RestrictsTo oY j S.spinC t ↔
      t = Manifold.VectorFieldClass.mk _ (h.isRelativeVectorField_endField hj S) := by
  refine ⟨?_, fun ht => ⟨hj, S, rfl, _, _, h.isPositiveNormal_endField hj S, ht.symm⟩⟩
  rintro ⟨-, S', hS', v, hv, hn, rfl⟩
  rw [h.mk_eq_mk_endField hj hv hn]
  exact congrArg (Quot.lift
    (fun S : AlmostComplexPair oX =>
      Manifold.VectorFieldClass.mk _ (h.isRelativeVectorField_endField hj S))
    fun _ _ hSS => h.mk_endField_eq_of_homologous hj hSS) hS'

end IsEndFrame

end FurtherProofs.DInvariant.FloerAnalysis

end
