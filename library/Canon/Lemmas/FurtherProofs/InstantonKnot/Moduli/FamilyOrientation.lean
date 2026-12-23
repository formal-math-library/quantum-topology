/-
The orientation of a family of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmoothChart

/-!
# The orientation of a family of solutions

Near a regular solution there are orthonormal bases of the tangent spaces which are continuous
there.  The sign of a solution near it is, up to a common factor, the orientation of the chosen
basis with respect to these.  So a family of solutions whose derivatives are continuous in `L²` and
invertible fits to the signs, up to a common factor.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.continuousOn_orbitDensity`: the volume.
* `FurtherProofs.InstantonKnot.Perturbation.exists_sgn_mul_abs_det_eq`: the orientation.
-/

open scoped Manifold ContDiff NNReal Topology
open Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Operators

variable {X Y V Z S : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An equation without parameters, together with the conditions `q`. -/
private def withConditions (D : X →L[ℝ] Y) (q : X →L[ℝ] V) : Unit × X →L[ℝ] Y × (Unit × V) :=
  (D ∘L .snd ℝ Unit X).prod ((0 : Unit × X →L[ℝ] Unit).prod (q ∘L .snd ℝ Unit X))

private theorem continuous_withConditions :
    Continuous fun p : (X →L[ℝ] Y) × (X →L[ℝ] V) => withConditions p.1 p.2 :=
  (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((continuous_fst.clm_comp continuous_const).prodMk
    ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (continuous_const.prodMk
      (continuous_snd.clm_comp continuous_const))))

/-- **The signs of a family of operators** which are continuous up to rotations of the last
component. -/
private theorem exists_signOf_eq [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ V]
    [TopologicalSpace Z] [TopologicalSpace S] {D : Z → X →L[ℝ] Y} (o : Orientation D) {f : S → Z}
    {z : S} (hf : ContinuousAt f z) (hD : ContinuousAt (fun y => D (f y)) z) {q : S → X →L[ℝ] V}
    (hq : ContinuousAt q z) {L : S → Unit × X →L[ℝ] Y × (Unit × V)}
    (hL : ∀ᶠ y in 𝓝 z, (L y).IsInvertible) {R : S → V ≃ₗᵢ[ℝ] V}
    (hR : ∀ᶠ y in 𝓝 z, ∀ v, L y v = (D (f y) v.2, ((), R y (q y v.2)))) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ y in 𝓝 z, o.signOf (f y) (L y) =
      SignType.sign (LinearMap.det (R y).toLinearEquiv.toLinearMap) * σ := by
  let B (y : S) := withConditions (D (f y)) (q y)
  have hB : ContinuousAt B z := continuous_withConditions.continuousAt.comp (hD.prodMk hq)
  let β (y : S) : (Unit × V) ≃L[ℝ] Unit × V :=
    (ContinuousLinearEquiv.refl ℝ Unit).prodCongr (R y).toContinuousLinearEquiv
  have hβ (y : S) : LinearMap.det (β y).toLinearMap =
      LinearMap.det (R y).toLinearEquiv.toLinearMap :=
    (LinearMap.det_prodMap LinearMap.id (R y).toLinearEquiv.toLinearMap).trans (by
      rw [LinearMap.det_id, one_mul])
  have hLB : ∀ᶠ y in 𝓝 z, L y =
      (ContinuousLinearMap.id ℝ Y).prodMap (β y : Unit × V →L[ℝ] Unit × V) ∘L B y :=
    hR.mono fun y hy => ContinuousLinearMap.ext hy
  have hBi : ∀ᶠ y in 𝓝 z, (B y).IsInvertible := by
    filter_upwards [hL, hLB] with y h1 h2
    let e := (ContinuousLinearEquiv.refl ℝ Y).prodCongr (β y)
    have h3 : B y = (e.symm : _ →L[ℝ] Y × (Unit × V)) ∘L L y := by
      rw [h2]
      exact ContinuousLinearMap.ext fun v => (e.symm_apply_apply (B y v)).symm
    rw [h3]
    exact .comp ⟨e.symm, rfl⟩ h1
  have hBD (y : S) : .fst ℝ Y (Unit × V) ∘L B y ∘L .inr ℝ Unit X = D (f y) := rfl
  refine ⟨o.signOf (f z) (B z), o.sign_eq_one_or ((corner_bordered (B z)).trans (hBD z))
    (isInvertible_bordered hBi.self_of_nhds), ?_⟩
  filter_upwards [hLB, hBi, (hf.prodMk hB).eventually
    (o.eventually_signOf_eq (hBD z) hBi.self_of_nhds)] with y h1 h2 h3
  rw [← h3 (hBD y), ← hβ, h1]
  exact o.signOf_prodMap_comp (hBD y) h2 (β y)

end Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}
  {C : ℝ≥0} {K : Set (Unit × (M → FormSpace))} {S : Set (M → FormSpace)} {k : ℕ}

/-- The linearised equation as the derivative of the equation on forms of class `L²_1`. -/
private theorem fieldOperator_eq (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (hC : F.imaginaryForms.IsEmbedded C) :
    P.problem.fieldOperator ((), A) = P.sliceDeriv hA.1 hA.2 hC 0 := by
  obtain ⟨L, hL, -⟩ := h
  rw [hL.fieldOperator_eq hA]
  exact ContinuousLinearMap.ext fun J => congrArg Prod.fst
    (Perturbation.linearization_apply hL hA.1 hA.2 hC ((), J))

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem linearization_fst (h : P.IsRegularPoint k A) (hA : F.theory.IsField A)
    (v : Unit × F.imaginaryForms.jets) :
    (P.problem.linearization ((), A) v).1 = P.problem.fieldOperator ((), A) v.2 := by
  obtain ⟨L, hL, -⟩ := h
  rw [hL.fieldOperator_eq hA, hL.linearization_eq]
  rfl

/-- Orthonormal bases of the tangent spaces which are continuous at a regular solution. -/
private theorem exists_continuousAt_frame
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
    (hC : F.imaginaryForms.IsEmbedded C) (z : P.problem.SolutionSpace K) :
    ∃ e : P.problem.SolutionSpace K → Fin k → Lp (ImaginaryForm 4) 2 T.volume, ContinuousAt e z ∧
      ∀ᶠ y in 𝓝 z, ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
        ∀ v, innerCoordinates (P.frameValue k y.field) v = R (innerCoordinates (e y) v) := by
  obtain ⟨N, hN, e, he, heN⟩ := Perturbation.exists_continuousOn_frameValue hreg hC z
  refine ⟨e, he.continuousAt hN, Filter.mem_of_superset hN fun y hy => ?_⟩
  obtain ⟨R, hR⟩ := exists_isometry_inner_eq ((hreg y).orthonormal y.isSolution.isField hC)
    (heN y hy).1 (heN y hy).2.symm
  exact ⟨R, fun v => by rw [innerCoordinates_apply, innerCoordinates_apply, hR]⟩

/-- The signs near a regular solution. -/
private theorem exists_sgn_eq
    (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
    (hC : F.imaginaryForms.IsEmbedded C) (hK : ∀ z ∈ K, z.2 ∈ S) (o : (P.family Unit).Signs S)
    (z : P.problem.SolutionSpace K) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∃ e : P.problem.SolutionSpace K → Fin k → Lp (ImaginaryForm 4) 2 T.volume, ContinuousAt e z ∧
        ∀ᶠ y in 𝓝 z, ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
          (∀ v, innerCoordinates (P.frameValue k y.field) v = R (innerCoordinates (e y) v)) ∧
            o.sgn ((), y.field) (P.problem.framedLinearization ((), y.field) k) =
              SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) * σ := by
  obtain ⟨e, he, h1⟩ := exists_continuousAt_frame hreg hC z
  obtain ⟨N, hN, h2⟩ := Filter.eventually_iff_exists_mem.1 h1
  choose! R hR using h2
  let f (y : P.problem.SolutionSpace K) : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ S} :=
    ⟨((), y.field), hK _ y.mem⟩
  have hf : Continuous f := Isometry.continuous fun y y' => rfl
  have hD (y : P.problem.SolutionSpace K) := fieldOperator_eq (hreg y) y.isSolution.isField hC
  have h3 (y) (hy : y ∈ N) (v : Unit × F.imaginaryForms.jets) :
      P.problem.framedLinearization ((), y.field) k v = (P.problem.fieldOperator ((), y.field) v.2,
        ((), R y (innerCoordinates (e y) (F.imaginaryForms.jetValue v.2)))) := by
    rw [Perturbation.framedLinearization_apply, linearization_fst (hreg y) y.isSolution.isField,
      ← innerCoordinates_apply, hR y hy]
  obtain ⟨σ, hσ, h2⟩ := exists_signOf_eq o (f := f) (z := z) hf.continuousAt
    (q := fun y => innerCoordinates (e y) ∘L F.imaginaryForms.jetValue)
    (L := fun y => P.problem.framedLinearization ((), y.field) k) (R := R)
    (by
      simp only [f, hD]
      exact (Perturbation.continuous_sliceDeriv hC).continuousAt)
    ((continuous_innerCoordinates.continuousAt.comp he).clm_comp continuousAt_const)
    (.of_forall fun y => (hreg y).isInvertible y.isSolution.isField hC)
    (Filter.mem_of_superset hN h3)
  refine ⟨σ, hσ, e, he, ?_⟩
  filter_upwards [h2, hN] with y h2 hy
  exact ⟨R y, hR y hy, (dif_pos (hK _ y.mem)).trans h2⟩

variable (hreg : ∀ z : P.problem.SolutionSpace K, P.IsRegularPoint k z.field)
  (hC : F.imaginaryForms.IsEmbedded C) {V : Set (EuclideanSpace ℝ (Fin k))}
  {γ : EuclideanSpace ℝ (Fin k) → P.problem.SolutionSpace K} (hγ : ContinuousOn γ V)
  {d : EuclideanSpace ℝ (Fin k) →
    EuclideanSpace ℝ (Fin k) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hd : ContinuousOn d V)
  (h : ∀ s ∈ V, ∀ v, Problem.transition γ s v =
    innerCoordinates (P.frameValue k (γ s).field) (d s v))

include h in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem det_transition {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    {e : Fin k → Lp (ImaginaryForm 4) 2 T.volume}
    {R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)}
    (hR : ∀ v, innerCoordinates (P.frameValue k (γ s).field) v = R (innerCoordinates e v)) :
    (Problem.transition γ s).det =
      LinearMap.det R.toLinearEquiv.toLinearMap * (innerCoordinates e ∘L d s).det := by
  have h1 : (Problem.transition γ s).toLinearMap =
      R.toLinearEquiv.toLinearMap ∘ₗ (innerCoordinates e ∘L d s).toLinearMap :=
    LinearMap.ext fun v => (h s hs v).trans (hR _)
  exact (congrArg LinearMap.det h1).trans (LinearMap.det_comp _ _)

include hγ hd in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem continuousWithinAt_det {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V)
    {e : P.problem.SolutionSpace K → Fin k → Lp (ImaginaryForm 4) 2 T.volume}
    (he : ContinuousAt e (γ s)) :
    ContinuousWithinAt (fun u => (innerCoordinates (e (γ u)) ∘L d u).det) V s :=
  ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
    ((continuous_innerCoordinates.continuousAt.comp_continuousWithinAt
      (he.comp_continuousWithinAt (hγ s hs))).clm_comp (hd s hs))

include hreg hC hγ hd h

/-- **The density of the volume** in a family of solutions is continuous. -/
theorem Perturbation.continuousOn_orbitDensity :
    ContinuousOn (orbitDensity (Problem.coordinates k) γ) V := fun s hs => by
  obtain ⟨e, he, hR⟩ := exists_continuousAt_frame hreg hC (γ s)
  have h1 {u} (hu : u ∈ V) (hR : ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ v, innerCoordinates (P.frameValue k (γ u).field) v = R (innerCoordinates (e (γ u)) v)) :
      orbitDensity (Problem.coordinates k) γ u = |(innerCoordinates (e (γ u)) ∘L d u).det| := by
    obtain ⟨R, hR⟩ := hR
    refine (congrArg abs (det_transition h hu hR)).trans ?_
    rw [abs_mul, ← LinearMap.normDet_eq_abs_det]
    exact (congrArg (· * _) R.toLinearIsometry.normDet_eq_one).trans (one_mul _)
  refine (continuousWithinAt_det hγ hd hs he).abs.congr_of_eventuallyEq ?_ (h1 hs hR.self_of_nhds)
  filter_upwards [(hγ s hs).eventually hR, self_mem_nhdsWithin] with u hu hu' using h1 hu' hu

/-- **The orientation of a family of solutions** is constant on connected sets. -/
theorem Perturbation.exists_sgn_mul_abs_det_eq (hV : IsPreconnected V)
    (h0 : ∀ s ∈ V, (Problem.transition γ s).det ≠ 0) (hK : ∀ z ∈ K, z.2 ∈ S)
    (o : (P.family Unit).Signs S) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ V, o.sgn ((), (γ s).field)
      (P.problem.framedLinearization ((), (γ s).field) k) * |(Problem.transition γ s).det| =
        ε * (Problem.transition γ s).det := by
  let f (s : EuclideanSpace ℝ (Fin k)) : ℤ := o.sgn ((), (γ s).field)
      (P.problem.framedLinearization ((), (γ s).field) k) *
        SignType.sign (Problem.transition γ s).det
  have key (s) (hs : s ∈ V) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ᶠ u in 𝓝[V] s, f u = ε := by
    obtain ⟨σ, hσ, e, he, hez⟩ := exists_sgn_eq hreg hC hK o (γ s)
    let D (u : EuclideanSpace ℝ (Fin k)) := innerCoordinates (e (γ u)) ∘L d u
    obtain ⟨R, hR, -⟩ := hez.self_of_nhds
    have h2 : (D s).det ≠ 0 := right_ne_zero_of_mul (det_transition h hs hR ▸ h0 s hs)
    have h3 : ∀ᶠ u in 𝓝[V] s, SignType.sign (D u).det = SignType.sign (D s).det :=
      (continuousWithinAt_det hγ hd hs he).eventually
        ((continuousAt_sign_of_ne_zero h2).eventually_mem
          ((isOpen_discrete {SignType.sign (D s).det}).mem_nhds rfl))
    refine ⟨σ * SignType.sign (D s).det, ?_, ?_⟩
    · rcases hσ with rfl | rfl <;> rcases lt_or_gt_of_ne h2 with h | h <;> simp [h]
    · filter_upwards [(hγ s hs).eventually hez, h3, self_mem_nhdsWithin] with u ⟨R, hR, h4⟩ h5 hu
      have h6 : LinearMap.det R.toLinearEquiv.toLinearMap ≠ 0 := R.toLinearEquiv.isUnit_det'.ne_zero
      have h7 : (SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) : ℤ) *
          SignType.sign (LinearMap.det R.toLinearEquiv.toLinearMap) = 1 := by
        rcases lt_or_gt_of_ne h6 with h | h <;> simp [h]
      simp only [f]
      rw [h4, det_transition h hu hR, sign_mul, ← h5, SignType.coe_mul]
      linear_combination (σ * SignType.sign (D u).det) * h7
  have hf : ContinuousOn f V := fun s hs => by
    obtain ⟨ε, -, hε⟩ := key s hs
    exact (tendsto_const_nhds.congr' (hε.mono fun u hu => hu.symm)).mono_right
      (by rw [hε.self_of_nhdsWithin hs])
  have hfd (s) : (f s : ℝ) * (Problem.transition γ s).det = o.sgn ((), (γ s).field)
      (P.problem.framedLinearization ((), (γ s).field) k) * |(Problem.transition γ s).det| := by
    rw [← sign_mul_self (Problem.transition γ s).det, ← mul_assoc, Int.cast_mul]
    simp
  rcases V.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · exact ⟨1, .inl rfl, fun s hs => hs.elim⟩
  · obtain ⟨ε, h1, h2⟩ := key s hs
    rw [← h2.self_of_nhdsWithin hs] at h1
    exact ⟨f s, h1, fun u hu => by rw [← hfd, hV.constant hf hs hu]⟩

end FurtherProofs.InstantonKnot
