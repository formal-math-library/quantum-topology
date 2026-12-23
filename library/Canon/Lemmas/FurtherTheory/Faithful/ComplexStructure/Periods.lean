/-
The periods of a twisted holomorphic form as a tangent cocycle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Invariance
import Canon.Lemmas.FurtherTheory.Faithful.Locus.TangentMap

/-!
# Period cocycles

The periods of the harmonic form of a twisted holomorphic form are a tangent cocycle, additive in
the form.  With the coboundaries these are all tangent cocycles, and a form whose periods are a
coboundary vanishes.

## Main results

* `FurtherTheory.Faithful.exists_periodCocycle`
* `FurtherTheory.Faithful.harmonicPeriod_add`, `FurtherTheory.Faithful.harmonicPeriod_smul`
-/

open Complex Matrix Set FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g n d}

/-- The integral of a harmonic form along a segment is the difference of the values of a
primitive. -/
theorem segmentPeriod_eq_sub {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hP : ContDiffOn ℝ ∞ P upperHalfPlaneSet)
    (hd : ∀ w ∈ upperHalfPlaneSet, dz P w = toVec (f w) ∧ dzbar P w = -toVec (star (f w)))
    {a b : ℂ} (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet) :
    segmentPeriod f a b = toVec.symm (P b - P a) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ upperHalfPlaneSet := fun t ht => by
    simpa [Complex.real_smul] using
      (convex_halfSpace_im_gt 0).add_smul_sub_mem (show 0 < a.im from ha) (show 0 < b.im from hb) ht
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => P (a + s * (b - a)))
      (toVec (harmonicForm f (a + t * (b - a)) (b - a))) t := fun t ht => by
    have h1 : HasDerivAt (fun s : ℝ => a + s * (b - a)) (b - a) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
    refine (((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (hmem t ht))).hasFDerivAt.comp_hasDerivAt t
        h1).congr_deriv ?_
    rw [fderiv_apply_eq_dz, (hd _ (hmem t ht)).1, (hd _ (hmem t ht)).2]
    simp [harmonicForm, sub_eq_add_neg, star_smul]
  have hc : ContinuousOn (fun t : ℝ => toVec (harmonicForm f (a + t * (b - a)) (b - a)))
      (Icc 0 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ => fderiv ℝ P (a + t * (b - a)) (b - a)) ?_
      fun t ht => by
        beta_reduce
        rw [fderiv_apply_eq_dz, (hd _ (hmem t ht)).1, (hd _ (hmem t ht)).2]
        simp [harmonicForm, sub_eq_add_neg, star_smul]
    exact ((hP.continuousOn_fderiv_of_isOpen isOpen_upperHalfPlaneSet
      (by simp)).comp (Continuous.continuousOn (by fun_prop)) hmem).clm_apply continuousOn_const
  ext i j
  let L : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℂ :=
    (EuclideanSpace.proj (i, j)).restrictScalars ℝ
  simp only [segmentPeriod, Matrix.of_apply]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => L (P (a + s * (b - a))))
    (fun t ht => L.hasFDerivAt.comp_hasDerivAt t (hder t (by rwa [uIcc_of_le zero_le_one] at ht)))
    ((L.continuous.comp_continuousOn hc).intervalIntegrable_of_Icc zero_le_one)).trans ?_
  simp [L]

/-- The normalised primitive of a harmonic form with values in the trace-free matrices is
trace-free. -/
theorem trace_primitive_eq_zero {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hP : ContDiffOn ℝ ∞ P upperHalfPlaneSet)
    (hd : ∀ w ∈ upperHalfPlaneSet, dz P w = toVec (f w) ∧ dzbar P w = -toVec (star (f w)))
    (hP0 : P I = 0) (hf : ∀ z : UpperHalfPlane, Matrix.trace (f z) = 0) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : Matrix.trace (toVec.symm (P z)) = 0 := by
  let T : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℂ := (LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap (Fin n) ℂ ℂ) ∘ₗ toVec.symm.toLinearMap)).restrictScalars ℝ
  have hT : ∀ p, T p = Matrix.trace (toVec.symm p) := fun p => rfl
  have hd' : ∀ u ∈ upperHalfPlaneSet, HasFDerivAt (fun u => T (P u)) (0 : ℂ →L[ℝ] ℂ) u :=
    fun u hu => by
    refine (T.hasFDerivAt.comp u ((hP.differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hu)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
    have h0 : Matrix.trace (f u) = 0 := hf ⟨u, hu⟩
    rw [ContinuousLinearMap.comp_apply, fderiv_apply_eq_dz, (hd u hu).1, (hd u hu).2, hT]
    simp [h0, star_eq_conjTranspose]
  have hc := (convex_halfSpace_im_gt 0).is_const_of_fderivWithin_eq_zero
    (fun u hu => (hd' u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hu, (hd' u hu).fderiv])
    hz (show I ∈ upperHalfPlaneSet by simp [upperHalfPlaneSet])
  rw [← hT, hc, hP0, map_zero]

/-- A marking without its values at the centre, at words. -/
theorem surfaceHom_mk {ι : RelatorGroup g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (w : FreeGroup (Fin g × Fin 2)) :
    ι (PresentedGroup.mk _ w) = h (PresentedGroup.mk _ (FreeGroup.map some w)) := by
  have e : ι.comp (PresentedGroup.mk _) =
      (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) :=
    FreeGroup.ext_hom _ _ fun x => by simpa [markedGenerator, PresentedGroup.of] using hι x
  exact DFunLike.congr_fun e w

/-- **The periods of a twisted form are a tangent cocycle.** -/
theorem exists_periodCocycle (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f) :
    ∃ c : ρ.tangentCocycles, ∀ w, c.1 w =
      harmonicPeriod h hh hf (PresentedGroup.mk _ (FreeGroup.map some w)) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨ι, hι, -⟩ := exists_surfaceHom hg hh
  obtain ⟨P, hPs, hP0, hPk, hPd, hPe⟩ := exists_skewPrimitive hh hf
  have haff := affine_of_generators (ι := ι) (ρ := ρ) hP0 fun x z hz => by
    rw [hι]; exact hPe x z hz
  refine ⟨⟨fun w => toVec.symm (P (moebius (ι (PresentedGroup.mk _ w)) I)),
    fun w => ⟨hPk _, trace_primitive_eq_zero hPs hPd hP0 hf.2.1 (moebius_mem _ hI)⟩,
    fun v w => ?_, ?_⟩, fun w => ?_⟩
  · obtain ⟨A, hA⟩ := toVec.surjective (P (moebius (ι (PresentedGroup.mk _ w)) I))
    beta_reduce
    rw [map_mul, map_mul, moebius_mul _ _ hI, haff _ _ (moebius_mem _ hI), ← hA, adjointRep_mk]
    simp
  · beta_reduce
    rw [PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))), map_one,
      moebius_one hI, hP0, map_zero]
  · refine Eq.trans ?_ (segmentPeriod_eq_sub hPs hPd hI (UpperHalfPlane.im_pos _)).symm
    simp only [hP0, sub_zero]
    rw [← moebius_coe, UpperHalfPlane.coe_I, surfaceHom_mk hι]

/-- The values of the period cocycle at all words are periods. -/
theorem periodCocycle_apply (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {f : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f) {c : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (w : FreeGroup (Fin g × Fin 2)) :
    c.1 w = harmonicPeriod h hh hf (PresentedGroup.mk _ (FreeGroup.map some w)) := by
  obtain ⟨c', hc'⟩ := exists_periodCocycle hg hh hf
  have e : c = c' := tangentCocycles_ext fun x => by rw [hc, hc', FreeGroup.map.of]; rfl
  rw [e, hc']

/-- The sum of two twisted forms is one. -/
theorem isAdjointDifferential_add {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ f') :
    IsAdjointDifferential h ρ fun z => f z + f' z :=
  ⟨fun i j => (hf.1 i j).add (hf'.1 i j), fun z => by
      rw [trace_add, hf.2.1 z, hf'.2.1 z, add_zero], fun x z => by
      rw [smul_add, hf.2.2 x z, hf'.2.2 x z, mul_add, add_mul]⟩

/-- The harmonic form of a continuous function is integrable along segments. -/
theorem intervalIntegrable_harmonicForm {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContinuousOn (fun z => f z i j) upperHalfPlaneSet) {a b : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet) (i j : Fin n) :
    IntervalIntegrable (fun t : ℝ => harmonicForm f (a + t * (b - a)) (b - a) i j)
      MeasureTheory.volume 0 1 := by
  have hmem : MapsTo (fun t : ℝ => a + (t : ℂ) * (b - a)) (Icc 0 1) upperHalfPlaneSet :=
    fun t ht => by
      simpa [Complex.real_smul] using (convex_halfSpace_im_gt 0).add_smul_sub_mem
        (show 0 < a.im from ha) (show 0 < b.im from hb) ht
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
  have hc : ∀ i j, ContinuousOn (fun t : ℝ => f (a + (t : ℂ) * (b - a)) i j) (Icc (0 : ℝ) 1) :=
    fun i j => (hf i j).comp (by fun_prop) hmem
  simp only [harmonicForm, Matrix.sub_apply, Matrix.smul_apply, Matrix.star_apply]
  exact ((hc i j).const_smul (b - a)).sub ((hc j i).const_smul (b - a)).star

/-- The integral of a harmonic form along a segment is additive in the form. -/
theorem segmentPeriod_add {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContinuousOn (fun z => f z i j) upperHalfPlaneSet)
    (hf' : ∀ i j, ContinuousOn (fun z => f' z i j) upperHalfPlaneSet) {a b : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet) :
    segmentPeriod (fun z => f z + f' z) a b = segmentPeriod f a b + segmentPeriod f' a b := by
  ext i j
  simp only [segmentPeriod, Matrix.add_apply, Matrix.of_apply]
  rw [← intervalIntegral.integral_add (intervalIntegrable_harmonicForm hf ha hb i j)
    (intervalIntegrable_harmonicForm hf' ha hb i j)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [harmonicForm, smul_add, star_add, Matrix.sub_apply, Matrix.add_apply]
  ring

/-- The integral of the conjugate of a harmonic form along a segment is the conjugate. -/
theorem segmentPeriod_conj {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ i j, ContinuousOn (fun z => f z i j) upperHalfPlaneSet) {a b : ℂ}
    (ha : a ∈ upperHalfPlaneSet) (hb : b ∈ upperHalfPlaneSet) (U : Matrix (Fin n) (Fin n) ℂ) :
    segmentPeriod (fun z => U * f z * star U) a b = U * segmentPeriod f a b * star U := by
  have hI : ∀ (i j : Fin n) (k l : Fin n), IntervalIntegrable (fun t : ℝ => U i l *
      harmonicForm f (a + t * (b - a)) (b - a) l k * (star U) k j) MeasureTheory.volume 0 1 :=
    fun i j k l => ((intervalIntegrable_harmonicForm hf ha hb l k).const_mul _).mul_const _
  have hform : ∀ z v, harmonicForm (fun z => U * f z * star U) z v =
      U * harmonicForm f z v * star U := fun z v => by
    simp [harmonicForm, mul_sub, sub_mul, mul_assoc]
  ext i j
  have e : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      (U * A * star U) i j = ∑ p : Fin n × Fin n, U i p.2 * A p.2 p.1 * (star U) p.1 j :=
    fun A => by simp [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
  rw [e]
  simp only [segmentPeriod, Matrix.of_apply, hform, e]
  rw [intervalIntegral.integral_finsetSum fun p _ => hI i j p.1 p.2]
  exact Finset.sum_congr rfl fun p _ => by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

/-- The periods are additive in the twisted form. -/
theorem harmonicPeriod_add (hh : IsTeichmullerPoint h) {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ f')
    (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh (isAdjointDifferential_add hf hf') y =
      harmonicPeriod h hh hf y + harmonicPeriod h hh hf' y :=
  segmentPeriod_add (fun i j => (hf.1 i j).continuousOn) (fun i j => (hf'.1 i j).continuousOn)
    (by simp [upperHalfPlaneSet]) (UpperHalfPlane.im_pos _)

/-- The periods are homogeneous over the reals in the twisted form. -/
theorem harmonicPeriod_smul (hh : IsTeichmullerPoint h) {f : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (r : ℝ) (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh (hf.const_smul (r : ℂ)) y = r • harmonicPeriod h hh hf y := by
  ext i j
  simp only [harmonicPeriod, segmentPeriod, Matrix.smul_apply, Matrix.of_apply]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [harmonicForm, Matrix.sub_apply, Matrix.smul_apply, Matrix.star_apply, star_smul]
  simp
  ring

/-- A tangent cocycle that agrees with a coboundary at the generators is a coboundary. -/
theorem isCoboundary_of_generators {c : ρ.tangentCocycles} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : star X = -X) (hX0 : Matrix.trace X = 0) (hc : ∀ x, c.1 (FreeGroup.of x) =
      X - ρ.holonomy (FreeGroup.of x) * X * star (ρ.holonomy (FreeGroup.of x))) :
    IsCoboundary c :=
  ⟨X, hX, hX0, fun w => congrFun (congrArg Subtype.val
    (tangentCocycles_ext (c' := coboundary ρ ⟨X, hX, hX0⟩) hc)) w⟩

/-- The tangent cocycles `c` and `c₁` are the periods of a twisted form and of its image under
`-*`. -/
def IsPeriodPair (h : SurfaceGroupExtension g →* SL(2, ℝ)) (hh : IsTeichmullerPoint h)
    (c c₁ : ρ.tangentCocycles) : Prop :=
  ∃ (f : ℂ → Matrix (Fin n) (Fin n) ℂ) (hf : IsAdjointDifferential h ρ f),
    (∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x))) ∧
      ∀ x, c₁.1 (FreeGroup.of x) = harmonicPeriod h hh hf.negStar (PresentedGroup.of (some x))

/-- A function of the twisted forms that are equal on the upper half plane has equal periods. -/
theorem harmonicPeriod_congr (hh : IsTeichmullerPoint h) {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ f')
    (e : EqOn f f' upperHalfPlaneSet) (y : SurfaceGroupExtension g) :
    harmonicPeriod h hh hf y = harmonicPeriod h hh hf' y := by
  ext i j
  simp only [harmonicPeriod, segmentPeriod, Matrix.of_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hm : I + t • ((h y • UpperHalfPlane.I : UpperHalfPlane) - I : ℂ) ∈ upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).add_smul_sub_mem
      (show 0 < (I : ℂ).im by simp) (UpperHalfPlane.im_pos (h y • UpperHalfPlane.I)) ht
  rw [Complex.real_smul] at hm
  simp only [harmonicForm]
  rw [e hm]

variable {hh : IsTeichmullerPoint h} {c c₁ c' c₁' : ρ.tangentCocycles}

/-- Period pairs add. -/
theorem IsPeriodPair.add (hc : IsPeriodPair h hh c c₁) (hc' : IsPeriodPair h hh c' c₁') :
    IsPeriodPair h hh (c + c') (c₁ + c₁') := by
  obtain ⟨f, hf, h1, h2⟩ := hc
  obtain ⟨f', hf', h1', h2'⟩ := hc'
  refine ⟨_, isAdjointDifferential_add hf hf', fun x => ?_, fun x => ?_⟩
  · rw [harmonicPeriod_add hh hf hf', ← h1, ← h1']
    rfl
  · rw [harmonicPeriod_congr hh _ (isAdjointDifferential_add hf.negStar hf'.negStar)
      (fun z _ => by simp [negStarDifferential]), harmonicPeriod_add hh hf.negStar hf'.negStar,
      ← h2, ← h2']
    rfl

/-- Period pairs scale. -/
theorem IsPeriodPair.smul (r : ℝ) (hc : IsPeriodPair h hh c c₁) :
    IsPeriodPair h hh (r • c) (r • c₁) := by
  obtain ⟨f, hf, h1, h2⟩ := hc
  refine ⟨_, hf.const_smul (r : ℂ), fun x => ?_, fun x => ?_⟩
  · rw [harmonicPeriod_smul hh hf, ← h1]
    rfl
  · refine Eq.trans ?_ (harmonicPeriod_congr hh (hf.negStar.const_smul (r : ℂ)) _
      (fun z _ => smul_comm (r : ℂ) I (f z)) _)
    rw [harmonicPeriod_smul hh hf.negStar, ← h2]
    rfl

/-- The image of a twisted form under `-*` has as its image the negative of the form. -/
theorem IsPeriodPair.rotate (hc : IsPeriodPair h hh c c₁) : IsPeriodPair h hh c₁ (-c) := by
  obtain ⟨f, hf, h1, h2⟩ := hc
  refine ⟨_, hf.negStar, h2, fun x => ?_⟩
  rw [harmonicPeriod_congr hh _ (hf.const_smul ((-1 : ℝ) : ℂ))
    (fun z _ => by simp [negStarDifferential, smul_smul]), harmonicPeriod_smul hh hf, ← h1]
  simp

/-- Every tangent cocycle is, up to a coboundary, the first member of a period pair. -/
theorem exists_isPeriodPair (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (c : ρ.tangentCocycles) :
    ∃ c' c₁ : ρ.tangentCocycles, IsPeriodPair h hh c' c₁ ∧ IsCoboundary (c - c') := by
  obtain ⟨f, hf, X, hX, hX0, hper⟩ := exists_harmonicPeriod_eq_add_coboundary hg hh ρ c
  obtain ⟨c', hc'⟩ := exists_periodCocycle hg hh hf
  obtain ⟨c₁, hc₁⟩ := exists_periodCocycle hg hh hf.negStar
  have hc'' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)) :=
    fun x => by rw [hc', FreeGroup.map.of]; rfl
  refine ⟨c', c₁, ⟨f, hf, hc'', fun x => by rw [hc₁, FreeGroup.map.of]; rfl⟩,
    isCoboundary_of_generators hX hX0 fun x => ?_⟩
  change c.1 _ - c'.1 _ = _
  rw [hc'', hper]
  abel

/-- A period pair whose first member is a coboundary is zero. -/
theorem IsPeriodPair.eq_zero (hg : 2 ≤ g) (hc : IsPeriodPair h hh c c₁) (h0 : IsCoboundary c) :
    c₁ = 0 := by
  obtain ⟨f, hf, h1, h2⟩ := hc
  obtain ⟨X, -, -, hX⟩ := h0
  have hz := eq_zero_of_harmonicPeriod_eq_coboundary hg hh hf (X := -X) fun x => by
    rw [← h1, hX]
    simp
    abel
  refine tangentCocycles_ext fun x => ?_
  rw [h2, harmonicPeriod_congr hh _ (hf.const_smul ((0 : ℝ) : ℂ))
    (fun z hz' => by simp [negStarDifferential, hz ⟨z, hz'⟩]), harmonicPeriod_smul hh hf]
  simp

end FurtherTheory.Faithful
