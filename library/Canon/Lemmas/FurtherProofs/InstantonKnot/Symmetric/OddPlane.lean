/-
The deformation operator of the standard connection on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.AdjointSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeStabilizer
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised

/-!
# The standard connection on the projective plane

The bundle of quaternion algebras of the tautological line has a parallel imaginary unit, which
spans the cokernel of the deformation operator on one-forms with imaginary values.  The kernel is
zero.  So the operator is invertible with one more unknown, the multiple of this unit.

## Main definition

* `FurtherProofs.InstantonKnot.unitPair`: the imaginary unit as a value of the operator.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_stabilised_of_index_eq`: one more unknown.
* `FurtherProofs.InstantonKnot.LineBundle.isInvertible_unitPair`: **the operator** with one more
  unknown.
* `FurtherProofs.InstantonKnot.ProjectiveCover.isInvertible_line`: the case of the projective
  plane.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (stabilised)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An injective Fredholm operator of index `-1` becomes invertible with one more unknown, whose
value is not in the image. -/
theorem isInvertible_stabilised_of_index_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {D : X →L[ℝ] Y}
    (hD : IsFredholm D) (h0 : D.ker = ⊥) (hi : D.toLinearMap.index = -1) {q : Y}
    (hq : q ∉ D.range) : (stabilised D ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight q) (0 : X →L[ℝ] Fin 0 → ℝ)).IsInvertible := by
  have h1 : FiniteDimensional ℝ (Y ⧸ D.range) := hD.finite_coker
  have h2 : finrank ℝ (Y ⧸ D.range) = 1 := by
    have h3 : (finrank ℝ D.ker : ℤ) - finrank ℝ (Y ⧸ D.range) = -1 := hi
    rw [h0, finrank_bot] at h3
    omega
  have h3 : D.range.mkQ q ≠ 0 := fun h => hq ((Submodule.Quotient.mk_eq_zero _).1 h)
  refine ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 ((injective_iff_map_eq_zero _).2 fun x hx => ?_))
    (LinearMap.range_eq_top.2 fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  · have h4 : D x.1 + x.2 0 • q = 0 := congrArg Prod.fst hx
    have h5 : x.2 0 = 0 := by
      by_contra h
      refine hq ⟨-(x.2 0)⁻¹ • x.1, ?_⟩
      have h6 := eq_neg_of_add_eq_zero_left h4
      simp [h6, smul_smul, h]
    rw [h5, zero_smul, add_zero] at h4
    have h6 : x.1 ∈ D.ker := h4
    rw [h0, Submodule.mem_bot] at h6
    exact Prod.ext h6 (funext fun i => by rw [Subsingleton.elim i 0]; exact h5)
  · obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h3).1 h2 (D.range.mkQ y.1)
    obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hc
    refine ⟨(-x, fun _ => c), Prod.ext ?_ (Subsingleton.elim _ _)⟩
    have hx' : D x = c • q - y.1 := hx
    simp [hx']

/-- The first imaginary unit as a value of the deformation operator. -/
def unitPair : ImaginaryForm 4 :=
  imaginaryPart (WithLp.toLp 2 (Pi.single 0 (ofPair Complex.I 0)))

theorem toForm_unitPair : toForm unitPair = WithLp.toLp 2 (Pi.single 0 (ofPair Complex.I 0)) :=
  toForm_imaginaryPart fun i => by
    obtain rfl | h := eq_or_ne i 0
    · simp
    · simp [h]

theorem unitPair_ne_zero : unitPair ≠ 0 := fun h => by
  have h1 := congrArg (fun a : ImaginaryForm 4 => (toForm a 0).imI) h
  simp [toForm_unitPair] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The first imaginary unit is a parallel section. -/
theorem LineBundle.unitPair_mem_parallelSections {T : MetricFrame I M 4} (L : LineBundle T) :
    (fun _ => unitPair) ∈ L.toQuaternionBundle.imaginaryValues.parallelSections := by
  set F := L.toQuaternionBundle
  have h1 : (fun _ => ofPair Complex.I 0) ∈ F.parallelSections :=
    ⟨L.isSmooth_ofPair_I, funext fun x => PiLp.ext fun i => L.deriv_ofPair_I i x⟩
  obtain ⟨N, hN, hN'⟩ := F.exists_isParallel_single
  have h2 := hN.mem_parallelSections h1
  simp only [ContinuousLinearMap.coe_coe, hN'] at h2
  exact (MetricBundle.isParallel_projection
    (F.isInvariant_imaginary.tensor T.values)).mem_parallelSections h2

variable [BoundarylessManifold I M]

variable {T : MetricFrame I M 4} (L : LineBundle T) (hT : T.IsFubiniStudy)

section Kaehler

variable {F : QuaternionBundle T} (hF : F.IsKaehler)
include hT hF

/-- The curvature term of the deformation operator is not negative. -/
theorem QuaternionBundle.isNonneg_imaginarySymbol : F.imaginaryForms.IsNonneg imaginarySymbol :=
  (MetricBundle.isNonneg_valueSymbol (.inr rfl) hT hF).of_isParallel isParallel_toForm
    toForm_imaginarySymbol

/-- The curvature term of the adjoint operator is not negative. -/
theorem QuaternionBundle.isNonneg_adjoint_imaginarySymbol :
    F.imaginaryValues.IsNonneg fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i) :=
  (MetricBundle.isNonneg_adjoint_valueSymbol (.inr rfl) hT hF).of_isParallel
    isParallel_toForm_values fun i v => by
      show toForm (-ContinuousLinearMap.adjoint (imaginarySymbol i) v) = -_
      rw [map_neg, toForm_adjoint_imaginarySymbol]
      rfl

end Kaehler

namespace LineBundle

variable (hL : L.toQuaternionBundle.IsKaehler)
  (h0 : ∀ x, L.gaugeCurvature (T.index x) 0 1 x ≠ 0) [ConnectedSpace M]
include hT hL h0

/-- **The parallel sections** are the multiples of the first imaginary unit. -/
theorem exists_eq_smul_unitPair {w : M → ImaginaryForm 4}
    (hw : w ∈ L.toQuaternionBundle.imaginaryValues.parallelSections) :
    ∃ c : ℝ, ∀ x, w x = c • unitPair := by
  set F := L.toQuaternionBundle
  have hw' := QuaternionBundle.isParallel_toForm_values.mem_parallelSections hw
  set f : M → ℍ[ℝ] := fun x => toForm (w x) 0 with hf
  have h1 : f ∈ F.parallelSections := F.isParallel_values_proj.mem_parallelSections hw'
  have h2 := MetricBundle.eq_single_of_mem_parallelSections_values (.inr rfl) hT hL hw'
  have h3 (x : M) : partJ (f x) = 0 := by
    have h4 := MetricBundle.gaugeCurvature_eq_zero h1.1 h1.2 (T.mem_source_index x) 0 1
    rw [L.gaugeCurvature_toQuaternionBundle (T.mem_source_index x)] at h4
    have h5 := congrArg partJ ((smul_eq_zero_iff_right (h0 x)).1 h4)
    have h6 : Complex.I * ((L.phase (T.index x) x : ℂ) * partJ (f x)) = 0 := h5
    simpa using h6
  have h4 (x : M) : f x = (f x).imI • ofPair Complex.I 0 := by
    have h5 : (f x).re = 0 := re_toForm _ _
    have h6 := congrArg Complex.re (h3 x)
    have h7 := congrArg Complex.im (h3 x)
    simp only [partJ, LinearMap.coe_mk, AddHom.coe_mk, Complex.zero_re, Complex.zero_im] at h6 h7
    ext <;> simp [h5, h6, h7]
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have h5 : (fun x => f x - (f x₀).imI • ofPair Complex.I 0) ∈ F.parallelSections :=
    F.parallelSections.sub_mem h1 (F.parallelSections.smul_mem (f x₀).imI
      ⟨L.isSmooth_ofPair_I, funext fun x => PiLp.ext fun i => L.deriv_ofPair_I i x⟩)
  refine ⟨(f x₀).imI, fun x => toForm.injective ?_⟩
  have h6 : ‖f x - (f x₀).imI • ofPair Complex.I 0‖ = ‖f x₀ - (f x₀).imI • ofPair Complex.I 0‖ :=
    MetricBundle.norm_eq_of_deriv_eq_zero isOpen_univ isPreconnected_univ
      (fun y _ => h5.1.isDiffAt y) (fun y _ i => congrArg (fun a => a i) (congrFun h5.2 y))
      (mem_univ x) (mem_univ x₀)
  rw [← h4 x₀, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h6
  have h7 : f x = (f x₀).imI • ofPair Complex.I 0 := h6.trans (h4 x₀)
  rw [map_smul, toForm_unitPair]
  refine (h2 x).trans (PiLp.ext fun i => ?_)
  obtain rfl | h := eq_or_ne i 0
  · simpa using h7
  · simp [h]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M]

/-- **One more unknown** makes the deformation operator of a line bundle whose curvature is a
multiple of the Kähler form invertible. -/
theorem isInvertible_unitPair {q : Lp (ImaginaryForm 4) 2 T.volume}
    (hq : q =ᵐ[T.volume] fun _ => unitPair) :
    (stabilised (L.toQuaternionBundle.imaginaryForms.diracOperator imaginarySymbol 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight q)
        (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible := by
  set F := L.toQuaternionBundle
  have h := F.isParallelSymbol_imaginarySymbol
  have hγ := isDiracSymbol_imaginarySymbol
  have h1 := QuaternionBundle.isNonneg_imaginarySymbol hT hL
  have h2 := QuaternionBundle.isNonneg_adjoint_imaginarySymbol hT hL
  have h3 : F.imaginaryForms.parallelSections = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw =>
    funext fun x => toForm.injective ((congrFun
      (MetricBundle.eq_zero_of_mem_parallelSections_forms (.inr rfl) hT hL
        (QuaternionBundle.isParallel_toForm.mem_parallelSections hw)) x).trans (map_zero _).symm)
  have h4 : finrank ℝ F.imaginaryValues.parallelSections = 1 := by
    refine finrank_eq_one ⟨_, L.unitPair_mem_parallelSections⟩ (fun h => ?_) fun w => ?_
    · exact unitPair_ne_zero (congrFun (congrArg Subtype.val h) (Classical.arbitrary M))
    · obtain ⟨c, hc⟩ := L.exists_eq_smul_unitPair hT hL h0 w.2
      exact ⟨c, Subtype.ext (funext fun x => (hc x).symm)⟩
  refine isInvertible_stabilised_of_index_eq (h.isFredholm_of_compactSpace hγ 0).1 ?_ ?_ ?_
  · have := (h.isFredholm_of_compactSpace hγ 0).1.finite_ker
    refine Submodule.finrank_eq_zero.1 ?_
    rw [h.ker_diracOperator hγ h1, MetricBundle.finrank_ker_jetGradient, h3, finrank_bot]
  · rw [h.index_eq_of_isNonneg hγ h1 h2, h3, h4]
    simp
  · rintro ⟨J, hJ⟩
    have hJ' : F.imaginaryForms.diracOperator imaginarySymbol 0 J = q := hJ
    have h5 := L.unitPair_mem_parallelSections
    obtain ⟨K, hK⟩ := h5.1.exists_isJet (HasCompactSupport.of_compactSpace _)
    have h6 : F.imaginaryValues.jetValue K = q := Lp.ext (hK.fst_ae_eq.trans hq.symm)
    have h7 : F.imaginaryValues.formalAdjoint imaginarySymbol 0 K = 0 := by
      have h8 : F.imaginaryValues.formalAdjoint imaginarySymbol 0 = F.imaginaryValues.diracOperator
          (fun i => -ContinuousLinearMap.adjoint (imaginarySymbol i)) 0 := by
        simp [MetricBundle.formalAdjoint]
      rw [h8]
      refine Lp.ext (((hK.coeFn_diracOperator _).trans (.of_forall fun x => ?_)).trans
        (Lp.coeFn_zero _ _ _).symm)
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← MetricBundle.gradient_apply, h5.2]
      exact map_zero _
    have h8 := h.inner_diracOperator (B := 0) J K
    rw [h7, inner_zero_right, h6, hJ', inner_self_eq_zero, ← h6] at h8
    have h9 : K = 0 := F.imaginaryValues.injective_jetValue (h8.trans (map_zero _).symm)
    rw [h9] at hK
    exact unitPair_ne_zero (congrFun (hK.section_eq .zero) (Classical.arbitrary M))

end LineBundle

/-- **The tautological line over the projective plane**: with one more unknown the deformation
operator is invertible. -/
theorem ProjectiveCover.isInvertible_line (C : ProjectiveCover planeBasis I M)
    (hE : finrank ℝ E = 4) [ConnectedSpace M] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
    {q : Lp (ImaginaryForm 4) 2 (C.toMetricFrame hE).volume}
    (hq : q =ᵐ[(C.toMetricFrame hE).volume] fun _ => unitPair) :
    (stabilised ((C.line hE).toQuaternionBundle.imaginaryForms.diracOperator imaginarySymbol 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight q)
        (0 : _ →L[ℝ] Fin 0 → ℝ)).IsInvertible := by
  have h1 : ∀ i j : Fin 4, Complex.im (inner ℂ (planeBasis.vec i) (planeBasis.vec j)) =
      kaehlerMatrix i j := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [planeBasis, kaehlerMatrix, EuclideanSpace.inner_single_left]
  refine (C.line hE).isInvertible_unitPair (fun _ _ hk => C.riemann_eq hE h1 hk)
    (isKaehler_line C hE) (fun x => ?_) hq
  rw [gaugeCurvature_line ((C.toMetricFrame hE).mem_source_index x), h1]
  simp [kaehlerMatrix]

end FurtherProofs.InstantonKnot
