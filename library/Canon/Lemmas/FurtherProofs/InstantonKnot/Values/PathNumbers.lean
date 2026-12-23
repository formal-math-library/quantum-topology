import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.FamilyValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PathIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CarriedNumbers

/-!
# The numbers of a closed four-manifold along a path

Along a path of metrics and perturbations on a closed four-manifold let all solutions of the
equation of anti-self-duality be irreducible and regular, where the time is a further parameter, and
let sequences of solutions have limits.  Then the number of a point and the number of two copies of
a surface are the same at both ends.  The surface is given by closed bivectors, which depend on the
metric: they are dual to the same class.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.HasNumbers.of_path`
* `FurtherProofs.InstantonKnot.Perturbation.HasNumbers.of_path_of_eq_one`: the path ends at the
  metric of the frames.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Function Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Products of forms which are carried back. -/
private theorem comap_wedge {M N V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {k l : ℕ} {L : (M → V) →ₗ[ℝ] N → W}
    (Ω : SectionForm N W k) (Ω' : SectionForm N W l) :
    (Ω.wedge Ω').comap L = (Ω.comap L).wedge (Ω'.comap L) :=
  funext fun A => AlternatingMap.ext fun a =>
    (Ω.wedge_apply Ω' (L A) fun i => L (a i)).trans ((Ω.comap L).wedge_apply (Ω'.comap L) A a).symm

private theorem wedge_zero {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k l : ℕ}
    (Ω : SectionForm M V k) : Ω.wedge (0 : SectionForm M V l) = 0 :=
  funext fun A => AlternatingMap.ext fun a => by
    rw [Ω.wedge_apply]
    simp [WedgeAlgebra.altSum]

private theorem eq_mul_of_inv_mul_eq {a b c p v w : ℝ} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : w⁻¹ * b = v⁻¹ * a) (hp : c * a = p * v) : c * b = p * w := by
  field_simp at h
  exact mul_left_cancel₀ hv (by linear_combination c * h + w * hp)

/-- Operators onto a Banach space whose kernel has a finite dimension. -/
private theorem isFredholm_of_surjective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {L : X →L[ℝ] Y}
    (h : Surjective L) (hL : FiniteDimensional ℝ L.ker) :
    L.IsFredholm ∧ L.toLinearMap.index = finrank ℝ L.ker := by
  have h1 : L.range = ⊤ := LinearMap.range_eq_top.2 h
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm hL ?_ ?_, LinearMap.index_of_surjective h⟩
  · rw [h1]
    exact isClosed_univ
  · rw [h1]
    infer_instance

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {k : ℕ}
  {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}

/-- Integrals of multiples of a form. -/
private theorem integral_const_smul (c : ℝ) (Ω : SectionForm M FormSpace k) :
    P.integral K sgn ((c • Ω).onPairs Λ) = c * P.integral K sgn (Ω.onPairs Λ) :=
  (MeasureTheory.integral_congr_ae (.of_forall fun _ => mul_left_comm _ c _)).trans
    (MeasureTheory.integral_const_mul c _)

end Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- The square of the form of a surface is closed. -/
private theorem isExtDeriv_wedge_surfaceForm
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β) :
    F.forms.IsExtDeriv F.irreducibles ((F.surfaceForm β).wedge (F.surfaceForm β)) 0 := by
  have h1 := QuaternionBundle.isExtDeriv_surfaceForm (F := F) hβ
  have h2 := h1.wedge h1
  rwa [wedge_zero, smul_zero] at h2

namespace Family

/-- The solutions for one metric and one smooth perturbation are irreducible, regular and of the
dimension four, and sequences of solutions have limits. -/
private structure IsRegularFamily (P : Family F Unit) : Prop where
  isSmoothTerm_fixedTerm : P.fixedTerm.IsSmoothTerm
  isSmoothTerm_localTerm (m) : (P.localTerm m).IsSmoothTerm
  exists_hasGap_and_surjective (A : M → FormSpace) :
    (P.problem fun _ _ => ()).IsSolution ((), A) → (∃ C, F.HasGap A C) ∧
      ∀ L, (P.problem fun _ _ => ()).IsLinearization ((), A) L →
        Surjective L ∧ finrank ℝ L.ker = 4
  isProperAt : P.IsProperAt ()

section Unit

variable {P : Family F Unit} {Q : Perturbation (F.stretch (P.metric ()))}
  (hQ : Q.toFun = (P.rebase ()).term ())
include hQ

/-- The equation of a perturbation in the frames of its metric. -/
private theorem isImage_family :
    (F.isEquivalence_stretch P.isCompact_core fun _ => P.metric_eq_one ()).IsImage
      (P.problem fun _ _ => ()) ((Q.family Unit).problem fun _ _ => ()) := by
  have h1 (l : Unit) : (P.stretch P.isCompact_core fun _ => P.metric_eq_one ()).metric l =
      (Q.family Unit).metric l := MetricFrame.Stretch.ext <| funext fun x =>
        MetricFrame.Stretch.relative_toFun_eq_one _ _ rfl
  have h2 (l : Unit) : (P.stretch P.isCompact_core fun _ => P.metric_eq_one ()).term l =
      (Q.family Unit).term l := (Q.family_term l).trans hQ |>.symm
  have h3 : (P.stretch P.isCompact_core fun _ => P.metric_eq_one ()).problem (fun _ _ => ()) =
      (Q.family Unit).problem fun _ _ => () :=
    congrArg₂ (fun m t => Problem.mk m t fun _ _ => ()) (funext h1) (funext h2)
  rw [← h3]
  exact P.isImage_stretch _ _ fun _ _ => rfl

/-- Components along the frames of the metric. -/
private def componentsMap (P : Family F Unit) : (M → FormSpace) →ₗ[ℝ] M → FormSpace where
  toFun := (P.metric ()).components
  map_add' := (P.metric ()).components_add
  map_smul' c a := (P.metric ()).components_smul a c

/-- The orientations `o` and `o'` correspond. -/
private def IsSignsFor (o : P.Signs univ) (o' : (Q.family Unit).Signs univ) : Prop :=
  let e := (isImage_family hQ).transfer P.continuous_metric (Q.family Unit).continuous_metric
  ∀ l A, F.theory.IsField A → o.IsTurned o'
    (⟨(l, A), mem_univ A⟩ : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ})
    (⟨(l, (F.isEquivalence_stretch P.isCompact_core fun _ => P.metric_eq_one ()).carry A),
      mem_univ _⟩ : (T.stretch (P.metric ())).FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ})
    e.jets (e.values l) 1

omit hQ in
/-- There are positive families through all solutions. -/
private theorem IsRegularFamily.exists_isPositiveFamily (h : P.IsRegularFamily) (o : P.Signs univ)
    (z : (P.problem fun _ _ => ()).SolutionSpace univ) : ∃ V γ,
      o.IsPositiveFamily (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z := by
  obtain ⟨D, hD⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨L, hL⟩ := P.exists_isLinearization (z := (z.parameter, z.field))
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) z.isSolution.isField hD
  obtain ⟨⟨C, hC⟩, h1⟩ := h.exists_hasGap_and_surjective z.field z.isSolution
  exact Family.exists_isPositiveFamily o (fun _ _ => mem_univ _) z hC hL (h1 L hL).1 _ (h1 L hL).2
    h.isSmoothTerm_fixedTerm h.isSmoothTerm_localTerm

variable (h : P.IsRegularFamily) {o : P.Signs univ} (ho : o.IsInvariant)
  {o' : (Q.family Unit).Signs univ} (ht : IsSignsFor hQ o o')
include h ho ht

/-- The integral of a form over the solutions of a perturbation, as an integral over the solutions
in other frames. -/
private theorem integral_eq_of_isSignsFor {Ω Ω' : SectionForm M FormSpace 4}
    (hΩ : F.IsBasic F.irreducibles Ω) (hd : F.forms.IsExtDeriv F.irreducibles Ω 0)
    (hΩ' : F.IsBasic F.irreducibles (Ω'.comap P.componentsMap)) {γ : SectionForm M FormSpace 3}
    (hγ : F.forms.IsExtDeriv F.irreducibles γ (Ω'.comap P.componentsMap - Ω))
    (hγ' : F.IsBasic F.irreducibles γ) :
    Q.problem.integral univ o'.sgn (Ω'.onPairs Unit) =
      (P.problem fun _ _ => ()).integral univ o.sgn (Ω.onPairs Unit) := by
  have hcov := h.exists_isPositiveFamily o
  have hgap (z : (P.problem fun _ _ => ()).SolutionSpace univ) :=
    (h.exists_hasGap_and_surjective z.field z.isSolution).1
  have h𝒟 (z : (P.problem fun _ _ => ()).SolutionSpace univ) : z.field ∈ F.irreducibles :=
    ⟨z.isSolution.isField.1, (hgap z).choose_spec.isIrreducible⟩
  have h1 := (isImage_family hQ).integral_eq_mul_of_family ho ht hcov hgap hΩ' h𝒟 (Ω' := Ω')
    fun A hA a ha => by
      have h3 (b : M → FormSpace) (x : M) :
          formMap ((T.stretch (P.metric ())).derivMatrix T (OpenPartialHomeomorph.refl M) x)
            ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) =
              P.componentsMap b x := by
        have h4 := congrFun (F.carry_stretch P.isCompact_core (fun _ => P.metric_eq_one ()) b) x
        have h5 := congrFun (F.carry_stretch P.isCompact_core (fun _ => P.metric_eq_one ()) 0) x
        rw [QuaternionBundle.IsEquivalence.carry_apply] at h4 h5
        rw [Pi.zero_apply, map_zero, zero_add] at h5
        rw [h5.trans (congrFun (map_zero P.componentsMap) x), Pi.zero_apply, add_zero] at h4
        exact h4
      have h4 := F.carry_stretch P.isCompact_core (fun _ => P.metric_eq_one ()) A
      rw [h4]
      exact congrArg (Ω' _) (funext fun i => funext fun x => h3 (a i) x)
  refine h1.trans ?_
  rw [Int.cast_one, one_mul]
  exact integral_eq_of_isExtDeriv ho hcov hgap (fun _ => mem_univ _) h.isProperAt h𝒟 hγ' hΩ hΩ' hγ
    hd

/-- The form of a point. -/
private theorem integral_pointClassForm_eq [ConnectedSpace M] :
    ((T.stretch (P.metric ())).volume.real univ)⁻¹ * Q.problem.integral univ o'.sgn
        ((F.stretch (P.metric ())).pointClassForm.onPairs Unit) =
      (T.volume.real univ)⁻¹ *
        (P.problem fun _ _ => ()).integral univ o.sgn (F.pointClassForm.onPairs Unit) := by
  have hL (a : M → FormSpace) : P.componentsMap a = (P.metric ()).components a := rfl
  obtain ⟨γ, hγ, hγ'⟩ := QuaternionBundle.exists_isExtDeriv_pointClassForm_stretch_sub (F := F) hL
  have h1 := integral_eq_of_isSignsFor hQ h ho ht
    (Ω := (T.volume.real univ)⁻¹ • F.pointClassForm)
    (Ω' := ((T.stretch (P.metric ())).volume.real univ)⁻¹ •
      (F.stretch (P.metric ())).pointClassForm)
    (QuaternionBundle.isBasic_pointClassForm.const_smul _)
    (by simpa using QuaternionBundle.isExtDeriv_pointClassForm.const_smul _)
    (((QuaternionBundle.isBasic_pointClassForm.const_smul _).comap_stretch hL).mono
      (QuaternionBundle.irreducibles_subset_stretch hL)) hγ hγ'
  exact (integral_const_smul _ _).symm.trans (h1.trans (integral_const_smul _ _))

/-- The square of the form of a surface. -/
private theorem integral_wedge_surfaceForm_eq
    {β β' : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
    (hβ' : IsClosedBivector (T.stretch (P.metric ())) β')
    (hββ' : (P.metric ()).AreHomologous β β') :
    Q.problem.integral univ o'.sgn ((((F.stretch (P.metric ())).surfaceForm β').wedge
        ((F.stretch (P.metric ())).surfaceForm β')).onPairs Unit) =
      (P.problem fun _ _ => ()).integral univ o.sgn
        (((F.surfaceForm β).wedge (F.surfaceForm β)).onPairs Unit) := by
  have hL (a : M → FormSpace) : P.componentsMap a = (P.metric ()).components a := rfl
  obtain ⟨γ, hγ, hγ'⟩ :=
    QuaternionBundle.exists_isExtDeriv_surfaceForm_stretch_sub (F := F) hL hβ hβ' hββ'
  have h1 := (QuaternionBundle.isBasic_surfaceForm (F := F.stretch (P.metric ())) hβ')
  have h2 := (h1.comap_stretch hL).mono (QuaternionBundle.irreducibles_subset_stretch hL)
  have h3 := QuaternionBundle.isBasic_surfaceForm (F := F) hβ
  have h4 := QuaternionBundle.isExtDeriv_surfaceForm (F := F) hβ
  obtain ⟨γ', h5, h6⟩ := QuaternionBundle.exists_isExtDeriv_wedge_sub h4 h3 h2 hγ hγ' hγ hγ'
  have h7 : (((F.stretch (P.metric ())).surfaceForm β').wedge
      ((F.stretch (P.metric ())).surfaceForm β')).comap P.componentsMap =
        (((F.stretch (P.metric ())).surfaceForm β').comap P.componentsMap).wedge
          (((F.stretch (P.metric ())).surfaceForm β').comap P.componentsMap) := comap_wedge _ _
  refine integral_eq_of_isSignsFor hQ h ho ht (γ := γ') (h3.wedge h3)
    (isExtDeriv_wedge_surfaceForm hβ) ?_ ?_ h6
  · rw [h7]
    exact h2.wedge h2
  · rw [h7]
    exact h5

omit ho ht in
/-- Solutions in the frames of the metric are regular. -/
private theorem isRegularPoint {A : M → FormSpace}
    (hA : (F.stretch (P.metric ())).IsSolution Q.toFun A) : Q.IsRegularPoint 4 A := by
  have hP := isImage_family hQ
  obtain ⟨A, rfl⟩ :=
    (F.isEquivalence_stretch P.isCompact_core fun _ => P.metric_eq_one ()).carry.surjective A
  have h1 := Perturbation.isSolution_problem_iff.2 hA
  have h2 := ((hP.transfer P.continuous_metric
    (Q.family Unit).continuous_metric).isomorphism.isSolution_iff () A).1 h1
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨h3, h4⟩ := (h.exists_hasGap_and_surjective A h2).2 _ (isLinearization_of_isSolution hC h2)
  obtain ⟨h5, h6, h7⟩ := hP.isRegularPair (k := 4) h2
    ⟨h3, .of_finrank_pos (four_pos.trans_eq h4.symm), h4⟩
  obtain ⟨C', hC'⟩ := (F.stretch (P.metric ())).imaginaryForms.exists_isEmbedded
  obtain ⟨h8, h9⟩ := isFredholm_of_surjective h5 h6
  exact ⟨_, isLinearization_of_isSolution hC' h1, h8, h9.trans (congrArg Nat.cast h7), h5⟩

end Unit

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {c : ℝ → Λ}
  {hc : ContDiff ℝ ∞ c} {l₀ : Λ} {J : Set ℝ} {t : ℝ}

/-- The solutions where a path stands still. -/
private theorem isRegularFamily_still (hP : P.fixedTerm.IsSmoothTerm)
    (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) (hJ : IsOpen J) (hcJ : ∀ t ∈ J, c t = l₀) (ht : t ∈ J)
    (hreg : ∀ A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
      (∃ C, F.HasGap A C) ∧ ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
        Surjective L ∧ finrank ℝ L.ker = 4 + 1) (hp : P.IsProperAt (c t)) :
    (P.still l₀).IsRegularFamily where
  isSmoothTerm_fixedTerm := hP
  isSmoothTerm_localTerm := hP'
  exists_hasGap_and_surjective A hA := ⟨(hreg A ((isSolution_comp_iff hJ hcJ ht).2 hA)).1,
    fun _ hL => surjective_and_finrank_ker_still hJ hcJ ht (fun A hA => (hreg A hA).2) hA hL⟩
  isProperAt := IsProperAt.comp (hcJ t ht ▸ hp) contDiff_const

variable [FiniteDimensional ℝ Λ]

/-- An orientation for one parameter in the frames of its metric gives one for all parameters. -/
private theorem exists_isSignsFor {Q : Perturbation (F.stretch (P.metric l₀))}
    (hQ : Q.toFun = (P.rebase l₀).term l₀) {o' : (Q.family Unit).Signs univ}
    (ho' : o'.IsInvariant) : ∃ o : P.Signs univ, o.IsInvariant ∧
      IsSignsFor (P := P.still l₀) hQ (o.comp (contDiff_const (c := l₀))) o' := by
  obtain ⟨o₀, ho₀, ht⟩ := (isImage_family (P := P.still l₀) hQ).exists_signs ho'
  have h1 (A : M → FormSpace) : (P.still l₀).operator () A = P.operator l₀ A :=
    (P.fieldOperator_comp (contDiff_const (c := l₀)) ((), A)).symm
  obtain ⟨o, ho, h2⟩ := ho₀.exists_sign_eq (P := P) (l₀ := ()) (l := l₀) fun A _ => h1 A
  refine ⟨o, ho, fun l A hA => ⟨(ht l A).apply_eq, fun {p q S} hS hi => ?_⟩⟩
  exact ((ht l A).sign_carried hS hi).trans
    (congrArg (1 * ·) (h2 hA (hS.trans (h1 A)) hi).symm)

/-- An orientation for all parameters gives one for one parameter in the frames of its metric. -/
private theorem exists_isSignsFor_of_isInvariant {Q : Perturbation (F.stretch (P.metric l₀))}
    (hQ : Q.toFun = (P.rebase l₀).term l₀) {o : P.Signs univ} (ho : o.IsInvariant) :
    ∃ o' : (Q.family Unit).Signs univ, o'.IsInvariant ∧
      IsSignsFor (P := P.still l₀) hQ (o.comp (contDiff_const (c := l₀))) o' :=
  let ⟨o', ho', h⟩ := (isImage_family (P := P.still l₀) hQ).exists_signs_carry
    (ho.comp (contDiff_const (c := l₀)))
  ⟨o', ho', fun l A _ => h l A⟩

omit [FiniteDimensional ℝ Λ] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Where the metric is that of the frames. -/
private theorem still_problem_eq (hl : ∀ x, (P.metric l₀).toFun x = 1) {Q : Perturbation F}
    (hQ : Q.toFun = P.term l₀) : ((P.still l₀).problem fun _ _ => ()) = Q.problem :=
  congrArg₂ (fun m t => Problem.mk m t fun _ _ => ())
    (funext fun _ => MetricFrame.Stretch.ext (funext hl))
    (funext fun l => hQ.symm.trans (Q.family_term l).symm)

omit [CompactSpace M] in
/-- Orientations for another name of the equation. -/
private theorem exists_signs_of_problem_eq {P : Family F Unit} {Q : Perturbation F}
    (h : (P.problem fun _ _ => ()) = Q.problem) {o : P.Signs univ} (ho : o.IsInvariant) :
    ∃ o' : (Q.family Unit).Signs univ, o'.IsInvariant ∧ ∀ {k} (Ω : SectionForm M FormSpace k),
      Q.problem.integral univ o'.sgn (Ω.onPairs Unit) =
        (P.problem fun _ _ => ()).integral univ o.sgn (Ω.onPairs Unit) := by
  suffices h1 : ∀ (R : Problem F.theory Unit Unit) [R.IsInvariant univ],
      (P.problem fun _ _ => ()) = R → ∃ o' : R.Signs {z | z.2 ∈ univ},
        (∀ (g : F.boundedGaugeGroup)
            (z z' : T.FieldSpace {z : Unit × (M → FormSpace) | z.2 ∈ univ}),
          F.theory.IsField z.1.2 →
          z'.1 = (z.1.1, F.gaugeTransform (fun x => (g.1.1 x)⁻¹) z.1.2) →
          ∀ {p q : ℕ} {L : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
            Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)},
          corner L = R.fieldOperator z.1 → L.IsInvertible →
            o'.sign z' (carried (QuaternionBundle.conjugateJets g)
              (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv L) = o'.sign z L) ∧
          ∀ {k} (Ω : SectionForm M FormSpace k), R.integral univ o'.sgn (Ω.onPairs Unit) =
            (P.problem fun _ _ => ()).integral univ o.sgn (Ω.onPairs Unit) from h1 _ h
  rintro _ _ rfl
  exact ⟨o, ho, fun _ => rfl⟩

/-- Regular solutions for another name of the equation. -/
private theorem IsRegularFamily.isRegularPoint {P : Family F Unit} (h : P.IsRegularFamily)
    {Q : Perturbation F} (hQ : (P.problem fun _ _ => ()) = Q.problem) {A : M → FormSpace}
    (hA : F.IsSolution Q.toFun A) : Q.IsRegularPoint 4 A := by
  have h1 := Perturbation.isSolution_problem_iff.2 hA
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  have h2 : Q.problem.IsLinearization ((), A) _ := isLinearization_of_isSolution hC h1
  obtain ⟨h3, h4⟩ := (h.exists_hasGap_and_surjective A (hQ ▸ h1)).2 _ (hQ ▸ h2)
  obtain ⟨h5, h6⟩ := isFredholm_of_surjective h3 (.of_finrank_pos (four_pos.trans_eq h4.symm))
  exact ⟨_, h2, h5, h6.trans (congrArg Nat.cast h4), h3⟩

end Family

section Path

variable [ConnectedSpace M] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family F Λ} (hP : P.fixedTerm.IsSmoothTerm)
  (hP' : ∀ m, (P.localTerm m).IsSmoothTerm) {c : ℝ → Λ} {hc : ContDiff ℝ ∞ c} {l₀ l₁ : Λ}
  (h0 : ∀ t < 1 / 4, c t = l₀) (h1 : ∀ t > 3 / 4, c t = l₁)
  (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ A, ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) →
    (∃ C, F.HasGap A C) ∧ ∀ L, ((P.comp hc).problem fun _ _ => ()).IsLinearization (t, A) L →
      Surjective L ∧ finrank ℝ L.ker = 4 + 1) (hp : ∀ t ∈ Icc (0 : ℝ) 1, P.IsProperAt (c t))
  {β β₀ β₁ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β)
  (hβ₀ : IsClosedBivector (T.stretch (P.metric l₀)) β₀)
  (hβ₁ : IsClosedBivector (T.stretch (P.metric l₁)) β₁)
  (hββ₀ : (P.metric l₀).AreHomologous β β₀) (hββ₁ : (P.metric l₁).AreHomologous β β₁)
  {Q₀ : Perturbation (F.stretch (P.metric l₀))} (hQ₀ : Q₀.toFun = (P.rebase l₀).term l₀)
  {Q₁ : Perturbation (F.stretch (P.metric l₁))} (hQ₁ : Q₁.toFun = (P.rebase l₁).term l₁)
  {p q : ℝ} (h : Q₀.HasNumbers β₀ p q)
include hP hP' h0 h1 hreg hp hβ hβ₀ hββ₀ hQ₀ h

/-- The numbers at the end of the path, in the frames of its beginning. -/
private theorem Family.exists_signs_of_path : (P.still l₁).IsRegularFamily ∧
    ∃ o : P.Signs univ, o.IsInvariant ∧
      -(1 / (2 * π ^ 2)) * ((P.still l₁).problem fun _ _ => ()).integral univ
        (o.comp (contDiff_const (c := l₁))).sgn (F.pointClassForm.onPairs Unit) =
          p * T.volume.real univ ∧
      (1 / (4 * π ^ 2)) ^ 2 * ((P.still l₁).problem fun _ _ => ()).integral univ
        (o.comp (contDiff_const (c := l₁))).sgn
          (((F.surfaceForm β).wedge (F.surfaceForm β)).onPairs Unit) = q := by
  obtain ⟨o₀', ho₀', hp₀, hq₀⟩ := h.exists_signs
  obtain ⟨o, ho, ht₀⟩ := exists_isSignsFor hQ₀ ho₀'
  have hr₀ := isRegularFamily_still (t := 0) hP hP' isOpen_Iio h0 (by norm_num)
    (hreg 0 (by simp)) (hp 0 (by simp))
  have hI {Ω : SectionForm M FormSpace 4} (hΩ : F.IsBasic F.irreducibles Ω)
      (hΩ' : F.forms.IsExtDeriv F.irreducibles Ω 0) :=
    integral_eq_of_path ho (fun _ _ => mem_univ _) hP hP' h0 h1 four_ne_zero hreg hp
      (𝒟 := F.irreducibles) (fun t ht A hA =>
        ⟨hA.isField.1, (hreg t ht A hA).1.choose_spec.isIrreducible⟩) hΩ hΩ'
  refine ⟨isRegularFamily_still (t := 1) hP hP' isOpen_Ioi h1 (by norm_num) (hreg 1 (by simp))
    (hp 1 (by simp)), o, ho, ?_, ?_⟩
  · have h2 := integral_pointClassForm_eq (P := P.still l₀) hQ₀ hr₀
      (ho.comp (contDiff_const (c := l₀))) ht₀
    rw [hI QuaternionBundle.isBasic_pointClassForm QuaternionBundle.isExtDeriv_pointClassForm] at h2
    exact eq_mul_of_inv_mul_eq measureReal_univ_pos.ne' measureReal_univ_pos.ne' h2.symm hp₀
  · have h2 := integral_wedge_surfaceForm_eq (P := P.still l₀) hQ₀ hr₀
      (ho.comp (contDiff_const (c := l₀))) ht₀ hβ hβ₀ hββ₀
    have h3 := QuaternionBundle.isBasic_surfaceForm (F := F) hβ
    have h4 := hI (h3.wedge h3) (isExtDeriv_wedge_surfaceForm hβ)
    exact (congrArg (_ * ·) (h4.symm.trans h2.symm)).trans hq₀

include hβ₁ hββ₁ hQ₁ in
/-- **The numbers along a path** of metrics and perturbations are the same, if all solutions along
the path are irreducible and regular, where the time is a further parameter, and if sequences of
solutions have limits. -/
theorem Perturbation.HasNumbers.of_path : Q₁.HasNumbers β₁ p q := by
  obtain ⟨hr, o, ho, h2, h3⟩ :=
    Family.exists_signs_of_path hP hP' h0 h1 hreg hp hβ hβ₀ hββ₀ hQ₀ h
  obtain ⟨o', ho', ht⟩ := Family.exists_isSignsFor_of_isInvariant hQ₁ ho
  refine ⟨fun hA => Family.isRegularPoint (P := P.still l₁) hQ₁ hr hA, o', ho', ?_, ?_⟩
  · exact eq_mul_of_inv_mul_eq measureReal_univ_pos.ne' measureReal_univ_pos.ne'
      (Family.integral_pointClassForm_eq (P := P.still l₁) hQ₁ hr
        (ho.comp (contDiff_const (c := l₁))) ht) h2
  · exact (congrArg (_ * ·) (Family.integral_wedge_surfaceForm_eq (P := P.still l₁) hQ₁ hr
      (ho.comp (contDiff_const (c := l₁))) ht hβ hβ₁ hββ₁)).trans h3

/-- The numbers along a path which ends at the metric of the frames. -/
theorem Perturbation.HasNumbers.of_path_of_eq_one (hl : ∀ x, (P.metric l₁).toFun x = 1)
    {Q : Perturbation F} (hQ : Q.toFun = P.term l₁) : Q.HasNumbers β p q := by
  obtain ⟨hr, o, ho, h2, h3⟩ :=
    Family.exists_signs_of_path hP hP' h0 h1 hreg hp hβ hβ₀ hββ₀ hQ₀ h
  have h4 := Family.still_problem_eq hl hQ
  obtain ⟨o', ho', h5⟩ := Family.exists_signs_of_problem_eq h4 (ho.comp (contDiff_const (c := l₁)))
  exact ⟨fun hA => hr.isRegularPoint h4 hA, o', ho', (congrArg (_ * ·) (h5 _)).trans h2,
    (congrArg (_ * ·) (h5 _)).trans h3⟩

end Path

end FurtherProofs.InstantonKnot
