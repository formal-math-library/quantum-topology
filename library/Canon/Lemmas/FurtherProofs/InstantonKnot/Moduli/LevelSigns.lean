/-
Signs of the solutions on a level of a function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrivialSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FunctionForm

/-!
# Signs on a level of a function

The solutions with given limits are curves if they have the dimension one.  On a level of a function
there are isolated solutions, and the function increases or decreases along the curves there.  This
gives the signs of these solutions.

## Main definitions

* `FurtherProofs.InstantonKnot.oneCoordinate`: one coordinate as a real condition.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.fderiv_ofFunction`: the derivative of a
  function along a family.
* `FurtherProofs.InstantonKnot.Perturbation.IsRegularPoint.sgn_level_eq`: the signs.
-/

open scoped Manifold ContDiff NNReal Quaternion Topology RealInnerProductSpace
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP in
/-- **Signs with conditions in spaces of dimension zero.** -/
theorem Orientation.signOf_eq_of_subsingleton {E F Λ Z Φ Φ' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [Subsingleton Λ]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ] [NormedAddCommGroup Φ']
    [NormedSpace ℝ Φ'] [Subsingleton Φ'] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}
    (o : Orientation D) {z : Z} {A : Λ × E →L[ℝ] F × Φ} {L : Λ × E →L[ℝ] F × Φ'}
    (hz : .fst ℝ F _ ∘L A ∘L .inr ℝ Λ E = D z) (hA : A.IsInvertible)
    (h : ∀ x, (L x).1 = (A x).1) : |o.signOf z A| = 1 ∧ o.signOf z L = o.signOf z A := by
  let f : Φ ≃L[ℝ] Φ' := .ofFinrankEq (by simp only [finrank_zero_of_subsingleton])
  have h1 := o.signOf_comp_equiv hz hA (.refl ℝ Λ) f
  rw [basisSign_of_subsingleton, basisSign_of_subsingleton, one_mul, one_mul] at h1
  constructor
  · rcases o.sign_eq_one_or (z := z) ((corner_bordered A).trans hz) (isInvertible_bordered hA)
      with h | h
    · exact (congrArg _ h).trans abs_one
    · exact (congrArg _ h).trans (by simp)
  · refine Eq.trans (congrArg _ (ContinuousLinearMap.ext fun y => ?_)) h1
    exact Prod.ext (h y) (Subsingleton.elim _ _)

section Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- A neighbourhood of a connection contains it. -/
theorem QuaternionBundle.IsNeighbourhood.mem [FiniteDimensional ℝ E] {F : QuaternionBundle T}
    {𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F.IsNeighbourhood 𝒟 A) (hA : F.IsConnection A) : A ∈ 𝒟 := by
  obtain ⟨K, -, m, δ, -, h⟩ := h
  refine h _ hA fun x _ => ?_
  rw [sub_self, MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)]
  exact zero_le

/-- The derivative of a function along a smooth family. -/
theorem MetricBundle.IsExtDeriv.fderiv_ofFunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {𝒟 : Set (M → V)} {f : (M → V) → ℝ}
    {f' : SectionForm M V 1} (hf : F.IsExtDeriv 𝒟 (.ofFunction f) f')
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → M → V} (hU : IsOpen U) (hB : F.IsSmoothFamily U B) (hB' : MapsTo B U 𝒟) :
    ContDiffOn ℝ ∞ (fun p => f (B p)) U ∧
      ∀ p ∈ U, ∀ v, fderiv ℝ (fun q => f (B q)) p v = f' (B p) fun _ => variation B p v := by
  refine ⟨(ContinuousAlternatingMap.apply ℝ P ℝ (0 : Fin 0 → P)).contDiff.comp_contDiffOn
      (hf.contDiffOn hU hB hB'), fun p hp v => ?_⟩
  have h1 := DFunLike.congr_fun (hf.extDeriv_eq hU hB hB' p hp) fun _ => v
  rw [show (SectionForm.ofFunction f).pullback B = fun p =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ P (Fin 0) (f (B p)) from rfl,
    extDeriv_constOfIsEmpty] at h1
  exact h1

end Function

/-- One coordinate as a real condition. -/
def oneCoordinate : (Unit × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin 1)) Unit).trans
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ))

theorem oneCoordinate_apply (v : Unit × EuclideanSpace ℝ (Fin 1)) : oneCoordinate v = v.2 0 := rfl

open PropertyP in
/-- **The sign of one real condition** in place of the coordinate `1` of the kernel vector `b`. -/
theorem Orientation.signOf_eq_of_coordinate {E F Λ Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [TopologicalSpace Z]
    {D : Z → E →L[ℝ] F} (o : Orientation D) {z : Z}
    {A : Λ × E →L[ℝ] F × (Unit × EuclideanSpace ℝ (Fin 1))} {L : Λ × E →L[ℝ] F × ℝ}
    (hz : .fst ℝ F _ ∘L A ∘L .inr ℝ Λ E = D z) (hA : A.IsInvertible) (hL : L.IsInvertible)
    (h : ∀ x, (L x).1 = (A x).1) {b : Λ × E} (hb : A b = (0, ((), EuclideanSpace.single 0 1))) :
    o.signOf z L = basisSign oneCoordinate * (SignType.sign (L b).2 * o.signOf z A) := by
  have h1 := o.signOf_comp_equiv hz hA (.refl ℝ Λ) oneCoordinate
  rw [basisSign_refl, one_mul] at h1
  set A' : Λ × E →L[ℝ] F × ℝ := (ContinuousLinearMap.id ℝ F).prodMap
    (oneCoordinate : Unit × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ∘L A ∘L
      (ContinuousLinearEquiv.refl ℝ Λ : Λ →L[ℝ] Λ).prodMap (.id ℝ E)
  have h2 (x : Λ × E) : A' x = ((A x).1, oneCoordinate (A x).2) := rfl
  have hA' : A'.IsInvertible := by
    obtain ⟨e, rfl⟩ := hA
    exact ⟨e.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr oneCoordinate), rfl⟩
  have h3 : .fst ℝ F ℝ ∘L A' ∘L .inr ℝ Λ E = D z := hz
  rw [o.signOf_eq_mul_relSign h3 hA' hL h, h1]
  have h4 : L = A' + (.snd ℝ F ℝ ∘L (L - A')).smulRight (0, 1) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
    · simp [h, h2]
    · simp
  have h5 : A' b = (0, 1) := by
    rw [h2, hb, oneCoordinate_apply]
    simp
  have h6 : relSign A' L = SignType.sign (L b).2 := by
    have h6 := relSign_add_smulRight hA' (h4 ▸ hL)
    rw [← h4, ← h5, hA'.inverse_apply_self] at h6
    rw [h6]
    congr 2
    simp [h5]
  rw [h6]
  ring

namespace Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The derivative of a condition in the direction of the tangent vector. -/
private theorem snd_linearization_frameAt {f : (M → FormSpace) → ℝ} {f' : SectionForm M FormSpace 1}
    {c : ℝ} {𝒟 : Set (M → FormSpace)} (hA : F.theory.IsField A)
    (hf : F.forms.IsExtDeriv 𝒟 (.ofFunction f) f') (h𝒟 : F.IsNeighbourhood 𝒟 A)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × ℝ}
    (hL : ((P.family Unit).problem fun _ A => f A - c).IsLinearization ((), A) L)
    (y : Unit × F.imaginaryForms.smoothSections) :
    (L ((), F.imaginaryForms.smoothJet y.2)).2 = f' A fun _ => (Problem.direction y).2 := by
  have h1 := (hL () _ _ (MetricBundle.isJet_smoothJet y.2)).2
  let w : M → FormSpace := (Problem.direction y).2
  have hw : F.IsConnection w :=
    QuaternionBundle.isConnection_toForm (MetricBundle.isJet_smoothJet y.2).isSmooth
  let B (s : ℝ) : M → FormSpace := A + s • w
  have hB : F.forms.IsSmoothFamily univ B :=
    hA.1.1.isSmoothFamily.add (.smul (φ := id) contDiffOn_id hw.1.isSmoothFamily)
  have hB0 : B 0 = A := by simp [B]
  obtain ⟨K, hK, m, δ, hδ, h𝒟⟩ := h𝒟
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), B s ∈ 𝒟 := by
    filter_upwards [hB.isSmoothLimit isOpen_univ (mem_univ 0) K hK m δ hδ] with s hs
    exact h𝒟 _ (hA.1.add (hw.smul contMDiff_const)) (hB0 ▸ hs)
  obtain ⟨U, hU, hUo, h0⟩ := _root_.eventually_nhds_iff.1 h2
  obtain ⟨h3, h4⟩ := hf.fderiv_ofFunction hUo (hB.mono (subset_univ U)) hU
  have h5 := ((h3.contDiffAt (hUo.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt.hasDerivAt
  have h6 : InstantonKnot.variation B 0 1 = w := funext fun x => by
    have h6 : HasDerivAt (fun s : ℝ => B s x) ((1 : ℝ) • w x) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (w x)).const_add (A x)
    exact (h6.hasFDerivAt.fderiv ▸ by simp : fderiv ℝ (fun s => B s x) 0 1 = w x)
  rw [h4 0 h0, h6, hB0] at h5
  exact h1.unique (h5.sub_const c)

/-- **The sign of a solution on a level** of a function on a curve of solutions is that of the
derivative of the function. -/
theorem IsRegularPoint.sgn_level_eq (h : P.IsRegularPoint 1 A) (hA : F.theory.IsField A) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {f : (M → FormSpace) → ℝ} {f' : SectionForm M FormSpace 1}
    {c : ℝ} {𝒟 : Set (M → FormSpace)} (hf : F.forms.IsExtDeriv 𝒟 (.ofFunction f) f')
    (h𝒟 : F.IsNeighbourhood 𝒟 A)
    {L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × ℝ}
    (hL : ((P.family Unit).problem fun _ A => f A - c).IsLinearization ((), A) L)
    (hi : L.IsInvertible) {S : Set (M → FormSpace)} (o : (P.family Unit).Signs S) (hS : A ∈ S) :
    P.problem.value o.sgn (f'.onPairs Unit) ((), A) ≠ 0 ∧ o.sgn ((), A) L =
      basisSign oneCoordinate *
        SignType.sign (P.problem.value o.sgn (f'.onPairs Unit) ((), A)) := by
  obtain ⟨L₀, hL₀, hF, hi₀, hs₀⟩ := id h
  have hL' : P.problem.IsLinearization ((), A)
      ((ContinuousLinearMap.id ℝ _).prodMap (0 : ℝ →L[ℝ] Unit) ∘L L) := fun l J w hJ =>
    ⟨(hL l J w hJ).1, hasDerivAt_const 0 ()⟩
  have hLL₀ (x) : (L x).1 = (L₀ x).1 := congrArg (fun L => (L x).1) (hL'.eq hL₀)
  let b : Unit × F.imaginaryForms.smoothSections := P.problem.frameAt ((), A) 1 0
  have hb : P.problem.framedLinearization ((), A) 1 ((), F.imaginaryForms.smoothJet b.2) =
      (0, ((), EuclideanSpace.single 0 1)) := by
    rw [framedLinearization_apply]
    refine Prod.ext ?_ (Prod.ext rfl (PiLp.ext fun i => ?_))
    · have h1 := Submodule.span_le.1 (h.isFrameAt hA hC).span_eq.le (mem_range_self 0)
      have h2 : P.problem.linearization ((), A) ((), F.imaginaryForms.smoothJet b.2) = 0 := h1
      exact congrArg (fun p : Lp (ImaginaryForm 4) 2 T.volume × Unit => p.1) h2
    · obtain rfl := Subsingleton.elim i 0
      exact ((orthonormal_iff_ite.1 (h.orthonormal hA hC) 0 0).trans (if_pos rfl)).trans (by simp)
  have hz : .fst ℝ _ _ ∘L P.problem.framedLinearization ((), A) 1 ∘L
      .inr ℝ Unit F.imaginaryForms.jets = P.problem.fieldOperator ((), A) := by
    rw [hL₀.fieldOperator_eq hA, ← hL₀.linearization_eq]
    rfl
  have h1 := Orientation.signOf_eq_of_coordinate o (z := (⟨((), A), hS⟩ : T.FieldSpace _)) hz
    (h.isInvertible hA hC) hi (fun x => (hLL₀ x).trans (by rw [← hL₀.linearization_eq]; rfl)) hb
  have h2 : (L ((), F.imaginaryForms.smoothJet b.2)).2 = f' A fun _ => (Problem.direction b).2 :=
    snd_linearization_frameAt hA hf h𝒟 hL b
  have h3 {Ψ : Type} [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]
      (L : Unit × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Ψ) :
      o.sgn ((), A) L = o.signOf (⟨((), A), hS⟩ : T.FieldSpace _) L := dif_pos hS
  have h4 := o.sign_eq_one_or (z := (⟨((), A), hS⟩ : T.FieldSpace _))
    ((corner_bordered (P.problem.framedLinearization ((), A) 1)).trans hz)
    (isInvertible_bordered (h.isInvertible hA hC))
  have h5 : P.problem.value o.sgn (f'.onPairs Unit) ((), A) =
    o.signOf (⟨((), A), hS⟩ : T.FieldSpace _) (P.problem.framedLinearization ((), A) 1) *
      f' A fun _ => (Problem.direction b).2 := by
    rw [← h3]
    exact congrArg (_ * ·) (congrArg (f' A) (funext fun i => by rw [Subsingleton.elim i 0]; rfl))
  have h7 : f' A (fun _ => (Problem.direction b).2) ≠ 0 := fun h7 => by
    have h8 : L ((), F.imaginaryForms.smoothJet b.2) = 0 := by
      refine Prod.ext ((hLL₀ _).trans ?_) (h2.trans h7)
      rw [← hL₀.linearization_eq]
      exact congrArg Prod.fst hb
    obtain ⟨e, rfl⟩ := hi
    rw [e.map_eq_zero_iff.1 h8, map_zero] at hb
    simpa using congrArg (fun p => p.2.2 0) hb
  refine ⟨?_, (h3 L).trans (h1.trans ?_)⟩
  · rw [h5]
    refine mul_ne_zero (Int.cast_ne_zero.2 ?_) h7
    rcases h4 with h4 | h4 <;> exact h4.trans_ne (by norm_num)
  refine congrArg (basisSign oneCoordinate * ·) ((congrArg (fun r : ℝ =>
    (SignType.sign r : ℤ) * o.signOf (⟨((), A), hS⟩ : T.FieldSpace _)
      (P.problem.framedLinearization ((), A) 1)) h2).trans ?_)
  rw [h5]
  have h6 (s : ℤ) (r : ℝ) (hs : s = 1 ∨ s = -1) :
      (SignType.sign r : ℤ) * s = SignType.sign (s * r) := by
    rcases hs with rfl | rfl <;> simp [Left.sign_neg]
  exact h6 _ _ h4

end Perturbation

end FurtherProofs.InstantonKnot
