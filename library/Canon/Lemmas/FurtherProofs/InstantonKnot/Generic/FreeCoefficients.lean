/-
Finitely many perturbations which make the equations on a closed four-manifold regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.NoEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SolutionFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.CompactOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.NearLinearization
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.FiniteOrthogonal

/-!
# Perturbations with free coefficients

Let a set of perturbations detect the obstructions at all solutions of the equations of a family on
a closed four-manifold, for the parameters in a compact set.  Then finitely many of them do.  If
their coefficients are further parameters, then all solutions for small coefficients are regular.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.withCoefficients`: further perturbations, whose coefficients
  are further parameters.
* `FurtherProofs.InstantonKnot.Family.IsDetectedAt P 𝓠 l A`: the perturbations in `𝓠` detect the
  obstruction at the solution `A` for the parameter `l`.
* `FurtherProofs.InstantonKnot.Family.IsProperAt P l`: solutions for parameters which tend to `l`
  have limits.

## Main results

* `FurtherProofs.InstantonKnot.Family.surjective_iff_isDetectedAt`: the linearised equation with
  free coefficients.
* `FurtherProofs.InstantonKnot.Family.exists_withCoefficients_surjective`: **finitely many
  perturbations**.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Operators

/-- Neighbourhoods of operators contain balls. -/
private theorem exists_norm_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L₀ : X →L[ℝ] Y} {p : (X →L[ℝ] Y) → Prop}
    (h : ∀ᶠ L in 𝓝 L₀, p L) : ∃ ε > 0, ∀ L, ‖L - L₀‖ ≤ ε → p L := by
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  exact ⟨ε, hε, fun L hL => h (mem_closedBall_iff_norm.2 hL)⟩

variable {Λ X Y Y' ι : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [InnerProductSpace ℝ Y']

/-- Finitely many vectors detect the obstruction of a Fredholm operator. -/
private theorem exists_finset_forall_inner {L : X →L[ℝ] Y × Unit} (hL : L.IsFredholm)
    (i : Y ≃L[ℝ] Y') (f : ι → Y')
    (h : ∀ p, (∀ y, ⟪p, i (L y).1⟫ = 0) → (∀ j, ⟪p, f j⟫ = 0) → p = 0) : ∃ s : Finset ι,
      ∀ p, (∀ y, ⟪p, i (L y).1⟫ = 0) → (∀ j ∈ s, ⟪p, f j⟫ = 0) → p = 0 := by
  let e := (ContinuousLinearEquiv.prodUnique ℝ Y Unit).trans i
  let S : X →L[ℝ] Y' := e ∘L L
  have hS : S.IsFredholm := (FloerAnalysis.isFredholm_equiv_comp hL (.refl ℝ X) e).1
  have h1 (p) : p ∈ S.rangeᗮ ↔ ∀ y, ⟪p, i (L y).1⟫ = 0 :=
    (Submodule.mem_orthogonal' _ p).trans forall_mem_range
  have := PropertyP.finiteDimensional_orthogonal_range hS
  obtain ⟨s, -, hs⟩ := PropertyP.exists_finset_forall_inner_eq_zero (S := univ) (f := f) _
    fun p hp hf => h p ((h1 p).1 hp) fun j => hf j trivial
  exact ⟨s, fun p hp => hs p ((h1 p).2 hp)⟩

/-- An operator with further parameters is onto if only zero is orthogonal to its values. -/
private theorem surjective_iff_forall_inner [CompleteSpace Y'] [Fintype ι] [DecidableEq ι]
    {L : (Λ × (ι → ℝ)) × X →L[ℝ] Y × Unit} (hL : L.IsFredholm) (i : Y ≃L[ℝ] Y') :
    Surjective L ↔ ∀ p, (∀ y : Λ × X, ⟪p, i (L ((y.1, 0), y.2)).1⟫ = 0) →
      (∀ j, ⟪p, i (L ((0, Pi.single j 1), 0)).1⟫ = 0) → p = 0 := by
  let e := (ContinuousLinearEquiv.prodUnique ℝ Y Unit).trans i
  refine ⟨fun h p hp hp' => ?_, fun h => ?_⟩
  · have h1 : innerₛₗ ℝ p ∘ₗ (e : Y × Unit →L[ℝ] Y').toLinearMap ∘ₗ L.toLinearMap = 0 :=
      LinearMap.prod_ext (LinearMap.prod_ext (LinearMap.ext fun l => hp (l, 0))
        (LinearMap.pi_ext' fun j => LinearMap.ext_ring (hp' j))) (LinearMap.ext fun K => hp (0, K))
    obtain ⟨y, hy⟩ := h (e.symm p)
    have h2 : ⟪p, e (L y)⟫ = 0 := LinearMap.congr_fun h1 y
    rwa [hy, e.apply_symm_apply, inner_self_eq_zero] at h2
  · exact (EquivLike.comp_surjective L e).1 (PropertyP.surjective_of_forall_inner_eq_zero
      (FloerAnalysis.isFredholm_equiv_comp hL (.refl ℝ _) e).1 (fun y => ⟨y, rfl⟩) fun p hp =>
        h p (fun y => hp _) fun j => hp _)

end Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace Family

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ}
  {A : M → FormSpace} {𝓠 𝓠' : Set (Perturbation F)}

/-- Near each point the metric does not change with the parameter, or the perturbation vanishes. -/
def IsSeparatedFrom (P : Family F Λ) (Q : Perturbation F) : Prop :=
  ∀ l x, (∀ᶠ z in 𝓝 (l, x), (P.metric z.1).toFun z.2 = (P.metric l).toFun z.2) ∨
    ∀ᶠ y in 𝓝 x, y ∉ Q.support

/-- Only zero is orthogonal to the values of the linearised equation at the connection `A`, for the
parameter `l`, and to the perturbations in `𝓠`. -/
def IsDetectedAt (P : Family F Λ) (𝓠 : Set (Perturbation F)) (l : Λ) (A : M → FormSpace) : Prop :=
  ∀ L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit,
    (P.problem fun _ _ => ()).IsLinearization (l, A) L →
      ∀ p : Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume,
        (∀ y, ∫ x, ⟪p x, (L y).1 x⟫ ∂(T.stretch (P.metric l)).volume = 0) →
          (∀ Q ∈ 𝓠, ∫ x, ⟪toForm (p x), Q.toFun A x⟫ ∂(T.stretch (P.metric l)).volume = 0) → p = 0

theorem IsDetectedAt.mono (h : P.IsDetectedAt 𝓠 l A) (h' : 𝓠 ⊆ 𝓠') : P.IsDetectedAt 𝓠' l A :=
  fun L hL p hp hQ => h L hL p hp fun Q hQ' => hQ Q (h' hQ')

/-- Sequences of solutions whose parameters converge to `l` have convergent subsequences, up to
gauge transformations. -/
def IsProperAt (P : Family F Λ) (l : Λ) : Prop :=
  ∀ z : ℕ → Λ × (M → FormSpace), (∀ n, (P.problem fun _ _ => ()).IsSolution (z n)) →
    Tendsto (fun n => (z n).1) atTop (𝓝 l) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B,
      (P.problem fun _ _ => ()).IsSolution (l, B) ∧ ∀ δ > 0, ∀ᶠ n in atTop, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (z (φ n)).2) B δ

variable [CompactSpace M] {ι : Type} [Fintype ι] {R : ι → Perturbation F}

/-- The family with the further perturbations `R i`, whose coefficients are further parameters. -/
def withCoefficients (P : Family F Λ) (hR : ∀ i, P.IsSeparatedFrom (R i)) :
    Family F (Λ × (ι → ℝ)) where
  metric l := P.metric l.1
  isSmoothFamily_metric := P.isSmoothFamily_metric.comp contDiff_fst
  core := univ
  isCompact_core := isCompact_univ
  metric_eq_one _ _ hx := (hx (mem_univ _)).elim
  fixedTerm := P.fixedTerm
  Index := P.Index ⊕ ι
  localTerm := Sum.elim P.localTerm R
  hasCompactDomain _ := ⟨univ, isCompact_univ, fun f h hfh => by rw [(eqOn_univ f h).1 hfh]⟩
  support_subset _ := subset_univ _
  coefficient := Sum.elim (fun m l => P.coefficient m l.1) fun i l => l.2 i
  contDiff_coefficient := Sum.rec (fun m => (P.contDiff_coefficient m).comp contDiff_fst)
    fun i => (contDiff_apply ℝ ℝ i).comp contDiff_snd
  isSeparated l x := by
    have h1 : Tendsto (fun z : (Λ × (ι → ℝ)) × M => (z.1.1, z.2)) (𝓝 (l, x)) (𝓝 (l.1, x)) :=
      Continuous.tendsto (by fun_prop) (l, x)
    by_cases h : ∀ᶠ z in 𝓝 (l.1, x), (P.metric z.1).toFun z.2 = (P.metric l.1).toFun z.2
    · exact .inl (h1.eventually h)
    · have h2 : ∀ᶠ y in 𝓝 x, ∀ i, y ∉ (R i).support :=
        eventually_all.2 fun i => (hR i l.1 x).resolve_left h
      refine .inr ?_
      filter_upwards [h1.eventually ((P.isSeparated l.1 x).resolve_left h),
        (continuous_snd.tendsto (l, x)).eventually h2] with z h3 h4
      exact ⟨h3.1, Sum.rec h3.2 fun i => .inr (h4 i)⟩

section Coefficients

variable (hR : ∀ i, P.IsSeparatedFrom (R i))

theorem withCoefficients_term (l : Λ × (ι → ℝ)) (A : M → FormSpace) :
    (P.withCoefficients hR).term l A = P.term l.1 A + ∑ i, l.2 i • (R i).toFun A := by
  funext x
  have h := Fintype.sum_sum_type fun m : P.Index ⊕ ι => (Sum.elim
    (fun m l => P.coefficient m l.1) fun i l => l.2 i : P.Index ⊕ ι → Λ × (ι → ℝ) → ℝ) m l •
      (Sum.elim P.localTerm R m).toFun A x
  rw [Pi.add_apply, Finset.sum_apply]
  exact (congrArg (P.fixedTerm.toFun A x + ·) h).trans (add_assoc _ _ _).symm

/-- The family for the coefficients zero. -/
theorem withCoefficients_comp : ((P.withCoefficients hR).problem fun _ _ => ()).comp
    (fun l => (l, 0)) = P.problem fun _ _ => () := by
  have h : (fun l => (P.withCoefficients hR).term (l, 0)) = P.term := by
    funext l A
    simp [withCoefficients_term]
  exact congrArg (fun q => (⟨P.metric, q, fun _ _ => ()⟩ : Problem F.theory Λ Unit)) h

theorem isSolution_withCoefficients_iff :
    ((P.withCoefficients hR).problem fun _ _ => ()).IsSolution ((l, 0), A) ↔
      (P.problem fun _ _ => ()).IsSolution (l, A) := by
  rw [← withCoefficients_comp hR]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

variable {hR}

theorem IsProperAt.of_withCoefficients (h : (P.withCoefficients hR).IsProperAt (l, 0)) :
    P.IsProperAt l := by
  intro z hz hl
  obtain ⟨φ, hφ, B, hB, hlim⟩ := h (fun n => (((z n).1, 0), (z n).2))
    (fun n => (isSolution_withCoefficients_iff hR).2 (hz n)) (hl.prodMk_nhds tendsto_const_nhds)
  exact ⟨φ, hφ, B, (isSolution_withCoefficients_iff hR).1 hB, hlim⟩

variable
  {L : (Λ × (ι → ℝ)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
  (hL : ((P.withCoefficients hR).problem fun _ _ => ()).IsLinearization ((l, 0), A) L)
include hL

/-- The linearised equation for fixed coefficients. -/
private theorem isLinearization_of_withCoefficients :
    (P.problem fun _ _ => ()).IsLinearization (l, A)
      (L ∘L (ContinuousLinearMap.inl ℝ Λ (ι → ℝ)).prodMap (.id ℝ F.imaginaryForms.jets)) := by
  have h := hL.comp (f := fun l => (l, 0)) (π := .inl ℝ Λ (ι → ℝ)) fun m =>
    Prod.ext rfl (add_zero _).symm
  rwa [withCoefficients_comp] at h

/-- The linearised equation in the directions of the coefficients. -/
private theorem represents_withCoefficients [DecidableEq ι] (i : ι) :
    Represents (L ((0, Pi.single i 1), 0)).1 ((R i).toFun A) := by
  have h1 := (hL (0, Pi.single i 1) 0 0 .zero).1
  have h0 : (fun x => F.theory.inclusion ((0 : M → ImaginaryForm 4) x)) = 0 :=
    funext fun x => map_zero _
  rw [h0] at h1
  refine h1.mono fun x hx => hx.unique ?_
  have h3 (s : ℝ) : ((P.withCoefficients hR).problem fun _ _ => ()).sliceEquation ((l, 0), A)
      (s • ((0, Pi.single i 1), 0)) x = (P.problem fun _ _ => ()).sliceEquation (l, A) 0 x +
        s • (R i).toFun A x := by
    have h4 : (((l, 0), A) + s • ((0, Pi.single i 1), 0) : (Λ × (ι → ℝ)) × (M → FormSpace)) =
        ((l, s • Pi.single i 1), A) := by simp
    have h5 : (P.withCoefficients hR).term (l, s • Pi.single i 1) A x =
        P.term l A x + s • (R i).toFun A x := by
      rw [withCoefficients_term, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [Problem.sliceEquation, h4, Problem.sliceEquation, add_zero, Prod.smul_snd, smul_zero]
    show _ + (P.withCoefficients hR).term (l, s • Pi.single i 1) A x + _ = _ + P.term l A x + _ + _
    rw [h5]
    exact (congrArg (· + _) (add_assoc _ _ _).symm).trans (add_right_comm _ _ _)
  simp only [h3]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((R i).toFun A x)).const_add
    ((P.problem fun _ _ => ()).sliceEquation (l, A) 0 x)

end Coefficients

variable [BoundarylessManifold I M] [T2Space M]

/-- The inner product for the metric of the parameter. -/
private theorem exists_equiv (hz : (P.problem fun _ _ => ()).IsSolution (l, A))
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (l, A) L) :
    ∃ i : Lp (ImaginaryForm 4) 2 T.volume ≃L[ℝ]
        Lp (ImaginaryForm 4) 2 (T.stretch (P.metric l)).volume,
      (∀ p y, ⟪p, i y⟫ = ∫ x, ⟪p x, y x⟫ ∂(T.stretch (P.metric l)).volume) ∧
        ∀ p y f, Represents y f →
          ⟪p, i y⟫ = ∫ x, ⟪toForm (p x), f x⟫ ∂(T.stretch (P.metric l)).volume := by
  obtain ⟨-, i, -, hi, -⟩ := exists_rebase hz hL
  refine ⟨i, fun p y => ?_, fun p y f hf => ?_⟩
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hi y] with x hx
    rw [hx]
  · have h : (T.stretch (P.metric l)).volume ≪ T.volume := by
      rw [MetricFrame.Stretch.volume_stretch]
      exact withDensity_absolutelyContinuous _ _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hi y, h.ae_le hf] with x hx h1
    rw [hx, ← toForm.inner_map_map, h1]

variable [FiniteDimensional ℝ Λ]

/-- The linearised problem at a solution. -/
private theorem exists_isLinearization_of_isSolution {z : Λ × (M → FormSpace)}
    (hz : (P.problem fun _ _ => ()).IsSolution z) :
    ∃ L, (P.problem fun _ _ => ()).IsLinearization z L := by
  obtain ⟨B, hB⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  exact exists_isLinearization (F.theory.isCondition_of_subsingleton fun _ _ => ()) hz.isField
    (F.imaginaryForms.isEmbedded hB)

/-- The linearised problem is a Fredholm operator. -/
private theorem isFredholm {z : Λ × (M → FormSpace)}
    (hz : (P.problem fun _ _ => ()).IsSolution z)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization z L) : L.IsFredholm :=
  isFredholm_linearization (W := F.noEnds) ⟨0, fun k => k.elim⟩ (fun k => k.elim)
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (x := fun k => k.elim)
      ⟨z.2, 0, hz.isField.1, .of_isNear (.refl T _), fun k => k.elim⟩ hz hL

/-- Finitely many perturbations suffice at one solution. -/
private theorem IsDetectedAt.exists_finite (h : P.IsDetectedAt 𝓠 l A)
    (h𝓠 : ∀ Q ∈ 𝓠, P.IsSeparatedFrom Q) (hz : (P.problem fun _ _ => ()).IsSolution (l, A)) :
    ∃ 𝓠' ⊆ 𝓠, 𝓠'.Finite ∧ P.IsDetectedAt 𝓠' l A := by
  obtain ⟨L, hL⟩ := exists_isLinearization_of_isSolution hz
  obtain ⟨i, hi, hi'⟩ := exists_equiv hz hL
  have h1 (Q : 𝓠) : ∃ q : Lp (ImaginaryForm 4) 2 T.volume, Represents q (Q.1.toFun A) := by
    have hR : ∀ _ : Unit, P.IsSeparatedFrom Q.1 := fun _ => h𝓠 _ Q.2
    obtain ⟨L', hL'⟩ :=
      exists_isLinearization_of_isSolution ((isSolution_withCoefficients_iff hR).2 hz)
    exact ⟨_, represents_withCoefficients hL' ()⟩
  choose q hq using h1
  obtain ⟨s, hs⟩ := exists_finset_forall_inner (isFredholm hz hL) i (fun Q => i (q Q))
    fun p hp hQ => h L hL p (fun y => (hi p _).symm.trans (hp y)) fun Q hQ' =>
      (hi' p _ _ (hq ⟨Q, hQ'⟩)).symm.trans (hQ ⟨Q, hQ'⟩)
  refine ⟨Subtype.val '' (s : Set 𝓠), by simp, s.finite_toSet.image _, fun L' hL' p hp hQ =>
    hs p (fun y => (hi p _).trans ?_) fun Q hQ' =>
      (hi' p _ _ (hq Q)).trans (hQ _ (mem_image_of_mem _ hQ'))⟩
  rw [hL.eq hL']
  exact hp y

/-- **The linearised equation with free coefficients** is onto if and only if the perturbations
detect the obstruction. -/
theorem surjective_iff_isDetectedAt {hR : ∀ i, P.IsSeparatedFrom (R i)}
    (hz : (P.problem fun _ _ => ()).IsSolution (l, A))
    {L : (Λ × (ι → ℝ)) × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : ((P.withCoefficients hR).problem fun _ _ => ()).IsLinearization ((l, 0), A) L) :
    Surjective L ↔ P.IsDetectedAt (range R) l A := by
  classical
  have hz' := (isSolution_withCoefficients_iff hR).2 hz
  obtain ⟨i, hi, hi'⟩ := exists_equiv hz' hL
  have h3 := isLinearization_of_withCoefficients hL
  rw [surjective_iff_forall_inner (isFredholm hz' hL) i]
  refine ⟨fun h L₀ hL₀ p hp hQ => h p (fun y => (hi p _).trans ?_) fun j =>
    (hi' p _ _ (represents_withCoefficients hL j)).trans (hQ _ (mem_range_self j)), fun h p hp hq =>
      h _ h3 p (fun y => (hi p _).symm.trans (hp y)) (forall_mem_range.2 fun j =>
        (hi' p _ _ (represents_withCoefficients hL j)).symm.trans (hq j))⟩
  have h4 := hp y
  rwa [hL₀.eq h3] at h4

section Orbits

variable {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K]

omit [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The linearised equation at transforms of a solution. -/
private theorem surjective_of_smul {z : (P.problem fun _ _ => ()).SolutionSpace K}
    (g : F.boundedGaugeGroup) (h : ∀ L,
      (P.problem fun _ _ => ()).IsLinearization ((g • z).parameter, (g • z).field) L → Surjective L)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L) : Surjective L := by
  intro y
  obtain ⟨x, hx⟩ := h _ (hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun _ _ => ())) z.isSolution.isField g)
      (Problem.conjugateValue Unit g.1 y)
  exact ⟨_, (Problem.conjugateValue Unit g.1).injective hx⟩

/-- If the linearised equation is onto at a solution with a gap, then it is onto at all solutions
near it. -/
private theorem eventually_surjective (z : (P.problem fun _ _ => ()).SolutionSpace K)
    {C : ℝ≥0} (hC : F.HasGap z.field C)
    (h : ∀ L, (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L → Surjective L) :
    ∀ᶠ y in 𝓝 z, ∀ L, (P.problem fun _ _ => ()).IsLinearization (y.parameter, y.field) L →
      Surjective L := by
  have hc := F.theory.isCondition_of_subsingleton fun (_ : Λ) (_ : M → FormSpace) => ()
  obtain ⟨B, hB⟩ := F.noEnds.isEndSystem.exists_isSobolevPiece_univ
  have hB := F.imaginaryForms.isEmbedded hB
  obtain ⟨Ψ, hΨ, hΨ', -⟩ := exists_isSliceMap_of_isSolution F.noEnds hc z.isSolution
  have hL := isLinearization z.isSolution.isField hΨ' (hΨ.differentiable two_ne_zero 0)
  obtain ⟨ε, hε, hs⟩ := exists_norm_sub_le (PropertyP.eventually_surjective_of_isFredholm (h _ hL)
    (isFredholm_comp_inr (isFredholm z.isSolution hL)))
  obtain ⟨Q, hQ, hD, -⟩ := P.exists_perturbation_bound
  obtain ⟨D, hD⟩ := hD z.parameter
  have h1 := eventually_exists_isLinearization hc hB hΨ' z.isSolution.isField.1
    (hΨ.of_le one_le_two) hε
  have h2 := Problem.SolutionSpace.eventually_exists_isTranslate (P := P.problem fun _ _ => ()) hQ
    P.isSmoothFamily_metric P.isCompact_core (fun l x => P.metric_eq_one l) F.noEnds z hC hD hΨ'
      h1
  refine h2.mono fun y ⟨x, hx, _, g, hg⟩ L hL => ?_
  obtain ⟨L', hL', hn⟩ := hx _ hg (g • y).isSolution.isField
  refine surjective_of_smul g (fun L'' hL'' => ?_) hL
  rw [← hL'.eq hL'']
  exact hs _ hn

end Orbits

variable (P) in
omit [CompactSpace M] [FiniteDimensional ℝ Λ] in
private theorem isInvariant (S : Set Λ) : (P.problem fun _ _ => ()).IsInvariant {z | z.1 ∈ S} :=
  (P.isGaugeInvariant_problem (F.theory.isCondition_of_subsingleton fun _ _ => ())).isInvariant
    fun _ hz _ _ => hz

/-- If the linearised equation is onto at all solutions for one parameter, then it is onto at all
solutions for parameters near it. -/
theorem IsProperAt.eventually_surjective (hl : P.IsProperAt l)
    (hC : ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) → ∃ C, F.HasGap A C)
    (h : ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) →
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (l, A) L → Surjective L) :
    ∀ᶠ m in 𝓝 l, ∀ A, (P.problem fun _ _ => ()).IsSolution (m, A) →
      ∀ L, (P.problem fun _ _ => ()).IsLinearization (m, A) L → Surjective L := by
  by_contra h'
  obtain ⟨m, hm, h'⟩ := exists_seq_forall_of_frequently (not_eventually.1 h')
  push Not at h'
  choose A hA L hL hs using h'
  obtain ⟨φ, hφ, B, hB, hlim⟩ := hl (fun n => (m n, A n)) hA hm
  have := P.isInvariant univ
  let y (n : ℕ) : (P.problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ univ} :=
    ⟨(m (φ n), A (φ n)), hA _, mem_univ _⟩
  let z : (P.problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ univ} := ⟨(l, B), hB, mem_univ _⟩
  obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y) (z := z)
    (hm.comp hφ.tendsto_atTop) hlim
  obtain ⟨C, hC⟩ := hC B hB
  obtain ⟨n, hn⟩ := (hg.eventually (Family.eventually_surjective z hC (h B hB))).exists
  exact hs (φ n) (surjective_of_smul (z := y n) (g n) hn (hL (φ n)))

section Compact

variable {S : Set Λ} (hS : IsCompact S) (h𝓠 : ∀ Q ∈ 𝓠, P.IsSeparatedFrom Q)
  (hC : ∀ l ∈ S, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) → ∃ C, F.HasGap A C)
  (h : ∀ l ∈ S, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) → P.IsDetectedAt 𝓠 l A)
include hS h𝓠 hC h

/-- Finitely many perturbations detect the obstructions at all solutions over a compact set. -/
private theorem exists_finite_isDetectedAt (hp : ∀ l ∈ S, P.IsProperAt l) :
    ∃ 𝓠' ⊆ 𝓠, 𝓠'.Finite ∧ ∀ l ∈ S, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) →
      P.IsDetectedAt 𝓠' l A := by
  have := P.isInvariant S
  have h1 : IsCompact (univ : Set (OrbitSpace F.boundedGaugeGroup
      ((P.problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ S}))) := by
    refine OrbitSpace.isCompact_of_seq fun y _ => ?_
    obtain ⟨l, hl, φ, hφ, hlim⟩ := hS.tendsto_subseq fun n => (y n).mem
    obtain ⟨ψ, hψ, B, hB, h2⟩ := hp l hl (fun n => ((y (φ n)).parameter, (y (φ n)).field))
      (fun n => (y _).isSolution) hlim
    obtain ⟨g, hg⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := fun n => y (φ (ψ n)))
      (z := ⟨(l, B), hB, hl⟩) (hlim.comp hψ.tendsto_atTop) h2
    exact ⟨_, φ ∘ ψ, g, trivial, hφ.comp hψ, hg⟩
  suffices h2 : ∃ 𝓠' ⊆ 𝓠, 𝓠'.Finite ∧ ∀ z : (P.problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ S},
      (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) ∈ univ →
        P.IsDetectedAt 𝓠' z.parameter z.field by
    obtain ⟨𝓠', h2, hfin, h3⟩ := h2
    exact ⟨𝓠', h2, hfin, fun l hl A hA => h3 ⟨(l, A), hA, hl⟩ trivial⟩
  refine h1.induction_on ⟨∅, by simp, finite_empty, fun _ h => h.elim⟩
    (fun C C' hC ⟨𝓠', h⟩ => ⟨𝓠', h.1, h.2.1, fun z hz => h.2.2 z (hC hz)⟩)
    (fun C C' ⟨𝓠', h⟩ ⟨𝓠'', h'⟩ => ⟨𝓠' ∪ 𝓠'', union_subset h.1 h'.1, h.2.1.union h'.2.1,
      fun z hz => hz.elim (fun hz => (h.2.2 z hz).mono subset_union_left)
        fun hz => (h'.2.2 z hz).mono subset_union_right⟩)
    fun ζ _ => ?_
  obtain ⟨z, rfl⟩ := ζ.exists_mk_eq
  obtain ⟨𝓠', h2, hfin, h3⟩ := (h _ z.mem _ z.isSolution).exists_finite h𝓠 z.isSolution
  obtain ⟨n, R, -, rfl⟩ := hfin.fin_param
  have hR i : P.IsSeparatedFrom (R i) := h𝓠 _ (h2 (mem_range_self i))
  have := (P.withCoefficients hR).isInvariant univ
  let f (y : (P.problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ S}) :
      ((P.withCoefficients hR).problem fun _ _ => ()).SolutionSpace {z | z.1 ∈ univ} :=
    ⟨((y.parameter, 0), y.field), (isSolution_withCoefficients_iff hR).2 y.isSolution, mem_univ _⟩
  have hf : Isometry f := fun y y' => congrArg (max · (T.sectionDist y.field y'.field)) <|
    (congrArg (max _) (edist_self (0 : Fin n → ℝ))).trans (max_eq_left zero_le)
  obtain ⟨C, hC⟩ := hC _ z.mem _ z.isSolution
  have h4 := hf.continuous.continuousAt.eventually (eventually_surjective (f z) hC fun L hL =>
    (surjective_iff_isDetectedAt z.isSolution hL).2 h3)
  refine ⟨{ζ | ∀ y, OrbitSpace.mk y = ζ → P.IsDetectedAt (range R) y.parameter y.field}, ?_,
    range R, h2, hfin, fun y hy => hy y rfl⟩
  rw [nhdsWithin_univ, ← OrbitSpace.map_mk_nhds]
  refine h4.mono fun y hy y' hy' => ?_
  obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 hy'
  obtain ⟨L, hL⟩ := exists_isLinearization_of_isSolution (f y').isSolution
  exact (surjective_iff_isDetectedAt y'.isSolution hL).1 (surjective_of_smul (z := f y') g hy hL)

/-- **Finitely many perturbations** with small free coefficients make all solutions regular. -/
theorem exists_withCoefficients_surjective (hp : ∀ (n : ℕ) (R : Fin n → 𝓠), ∀ l ∈ S,
      (P.withCoefficients fun i => h𝓠 _ (R i).2).IsProperAt (l, 0)) :
    ∃ (n : ℕ) (R : Fin n → 𝓠), ∀ᶠ m in 𝓝ˢ (S ×ˢ {0}), ∀ A,
      ((P.withCoefficients fun i => h𝓠 _ (R i).2).problem fun _ _ => ()).IsSolution (m, A) →
        ∀ L, ((P.withCoefficients fun i => h𝓠 _ (R i).2).problem fun _ _ => ()).IsLinearization
          (m, A) L → Surjective L := by
  obtain ⟨𝓠', h2, hfin, h3⟩ := exists_finite_isDetectedAt hS h𝓠 hC h fun l hl =>
    (hp 0 Fin.elim0 l hl).of_withCoefficients
  obtain ⟨n, R, -, rfl⟩ := hfin.fin_param
  refine ⟨n, fun i => ⟨R i, h2 (mem_range_self i)⟩, eventually_nhdsSet_iff_forall.2 ?_⟩
  rintro ⟨l, _⟩ ⟨hl, rfl⟩
  refine (hp n _ l hl).eventually_surjective (fun A hA => hC l hl A
    ((isSolution_withCoefficients_iff _).1 hA)) fun A hA L hL => ?_
  have hA := (isSolution_withCoefficients_iff _).1 hA
  exact (surjective_iff_isDetectedAt hA hL).2 (h3 l hl A hA)

end Compact

end Family

end FurtherProofs.InstantonKnot
