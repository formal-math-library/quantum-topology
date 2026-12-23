/-
The derivatives of smooth families of solutions on closed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.TranslateDistance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyJets
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.SmoothFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.FunctionForm

/-!
# The derivatives of families of solutions

On a closed four-manifold a smooth family of connections is a smooth map to the forms of class
`L²_1`.  So a smooth family of solutions is differentiable in the mean, and its derivatives solve
the linearised equation, up to gauge fixing.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmoothFamily.exists_contDiffOn_jets`: smooth
  families as maps.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.exists_isTranslate`: smooth families of
  solutions.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.exists_velocity_eq`: their derivatives.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.locallyLipschitzOn`: their distances.
* `FurtherProofs.InstantonKnot.Family.ae_linearization_velocity`: the linearised equation.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold MeasureTheory Topology Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {U : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {V : Set U}

/-- On a closed four-manifold the sections of class `L²_1` are in `L⁴`. -/
theorem MetricBundle.exists_isEmbedded {T : MetricFrame I M 4} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (F : MetricBundle T W) :
    ∃ C, F.IsEmbedded C :=
  let ⟨_, h⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  ⟨_, F.isEmbedded h⟩

/-- **A smooth family of sections over a closed manifold** is a smooth map to the sections of class
`L²_1`. -/
theorem MetricBundle.IsSmoothFamily.exists_contDiffOn_jets {n : ℕ} {T : MetricFrame I M n}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : MetricBundle T W} {f : U → M → W} (hf : F.IsSmoothFamily V f) (hV : IsOpen V) :
    ∃ J : U → F.jets, ContDiffOn ℝ ∞ J V ∧ ∀ u ∈ V, F.IsJet (J u).1 (f u) := by
  have h1 (u : U) : ∃ J : F.jets, u ∈ V → F.IsJet J.1 (f u) := by
    by_cases hu : u ∈ V
    · obtain ⟨J, hJ⟩ := (hf.isSmooth hu).exists_isJet (.of_compactSpace _)
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose J hJ using h1
  refine ⟨J, fun u hu => ?_, hJ⟩
  obtain ⟨ψ, hψ, hψV, h2⟩ := exists_contDiff_eventuallyEq_id hV hu
  have h3 : ContDiff ℝ ∞ (J ∘ ψ) := (hf.comp_param hψ.contDiffOn fun q _ => hψV q).contDiff_jets
    (K := univ) isCompact_univ (fun _ x hx => absurd (mem_univ x) hx) fun q => hJ _ (hψV q)
  exact (h3.contDiffAt.congr_of_eventuallyEq (h2.mono fun q hq =>
    (congrArg J hq).symm)).contDiffWithinAt

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {s : U}

namespace Problem.SolutionSpace

variable {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))} {γ : U → P.SolutionSpace K}

omit [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- **The members of a smooth family of solutions** as sums of one of them and of forms of class
`L²_1`. -/
theorem exists_isTranslate (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (s : U) : ∃ j : U → F.imaginaryForms.jets, ContDiffOn ℝ ∞ j V ∧
      (∀ u ∈ V, F.imaginaryForms.IsJet (j u).1 fun x =>
        imaginaryPart ((γ u).field x - (γ s).field x)) ∧
      ∀ u ∈ V, F.theory.IsTranslate ((γ s).parameter, (γ s).field)
        ((γ u).parameter - (γ s).parameter, j u) ((γ u).parameter, (γ u).field) := by
  have h1 : F.imaginaryForms.IsSmoothFamily V fun u x =>
      imaginaryPart ((γ u).field x - (γ s).field x) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily
      (hf.sub (γ s).isSolution.isField.1.1.isSmoothFamily)
  obtain ⟨j, hj, h2⟩ := h1.exists_contDiffOn_jets hV
  refine ⟨j, hj, h2, fun u hu => ⟨_, h2 u hu, Prod.ext (add_sub_cancel _ _).symm
    (funext fun x => ?_)⟩⟩
  have h3 : toForm (imaginaryPart ((γ u).field x - (γ s).field x)) =
      (γ u).field x - (γ s).field x := toForm_imaginaryPart fun i => by
    rw [PiLp.sub_apply, Quaternion.re_sub, (γ u).isSolution.isField.1.2 x i,
      (γ s).isSolution.isField.1.2 x i, sub_zero]
  exact (add_sub_cancel _ _).symm.trans (congrArg ((γ s).field x + ·) h3.symm)

omit [FiniteDimensional ℝ U] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedSpace ℝ Φ] in
/-- The derivatives of the forms of class `L²_1`. -/
theorem isJet_fderiv (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hs : s ∈ V) {j : U → F.imaginaryForms.jets} (hj : DifferentiableAt ℝ j s)
    (h : ∀ u ∈ V, F.imaginaryForms.IsJet (j u).1 fun x =>
      imaginaryPart ((γ u).field x - (γ s).field x)) (v : U) :
    F.imaginaryForms.IsJet (fderiv ℝ j s v).1 fun x =>
      imaginaryPart (variation (fun u => (γ u).field) s v x) := by
  have h1 : F.imaginaryForms.IsSmoothFamily V fun u x =>
      imaginaryPart ((γ u).field x - (γ s).field x) :=
    QuaternionBundle.isParallel_imaginaryPart.isSmoothFamily
      (hf.sub (γ s).isSolution.isField.1.1.isSmoothFamily)
  convert MetricBundle.isJet_fderiv hV hs hj h h1 v using 2 with x
  have h2 : DifferentiableAt ℝ (fun u => (γ u).field x) s :=
    ((hf.contDiffOn x).contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  exact (DFunLike.congr_fun ((imaginaryPart.hasFDerivAt.comp s
    (h2.hasFDerivAt.sub_const ((γ s).field x))).fderiv) v).symm

omit [NormedSpace ℝ Φ] in
/-- **The derivatives of a smooth family of solutions** are smooth forms. -/
theorem exists_velocity_eq (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V) :
    ∃ J' : U →L[ℝ] F.imaginaryForms.jets,
      HasFDerivAt (fun u => ((γ u).parameter, F.theory.difference (γ s).field (γ u).field))
        (velocity γ s) s ∧ ∀ v,
          velocity γ s v = (fderiv ℝ (fun u => (γ u).parameter) s v,
            F.imaginaryForms.jetValue (J' v)) ∧
          F.imaginaryForms.IsJet (J' v).1 fun x =>
            imaginaryPart (variation (fun u => (γ u).field) s v x) := by
  obtain ⟨j, hj, h1, h2⟩ := exists_isTranslate hV hf s
  have hjs : DifferentiableAt ℝ j s := (hj.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  have hps : DifferentiableAt ℝ (fun u => (γ u).parameter) s :=
    (hp.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  have h3 : HasFDerivAt (fun u => ((γ u).parameter,
      F.theory.difference (γ s).field (γ u).field)) ((fderiv ℝ (fun u => (γ u).parameter) s).prod
        (F.imaginaryForms.jetValue ∘L fderiv ℝ j s)) s := by
    refine (hps.hasFDerivAt.prodMk (F.imaginaryForms.jetValue.hasFDerivAt.comp s
      (hjs.hasFDerivAt.sub_const (j s)))).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hs] with u hu
    exact Prod.ext rfl (Theory.IsTranslate.difference_eq (h2 s hs) (h2 u hu))
  refine ⟨fderiv ℝ j s, h3.differentiableAt.hasFDerivAt, fun v =>
    ⟨?_, isJet_fderiv hV hf hs hjs h1 v⟩⟩
  rw [velocity, h3.fderiv]
  rfl

omit [NormedSpace ℝ Φ] in
/-- Smooth families of solutions are Lipschitz. -/
theorem locallyLipschitzOn (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) : LocallyLipschitzOn V γ := fun s hs => by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨j, hj, -, h2⟩ := exists_isTranslate hV hf s
  have h3 : ContDiffAt ℝ 1 (fun u => ((γ u).parameter - (γ s).parameter, j u)) s :=
    (((hp.sub contDiffOn_const).prodMk hj).contDiffAt (hV.mem_nhds hs)).of_le (by simp)
  obtain ⟨B, S, hS, hB⟩ := h3.exists_lipschitzOnWith
  refine ⟨max 1 C * B, S ∩ V, inter_mem (mem_nhdsWithin_of_mem_nhds hS) self_mem_nhdsWithin,
    fun u hu u' hu' => ?_⟩
  have h4 := edist_le_of_isTranslate (𝒯 := F.theory) hC (h2 u hu.2) (h2 u' hu'.2)
  refine h4.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (hB hu.1 hu'.1) _

end Problem.SolutionSpace

/-- **The derivatives of a smooth family of solutions** solve the linearised equation, up to gauge
fixing. -/
theorem Family.ae_linearization_velocity [FiniteDimensional ℝ Λ] {P : Family F Λ}
    {K : Set (Λ × (M → FormSpace))} {γ : U → (P.problem fun _ _ => ()).SolutionSpace K}
    (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field)
    (hp : ContDiffOn ℝ ∞ (fun u => (γ u).parameter) V) (hs : s ∈ V)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization ((γ s).parameter, (γ s).field) L) (v : U)
    {J : F.imaginaryForms.jets} (hJ : F.imaginaryForms.IsJet J.1 fun x =>
      imaginaryPart (variation (fun u => (γ u).field) s v x)) :
    ∀ᵐ x ∂T.volume, ∀ i : Fin 3,
      toForm ((L (fderiv ℝ (fun u => (γ u).parameter) s v, J)).1 x) i.succ = 0 := by
  obtain ⟨C, hC⟩ := F.imaginaryForms.exists_isEmbedded
  obtain ⟨j, hj, h1, h2⟩ := Problem.SolutionSpace.exists_isTranslate hV hf s
  have hz := (γ s).isSolution
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap (F.theory.isCondition_of_subsingleton fun _ _ => ())
    hz.isField (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  have hS0 : HasFDerivAt S L 0 := by
    have h3 := (hS.differentiable two_ne_zero).differentiableAt (x := 0)
    rw [hL.eq (P.isLinearization hz.isField hS' h3)]
    exact h3.hasFDerivAt
  have hjs : DifferentiableAt ℝ j s := (hj.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  have hps : DifferentiableAt ℝ (fun u => (γ u).parameter) s :=
    (hp.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  obtain rfl : J = fderiv ℝ j s v := Subtype.ext
    (hJ.eq (Problem.SolutionSpace.isJet_fderiv hV hf hs hjs h1 v))
  have hy0 : ((γ s).parameter - (γ s).parameter, j s) = 0 := by
    have h3 : (fun x => imaginaryPart ((γ s).field x - (γ s).field x)) = 0 :=
      funext fun x => by rw [sub_self, map_zero, Pi.zero_apply]
    exact Prod.ext (sub_self _) (Subtype.ext ((h3 ▸ h1 s hs).eq .zero))
  have hy : HasFDerivAt (fun u => S ((γ u).parameter - (γ s).parameter, j u))
      (L ∘L (fderiv ℝ (fun u => (γ u).parameter) s).prod (fderiv ℝ j s)) s :=
    (hy0 ▸ hS0).comp s ((hps.hasFDerivAt.sub_const _).prodMk hjs.hasFDerivAt)
  refine ae_all_iff.2 fun i => ?_
  let G : Lp (ImaginaryForm 4) 2 T.volume × Unit →L[ℝ] Lp ℍ[ℝ] 2 T.volume :=
    ContinuousLinearMap.compLpL 2 T.volume
      (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ ∘L toForm.toContinuousLinearMap) ∘L .fst ℝ _ _
  have hG (f : Lp (ImaginaryForm 4) 2 T.volume × Unit) :
      G f =ᵐ[T.volume] fun x => toForm (f.1 x) i.succ := ContinuousLinearMap.coeFn_compLpL _ _
  have h3 : (fun u => G (S ((γ u).parameter - (γ s).parameter, j u))) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [hV.mem_nhds hs] with u hu
    obtain ⟨w, hw, hwu⟩ := h2 u hu
    have h4 := (hS'.apply_eq ((γ u).parameter - (γ s).parameter) hw).1
    refine Lp.ext ?_
    filter_upwards [hG (S ((γ u).parameter - (γ s).parameter, j u)), h4,
      Lp.coeFn_zero ℍ[ℝ] 2 T.volume] with x h5 h6 h7
    have h8 : toForm ((S ((γ u).parameter - (γ s).parameter, j u)).1 x) =
        F.theory.fixing (P.metric (γ s).parameter) (γ s).field (fun y => toForm (w y)) x := by
      refine h6.trans ((congrArg (· + _) ?_).trans (zero_add _))
      exact (congrFun (congrArg (P.problem fun _ _ => ()).equation hwu.symm) x).trans
        (congrFun (γ u).isSolution.equation_eq_zero x)
    rw [h5, h7, h8]
    rfl
  have h4 := (G.hasFDerivAt.comp s hy).unique ((hasFDerivAt_const 0 s).congr_of_eventuallyEq h3)
  have h5 := hG (L (fderiv ℝ (fun u => (γ u).parameter) s v, fderiv ℝ j s v))
  rw [show G (L (fderiv ℝ (fun u => (γ u).parameter) s v, fderiv ℝ j s v)) = 0 from
    DFunLike.congr_fun h4 v] at h5
  filter_upwards [h5, Lp.coeFn_zero ℍ[ℝ] 2 T.volume] with x h6 h7
  exact h6.symm.trans h7

end FurtherProofs.InstantonKnot
