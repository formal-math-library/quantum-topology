/-
Gauge transforms of oriented parametrisations of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Constant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.BasicForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Horizontal

/-!
# Gauge transforms of positive families

A gauge transformation carries a positive family of solutions to a positive family.  The pull-backs
of basic forms to the parameters do not change.

## Main results

* `FurtherProofs.InstantonKnot.Family.Signs.IsPositiveFamily.smul`: transforms of positive
  families.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic.pullback_smul`: pull-backs of forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Operators with further conditions that correspond to each other. -/
private theorem withVectors_apply_eq {X Y Z Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ} {L L' : X →L[ℝ] Y × Φ}
    {q q' : X →L[ℝ] Z →L[ℝ] ℝ} {b b' : Fin k → Z} {x x' : X} {y : Y} (h : (L' x').1 = y)
    (h' : (L' x').2 = (L x).2) (hq : ∀ i, q' x' (b' i) = q x (b i)) :
    withVectors L' q' b' x' = (y, (withVectors L q b x).2) :=
  Prod.ext h (Prod.ext h' (PiLp.ext hq))

/-- The further conditions do not change the equation. -/
theorem fst_comp_withVectors {Λ X Y Z Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {k : ℕ}
    (L : Λ × X →L[ℝ] Y × Φ) (q : Λ × X →L[ℝ] Z →L[ℝ] ℝ) (b : Fin k → Z) :
    .fst ℝ Y (Φ × EuclideanSpace ℝ (Fin k)) ∘L withVectors L q b ∘L .inr ℝ Λ X =
      .fst ℝ Y Φ ∘L L ∘L .inr ℝ Λ X := rfl

/-- Conjugate operators are invertible together. -/
private theorem isInvertible_of_apply_eq {Λ X Y Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {A A' : Λ × X →L[ℝ] Y × Φ} (h : A.IsInvertible)
    (e : X ≃L[ℝ] X) (e' : Y ≃L[ℝ] Y) (hA : ∀ l x, A' (l, e x) = (e' (A (l, x)).1, (A (l, x)).2)) :
    A'.IsInvertible := by
  obtain ⟨B, rfl⟩ := h
  refine ⟨(((ContinuousLinearEquiv.refl ℝ Λ).prodCongr e).symm.trans B).trans
    (e'.prodCongr (.refl ℝ Φ)), ContinuousLinearMap.ext fun x => ?_⟩
  have h1 := hA x.1 (e.symm x.2)
  rw [e.apply_symm_apply] at h1
  exact h1.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {U : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]

section Velocity

variable {Φ : Type*} [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ}
  {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {γ : U → P.SolutionSpace K}

/-- The derivatives of a transform. -/
theorem Problem.SolutionSpace.velocity_smul (g : F.boundedGaugeGroup) (s v : U) :
    velocity (fun u => g • γ u) s v =
      ((velocity γ s v).1, QuaternionBundle.conjugateLp g.1 (velocity γ s v).2) := by
  let R : (Λ × Lp (ImaginaryForm 4) 2 T.volume) ≃L[ℝ] Λ × Lp (ImaginaryForm 4) 2 T.volume :=
    (ContinuousLinearEquiv.refl ℝ Λ).prodCongr
      (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv
  have h1 : (fun u => ((g • γ u).parameter,
      F.theory.difference (g • γ s).field (g • γ u).field)) =
        R ∘ fun u => ((γ u).parameter, F.theory.difference (γ s).field (γ u).field) :=
    funext fun u => Prod.ext (parameter_smul g (γ u)) (by
      rw [field_smul, field_smul, QuaternionBundle.difference_gaugeTransform]
      rfl)
  rw [velocity, h1, R.comp_fderiv]
  rfl

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] in
/-- **The pull-backs of basic forms** to the parameters of a transform. -/
theorem QuaternionBundle.IsBasic.pullback_smul [FiniteDimensional ℝ U] {k : ℕ}
    {Ω : SectionForm M FormSpace k} {𝒟 : Set (M → FormSpace)} (hΩ : F.IsBasic 𝒟 Ω) {V : Set U}
    (hV : IsOpen V) (hf : F.forms.IsSmoothFamily V fun u => (γ u).field) {s : U} (hs : s ∈ V)
    (h𝒟 : (γ s).field ∈ 𝒟) (g : F.boundedGaugeGroup) :
    Ω.pullback (fun u => (g • γ u).field) s = Ω.pullback (fun u => (γ u).field) s := by
  ext v
  rw [SectionForm.pullback_apply, SectionForm.pullback_apply]
  refine Eq.trans ?_ (hΩ.apply_gaugeTransform h𝒟 (γ s).isSolution.isField.1
    (QuaternionBundle.inv_mem_gaugeGroup g.1.2) fun i =>
      QuaternionBundle.isConnection_fderiv hV hf (fun u _ => (γ u).isSolution.isField.1.2) hs (v i))
  refine congrArg (Ω (g • γ s).field) (funext fun i => funext fun x => ?_)
  have h1 : DifferentiableAt ℝ (fun u => (γ u).field x) s :=
    ((hf.contDiffOn x).contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)
  have h2 : (fun u => (g • γ u).field x) = fun u => (g • γ s).field x +
      PropertyP.twistForm g.1.1 x ((γ u).field x - (γ s).field x) := funext fun u => by
    rw [Problem.SolutionSpace.field_smul, Problem.SolutionSpace.field_smul]
    have h3 := congrFun (QuaternionBundle.gaugeTransform_inv_add g.1.2 (γ s).field
      ((γ u).field - (γ s).field)) x
    rwa [add_sub_cancel] at h3
  have h3 : HasFDerivAt (fun u => (g • γ u).field x) (PropertyP.twistForm g.1.1 x ∘L
      fderiv ℝ (fun u => (γ u).field x) s) s := by
    rw [h2]
    exact ((PropertyP.twistForm g.1.1 x).hasFDerivAt.comp s
      (h1.hasFDerivAt.sub_const ((γ s).field x))).const_add _
  refine (DFunLike.congr_fun h3.fderiv (v i)).trans (PiLp.ext fun j => ?_)
  refine (PropertyP.twistForm_apply _ _ _ j).trans ?_
  show _ = ((g.1.1 x)⁻¹)⁻¹ * fderiv ℝ (fun u => (γ u).field x) s (v i) j * (g.1.1 x)⁻¹
  rw [inv_inv]
  rfl

end Velocity

namespace Family

variable [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] {P : Family F Λ} {S : Set (M → FormSpace)}
  {K : Set (Λ × (M → FormSpace))} [(P.problem fun _ _ => ()).IsInvariant K] {k : ℕ}

omit [T2Space M] in
/-- Gauge transformations keep the inner products. -/
theorem product_conjugateLp (P : Family F Λ) (l : Λ) (g : F.gaugeGroup)
    (x y : Λ × Lp (ImaginaryForm 4) 2 T.volume) :
    P.product l (x.1, QuaternionBundle.conjugateLp g x.2)
      (y.1, QuaternionBundle.conjugateLp g y.2) = P.product l x y := by
  have h1 (w : Lp (ImaginaryForm 4) 2 T.volume) :
      P.spaces.embedding l (QuaternionBundle.conjugateLp g w) =
        QuaternionBundle.conjugateLp g (P.spaces.embedding l w) :=
    F.embedding_conjugateLp P.isSmoothFamily_metric P.isCompact_core
      (fun l _ hx => P.metric_eq_one l hx) l g w
  have h2 (x y : Λ × Lp (ImaginaryForm 4) 2 T.volume) : P.product l x y =
      inner ℝ (toEuclidean x.1) (toEuclidean y.1) +
        inner ℝ (P.spaces.embedding l x.2) (P.spaces.embedding l y.2) := rfl
  rw [h2, h2, h1, h1, LinearIsometryEquiv.inner_map_map]

omit [SigmaCompactSpace M] in
/-- The values of conjugates. -/
theorem jetValue_conjugateJets (g : F.boundedGaugeGroup) (J : F.imaginaryForms.jets) :
    F.imaginaryForms.jetValue (QuaternionBundle.conjugateJets g J) =
      QuaternionBundle.conjugateLp g.1 (F.imaginaryForms.jetValue J) := by
  refine MetricBundle.jets_induction (P := fun J => F.imaginaryForms.jetValue
    (QuaternionBundle.conjugateJets g J) = QuaternionBundle.conjugateLp g.1
      (F.imaginaryForms.jetValue J)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ =>
        Lp.ext ?_) J
  filter_upwards [(QuaternionBundle.isJet_conjugateJets g hJ).fst_ae_eq, hJ.fst_ae_eq,
    QuaternionBundle.coeFn_conjugateLp g.1 (F.imaginaryForms.jetValue J)] with x h1 h2 h3
  exact h1.trans ((congrArg _ h2.symm).trans h3.symm)

/-- **The framed operator at a transform.** -/
theorem framedOperator_smul (z : (P.problem fun _ _ => ()).SolutionSpace K)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Unit}
    (hL : (P.problem fun _ _ => ()).IsLinearization (z.parameter, z.field) L)
    (g : F.boundedGaugeGroup) (b : Fin k → Λ × Lp (ImaginaryForm 4) 2 T.volume) (l : Λ)
    (J : F.imaginaryForms.jets) :
    P.framedOperator ((g • z).parameter, (g • z).field)
        (fun i => ((b i).1, QuaternionBundle.conjugateLp g.1 (b i).2))
        (l, QuaternionBundle.conjugateJets g J) =
      (QuaternionBundle.conjugateLp g.1 (P.framedOperator (z.parameter, z.field) b (l, J)).1,
        (P.framedOperator (z.parameter, z.field) b (l, J)).2) := by
  have h1 := hL.gaugeTransform (P.isGaugeInvariant_problem
    (F.theory.isCondition_of_subsingleton fun _ _ => ())) z.isSolution.isField g
  have h2 (l : Λ) (J : F.imaginaryForms.jets) : (P.problem fun _ _ => ()).linearization
      ((g • z).parameter, (g • z).field) (l, QuaternionBundle.conjugateJets g J) =
        (QuaternionBundle.conjugateLp g.1 (L (l, J)).1, (L (l, J)).2) := by
    rw [Problem.SolutionSpace.parameter_smul, Problem.SolutionSpace.field_smul,
      h1.linearization_eq]
    exact congrArg (fun J => Problem.conjugateValue Unit g.1 (L (l, J)))
      ((QuaternionBundle.conjugateJets g).symm_apply_apply J)
  have h3 (i : Fin k) : (P.product (g • z).parameter ∘L (ContinuousLinearMap.id ℝ Λ).prodMap
      F.imaginaryForms.jetValue) (l, QuaternionBundle.conjugateJets g J)
        ((b i).1, QuaternionBundle.conjugateLp g.1 (b i).2) =
      (P.product z.parameter ∘L (ContinuousLinearMap.id ℝ Λ).prodMap
        F.imaginaryForms.jetValue) (l, J) (b i) := by
    have h4 := P.product_conjugateLp z.parameter g.1 (l, F.imaginaryForms.jetValue J) (b i)
    rw [← jetValue_conjugateJets] at h4
    exact h4
  have h5 : ((P.problem fun _ _ => ()).linearization ((g • z).parameter, (g • z).field)
      (l, QuaternionBundle.conjugateJets g J)).1 = QuaternionBundle.conjugateLp g.1
        ((P.problem fun _ _ => ()).linearization (z.parameter, z.field) (l, J)).1 := by
    rw [hL.linearization_eq]
    exact congrArg Prod.fst (h2 l J)
  exact withVectors_apply_eq (L := (P.problem fun _ _ => ()).linearization (z.parameter, z.field))
    (L' := (P.problem fun _ _ => ()).linearization ((g • z).parameter, (g • z).field)) h5
      (Subsingleton.elim _ _) h3

variable [CompactSpace M] {o : P.Signs S} {e : Basis (Fin k) ℝ U} {V : Set U}
  {γ : U → (P.problem fun _ _ => ()).SolutionSpace K}

/-- **Gauge transforms of positive families** are positive. -/
theorem Signs.IsPositiveFamily.smul (h : o.IsPositiveFamily e V γ) (ho : o.IsInvariant)
    (hS : ∀ z : (P.problem fun _ _ => ()).SolutionSpace K, z.field ∈ S) (g : F.boundedGaugeGroup) :
    o.IsPositiveFamily e V fun u => g • γ u := by
  have hmk (s : U) : (OrbitSpace.mk (g • γ s) : OrbitSpace F.boundedGaugeGroup _) =
      OrbitSpace.mk (γ s) := (OrbitSpace.mk_eq_iff.2 ⟨g, rfl⟩).symm
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  have hA (s : U) (hs : s ∈ V) :
      (P.framedOperator ((g • γ s).parameter, (g • γ s).field) fun i =>
        Problem.SolutionSpace.velocity (fun u => g • γ u) s (e i)).IsInvertible ∧
      o.sgn ((g • γ s).parameter, (g • γ s).field)
        (P.framedOperator ((g • γ s).parameter, (g • γ s).field) fun i =>
          Problem.SolutionSpace.velocity (fun u => g • γ u) s (e i)) = 1 := by
    have hz := (γ s).isSolution.isField
    obtain ⟨L, hL⟩ := P.exists_isLinearization (z := ((γ s).parameter, (γ s).field))
      (F.theory.isCondition_of_subsingleton fun _ _ => ()) hz (F.imaginaryForms.isEmbedded hC)
    have h1 := framedOperator_smul (γ s) hL g
      fun i => Problem.SolutionSpace.velocity γ s (e i)
    simp only [← Problem.SolutionSpace.velocity_smul] at h1
    have h2 := (fst_comp_withVectors L (P.product (γ s).parameter ∘L
      (ContinuousLinearMap.id ℝ Λ).prodMap F.imaginaryForms.jetValue)
        fun i => Problem.SolutionSpace.velocity γ s (e i)).trans (fst_comp_eq_fieldOperator hL hz)
    rw [← hL.linearization_eq] at h2
    refine ⟨isInvertible_of_apply_eq (h.isInvertible s hs) (QuaternionBundle.conjugateJets g)
      (QuaternionBundle.conjugateLp g.1).toContinuousLinearEquiv h1, ?_⟩
    rw [← h.sgn_eq_one s hs]
    exact ho.sgn_gaugeTransform (z := ((γ s).parameter, (γ s).field)) hz (hS (γ s)) g
      (hS (g • γ s)) h2 (h.isInvertible s hs) h1
  exact
  { isOpen := h.isOpen
    isOpenEmbedding := by
      simp only [hmk]
      exact h.isOpenEmbedding
    isSmoothFamily := by
      simp only [Problem.SolutionSpace.field_smul]
      exact QuaternionBundle.isSmoothFamily_gaugeTransform h.isOpen
        (QuaternionBundle.inv_mem_gaugeGroup g.1.2).1.isSmoothFamily
        (fun _ _ => QuaternionBundle.inv_mem_gaugeGroup g.1.2) h.isSmoothFamily
    contDiffOn_parameter := h.contDiffOn_parameter
    isInvertible := fun s hs => (hA s hs).1
    sgn_eq_one := fun s hs => (hA s hs).2 }

end Family

end FurtherProofs.InstantonKnot
