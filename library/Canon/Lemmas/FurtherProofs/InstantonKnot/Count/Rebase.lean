/-
Problems and families of perturbations with respect to another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Transfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Relative

/-!
# Problems with respect to another metric

A family of perturbed equations with metrics which depend on the parameter is given with respect to
the frames of one metric on the four-manifold.  It may also be described with respect to the frames
of another metric, for instance of its own metric for one parameter.  The solutions, the linearised
problems and the dimensions are the same.

## Main definitions

* `FurtherProofs.InstantonKnot.Problem.rebase P G`: the problem `P` with respect to the metric
  `G`.
* `FurtherProofs.InstantonKnot.Problem.transferRebase`: the two problems correspond to each other.
* `FurtherProofs.InstantonKnot.Family.rebase P l₀`: the family `P` with respect to its metric for
  the parameter `l₀`.

## Main results

* `FurtherProofs.InstantonKnot.Theory.IsCondition.stretch`: conditions with respect to another
  metric.
* `FurtherProofs.InstantonKnot.Family.problem_rebase`: the problem of the family with respect to
  its metric for one parameter.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace QuaternionBundle

variable (G G' : T.Stretch) {A B a : M → FormSpace}

/-- **Gauge equivalence** does not depend on the metric. -/
theorem isGaugeEquivalent_components :
    (F.stretch G).IsGaugeEquivalent (G.components A) (G.components B) ↔
      F.IsGaugeEquivalent A B := by
  refine exists_congr fun u => and_congr Iff.rfl ?_
  rw [F.gaugeTransform_components G]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rw [← G.components_inv (F.gaugeTransform u A), h, G.components_inv]

variable [FiniteDimensional ℝ E]

/-- The equation with respect to another metric. -/
private theorem equation_relative [BoundarylessManifold I M] (hA : F.forms.IsSmooth A) (x : M) :
    (F.stretch G).theory.equation (G.relative G') (G.components A) x =
      F.theory.equation G' A x := by
  have h1 (i : Fin 3) := QuaternionBundle.selfDualCurvature_comp
    (F := F.stretch G') (F' := (F.stretch G).stretch (G.relative G'))
    (F.toMetricBundle.isIdentification_relative G G') (mem_univ x)
    (((F.isSmooth_components G').2 hA).isDiffAt x) i
  simp only [QuaternionBundle.theory, G.relative_components G']
  exact congrArg (WithLp.toLp 2) (congrArg (Fin.cons 0) (funext h1))

/-- The term which fixes the gauge with respect to another metric. -/
private theorem fixing_relative (A : M → FormSpace) (ha : F.forms.IsSmooth a) (x : M) :
    (F.stretch G).theory.fixing (G.relative G') (G.components A) (G.components a) x =
      F.theory.fixing G' A a x := by
  have h1 := (F.toMetricBundle.isIdentification_relative G G').divergence_comp (mem_univ x)
    (((F.isSmooth_components G').2 ha).isDiffAt x)
  simp only [QuaternionBundle.theory, G.relative_components G']
  exact congrArg (fun p => WithLp.toLp 2 (Fin.cons (p + _) 0)) h1

/-- The term which fixes the gauge vanishes at zero. -/
theorem fixing_zero (A : M → FormSpace) (x : M) : F.theory.fixing G A 0 x = 0 := by
  have h1 : G.components (0 : M → FormSpace) = 0 := by
    funext y
    ext i : 1
    simp [G.components_apply]
  have h2 : (F.stretch G).divergence 0 x = 0 :=
    Finset.sum_eq_zero fun i _ => congrArg (fun a : FormSpace => a i)
      (MetricBundle.deriv_eq_zero_of_notMem_tsupport i (by simp [tsupport]))
  simp only [theory, h1, h2]
  ext i : 1
  refine Fin.cases ?_ (fun i => rfl) i
  simp [Ring.lie_def]

end QuaternionBundle

/-- One-forms have comparable sizes for both metrics. -/
private theorem exists_norm_components_le {G : T.Stretch} {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : M → FormSpace) (x : M), ‖G.components A x‖ ≤ C * ‖A x‖ := by
  obtain ⟨C, hC⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h
  refine ⟨C, C.coe_nonneg, fun A x => ?_⟩
  have h2 := hC A x
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h2
  exact_mod_cast h2

/-- The inverse of a metric which is changed on `K` only. -/
private theorem inv_toFun_eq_one {G : T.Stretch} {K : Set M} (h : ∀ x ∉ K, G.toFun x = 1) :
    ∀ x ∉ K, G.inv.toFun x = 1 := fun x hx => by
  show (G.toFun x)⁻¹ = 1
  rw [h x hx, inv_one]

variable [FiniteDimensional ℝ E]

/-- The problem `P` with respect to the metric `G`. -/
@[simps]
def Problem.rebase {Λ Φ : Type*} (P : Problem F.theory Λ Φ) (G : T.Stretch) :
    Problem (F.stretch G).theory Λ Φ where
  metric l := G.relative (P.metric l)
  term l A := P.term l (G.inv.components A)
  condition l A := P.condition l (G.inv.components A)

/-- The equation with respect to the metric `G`. -/
theorem Problem.equation_rebase [BoundarylessManifold I M] {Λ Φ : Type*} (P : Problem F.theory Λ Φ)
    {G : T.Stretch} {A : M → FormSpace} (hA : F.forms.IsSmooth A) (l : Λ) (x : M) :
    (P.rebase G).equation (l, G.components A) x = P.equation (l, A) x := by
  have h1 : (P.rebase G).equation (l, G.components A) x =
      (F.stretch G).theory.equation (G.relative (P.metric l)) (G.components A) x +
        P.term l (G.inv.components (G.components A)) x := rfl
  rw [h1, QuaternionBundle.equation_relative G (P.metric l) hA, G.components_inv, equation]

section Transfer

variable {G : T.Stretch} {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1)
include hK h

/-- **Bounded connections** do not depend on the metric. -/
theorem QuaternionBundle.isField_components {A : M → FormSpace} :
    (F.stretch G).theory.IsField (G.components A) ↔ F.theory.IsField A := by
  obtain ⟨C, hC, h1⟩ := exists_norm_components_le hK h
  obtain ⟨C', hC', h2⟩ := exists_norm_components_le (G := G.inv) hK (inv_toFun_eq_one h)
  refine and_congr (F.isConnection_components G) ⟨fun ⟨B, hB⟩ => ⟨C' * B, fun x => ?_⟩,
    fun ⟨B, hB⟩ => ⟨C * B, fun x => (h1 A x).trans (mul_le_mul_of_nonneg_left (hB x) hC)⟩⟩
  have h3 := h2 (G.components A) x
  rw [G.components_inv] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (hB x) hC')

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- The square integrable values for two metrics. -/
private theorem exists_lpEquiv_stretch (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ e : Lp W 2 T.volume ≃L[ℝ] Lp W 2 (T.stretch G).volume,
      ∀ f, e f =ᵐ[(T.stretch G).volume] f := by
  obtain ⟨C, hC, h1, h2⟩ := G.exists_volume_le hK h
  exact PropertyP.exists_lpEquiv h1 hC h2 hC

/-- Both metrics have the same null sets. -/
private theorem ae_stretch_iff (p : M → Prop) :
    (∀ᵐ x ∂(T.stretch G).volume, p x) ↔ ∀ᵐ x ∂T.volume, p x := by
  obtain ⟨C, hC, h1, h2⟩ := G.exists_volume_le hK h
  exact ⟨fun h => (Measure.absolutelyContinuous_of_le_smul h2).ae_le h,
    fun h => (Measure.absolutelyContinuous_of_le_smul h1).ae_le h⟩

variable [T2Space M]

/-- The variations of class `L²_1` for two metrics. -/
private theorem exists_jetEquiv_stretch :
    ∃ e : F.theory.bundle.jets ≃L[ℝ] (F.stretch G).theory.bundle.jets,
      ∀ (J : F.theory.bundle.jets) (w : M → ImaginaryForm 4), (F.stretch G).theory.bundle.IsJet
        (e J).1 (fun x => G.componentMapIn imaginary x (w x)) ↔ F.theory.bundle.IsJet J.1 w :=
  (MetricBundle.exists_jetEquiv_componentsIn F.isInvariant_imaginary hK h).imp fun _ => And.left

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

/-- **The problems with respect to two metrics correspond to each other.** -/
def Problem.transferRebase (P : Problem F.theory Λ Φ) : P.Transfer (P.rebase G) := by
  have hc (A : M → FormSpace) : carry (Equiv.refl M) (G.componentEquiv ℍ[ℝ]) 0 A =
      G.components A := funext fun x => (add_zero _).trans (G.componentEquiv_apply A x)
  exact {
    map := .refl M
    linear := G.componentEquiv ℍ[ℝ]
    shift := 0
    variation := G.componentEquivIn imaginary
    value := fun _ _ => .refl ℝ FormSpace
    jets := (exists_jetEquiv_stretch hK h).choose
    values := fun _ => (exists_lpEquiv_stretch hK h (ImaginaryForm 4)).choose
    continuous_value := fun _ => continuous_const
    continuous_value_symm := fun _ => continuous_const
    ae_iff := ae_stretch_iff hK h
    linear_inclusion := fun _ _ => rfl
    isJet_iff := (exists_jetEquiv_stretch hK h).choose_spec
    coeFn_values := fun _ f =>
      ((exists_lpEquiv_stretch hK h (ImaginaryForm 4)).choose_spec f).mono
        fun x hx => congrArg toForm hx
    isField_iff := fun A => by
      rw [hc]
      exact QuaternionBundle.isField_components hK h
    isGaugeEquivalent_iff := fun {A B} _ _ => by
      rw [hc, hc]
      exact QuaternionBundle.isGaugeEquivalent_components G
    condition_eq := fun l A => by
      rw [hc]
      exact congrArg (P.condition l) (G.components_inv A)
    equation_eq := fun {A w} l x hA hw => by
      rw [hc]
      exact P.equation_rebase (hA.1.add (QuaternionBundle.isConnection_toForm hw)).1 l x
    fixing_zero := fun {A} l x _ => QuaternionBundle.fixing_zero (P.metric l) A x
    fixing_eq := fun {A w} l _ x hA hw => by
      rw [hc]
      exact QuaternionBundle.fixing_relative G (P.metric l) A
        (QuaternionBundle.isConnection_toForm hw).1 x }

theorem Problem.transferRebase_field (P : Problem F.theory Λ Φ) (A : M → FormSpace) :
    (P.transferRebase hK h).isomorphism.field A = G.components A :=
  funext fun x => (add_zero _).trans (G.componentEquiv_apply A x)

/-- **Conditions** with respect to the metric `G`. -/
theorem Theory.IsCondition.stretch {C : Λ → (M → FormSpace) → Φ} (hC : F.theory.IsCondition C) :
    (F.stretch G).theory.IsCondition fun l A => C l (G.inv.components A) where
  eq_of_isGaugeEquivalent {A B} l hA hAB := by
    rw [← G.components_components_inv A] at hA hAB
    rw [← G.components_components_inv B] at hAB
    exact hC.eq_of_isGaugeEquivalent l ((QuaternionBundle.isField_components hK h).1 hA)
      ((QuaternionBundle.isGaugeEquivalent_components G).1 hAB)
  exists_contDiff {A} hA := by
    rw [← G.components_components_inv A] at hA
    obtain ⟨c, hc, h1⟩ := hC.exists_contDiff ((QuaternionBundle.isField_components hK h).1 hA)
    obtain ⟨e, he⟩ := exists_jetEquiv_stretch (F := F) hK h
    refine ⟨fun y => c (y.1, e.symm y.2),
      hc.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)), fun l J w hw => ?_⟩
    let w' (x : M) : ImaginaryForm 4 := (G.componentEquivIn imaginary x).symm (w x)
    have h2 : (fun x => G.componentMapIn imaginary x (w' x)) = w :=
      funext fun x => (G.componentEquivIn imaginary x).apply_symm_apply (w x)
    have h3 : G.inv.components (A + fun x => toForm (w x)) =
        G.inv.components A + fun x => toForm (w' x) := by
      rw [G.inv.components_add]
      refine congrArg _ (funext fun x => ?_)
      exact (G.inv.coe_componentMapIn_apply w x).symm
    refine (congrArg (C l) h3).trans (h1 l (e.symm J) w' ((he _ _).1 ?_))
    rw [h2, e.apply_symm_apply]
    exact hw
  exists_isCompact := by
    obtain ⟨K', hK', h1⟩ := hC.exists_isCompact
    obtain ⟨B, hB, h2⟩ := exists_norm_components_le (G := G.inv) hK (inv_toFun_eq_one h)
    refine ⟨K', hK', fun l A hA ε hε => ?_⟩
    rw [← G.components_components_inv A] at hA
    obtain ⟨δ, hδ, h3⟩ := h1 l _ ((QuaternionBundle.isField_components hK h).1 hA) ε hε
    refine ⟨δ / (B + 1), by positivity, fun l' A' hA' hl hx => ?_⟩
    rw [← G.components_components_inv A'] at hA'
    have h4 : δ / (B + 1) ≤ δ := div_le_self hδ.le (by linarith)
    refine h3 l' _ ((QuaternionBundle.isField_components hK h).1 hA') (hl.trans_le h4)
      fun x hxK => ?_
    have h5 : G.inv.components A' x - G.inv.components A x = G.inv.components (A' - A) x := by
      rw [sub_eq_add_neg A', ← neg_one_smul ℝ A, G.inv.components_add, G.inv.components_smul]
      simp [sub_eq_add_neg]
    calc _ = ‖G.inv.components (A' - A) x‖ := congrArg _ h5
      _ ≤ B * ‖(A' - A) x‖ := h2 _ x
      _ ≤ B * (δ / (B + 1)) := mul_le_mul_of_nonneg_left (hx x hxK).le hB
      _ < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

end Transfer

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] (P : Family F Λ) (l₀ : Λ)

/-- **The family with respect to its metric for the parameter `l₀`.** -/
def rebase : Family (F.stretch (P.metric l₀)) Λ where
  metric l := (P.metric l₀).relative (P.metric l)
  isSmoothFamily_metric := P.isSmoothFamily_metric.relative _
  core := P.core
  isCompact_core := P.isCompact_core
  metric_eq_one l _ hx := MetricFrame.Stretch.relative_toFun_eq_one _ _
    ((P.metric_eq_one l hx).trans (P.metric_eq_one l₀ hx).symm)
  fixedTerm := P.fixedTerm.stretch P.isCompact_core fun _ => P.metric_eq_one l₀
  Index := P.Index
  localTerm m := (P.localTerm m).stretch P.isCompact_core fun _ => P.metric_eq_one l₀
  hasCompactDomain m := (P.hasCompactDomain m).stretch _ _
  support_subset := P.support_subset
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  isSeparated l x := (P.isSeparated l x).imp_left fun h => h.mono fun z hz =>
    congrArg (· * ((P.metric l₀).toFun z.2)⁻¹) hz

/-- The metric for the parameter `l₀` is that of the frames. -/
theorem rebase_metric_self (x : M) : ((P.rebase l₀).metric l₀).toFun x = 1 :=
  MetricFrame.Stretch.relative_toFun_eq_one _ _ rfl

/-- The problem of the family with respect to its metric. -/
theorem problem_rebase {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (C : Λ → (M → FormSpace) → Φ) : (P.problem C).rebase (P.metric l₀) =
      (P.rebase l₀).problem fun l A => C l ((P.metric l₀).inv.components A) := rfl

end Family

end FurtherProofs.InstantonKnot
