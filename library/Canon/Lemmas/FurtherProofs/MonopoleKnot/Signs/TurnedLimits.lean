/-
Gauge transformations of a slice and limits which act on forms and on spinors.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LineSums
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceTurns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumLines

/-!
# Gauge transformations and parts of a limit

A limit of the linearised monopole equations on an end may act on forms and on spinors separately.
Gauge transformations of the slice carry it to such a limit, and they keep the part which acts on
forms.

## Main results

* `FurtherProofs.InstantonKnot.CarriesTerm.exists_eq_prodTerm`: terms which act on both parts of a
  sum are carried to such terms.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_smul_eq_prodTerm`: **gauge transformations**.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace WithLp Module
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Terms

variable {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {D : End ℝ S} {D' : End ℝ S'} {U : S ≃ₗᵢ[ℝ] S} {U' : S' ≃ₗᵢ[ℝ] S'}
  {b c : Completion S →L[ℝ] Completion S} {b' c' : Completion S' →L[ℝ] Completion S'}

private theorem completion_completionCongr {q : S →L[ℝ] S'} (hU : ∀ v, q (U v) = U' (q v))
    (x : Completion S) :
    q.completion (completionCongr U x) = completionCongr U' (q.completion x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v => simp [hU]

/-- Maps which commute with everything but the second term commute with it, too. -/
private theorem CarriesTerm.completion_apply {e : S →L[ℝ] S} (h : CarriesTerm D U b c)
    (hD : ∀ v, e (D v) = D (e v)) (hU : ∀ v, e (U v) = U (e v))
    (hb : ∀ x, e.completion (b x) = b (e.completion x)) (x : Completion S) :
    e.completion (c x) = c (e.completion x) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    obtain ⟨v, rfl⟩ := U.surjective v
    have h1 := congrArg e.completion (h v)
    have h2 := h (e v)
    rw [map_add, completion_completionCongr hU, map_add, hb] at h1
    simp only [ContinuousLinearMap.completion_apply_coe, hD, hU] at h1 ⊢
    exact add_right_cancel (h1.trans h2.symm)

/-- Quotients of terms which are carried to each other. -/
private theorem CarriesTerm.map {q : S →L[ℝ] S'} (h : CarriesTerm D U b c)
    (hq : Function.Surjective q) (hD : ∀ v, q (D v) = D' (q v)) (hU : ∀ v, q (U v) = U' (q v))
    (hb : ∀ x, q.completion (b x) = b' (q.completion x))
    (hc : ∀ x, q.completion (c x) = c' (q.completion x)) : CarriesTerm D' U' b' c' := fun v => by
  obtain ⟨v, rfl⟩ := hq v
  have h1 := congrArg q.completion (h v)
  rw [map_add, completion_completionCongr hU, map_add, hb, hc] at h1
  simpa only [ContinuousLinearMap.completion_apply_coe, hD, hU] using h1

end Terms

/-- A map of a direct sum which commutes with the projection acts on both summands. -/
private theorem exists_parts_of_commute {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {P : E ≃L[ℝ] E₁ × E₂} {e b : E →L[ℝ] E} (he : ∀ x, P (e x) = ((P x).1, 0))
    (h : ∀ x, e (b x) = b (e x)) :
    ∃ (c : E₁ →L[ℝ] E₁) (c' : E₂ →L[ℝ] E₂), ∀ x, P (b x) = (c (P x).1, c' (P x).2) := by
  refine ⟨.fst ℝ _ _ ∘L P.toContinuousLinearMap ∘L b ∘L P.symm.toContinuousLinearMap ∘L
    .inl ℝ _ _, .snd ℝ _ _ ∘L P.toContinuousLinearMap ∘L b ∘L P.symm.toContinuousLinearMap ∘L
    .inr ℝ _ _, fun x => ?_⟩
  have h1 (x) : P (b (P.symm ((P x).1, 0))) = ((P (b x)).1, 0) := by
    rw [← he, P.symm_apply_apply, ← h, he]
  have h2 : x = P.symm ((P x).1, 0) + P.symm (0, (P x).2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, P.symm_apply_apply]
  refine Prod.ext (congrArg Prod.fst (h1 x)).symm ?_
  conv_lhs => rw [h2, map_add, map_add, h1]
  exact zero_add _

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {β : Fin n → V →L[ℝ] V} {β' : Fin n → V' →L[ℝ] V'}
  {L : V →L[ℝ] V'}

open MetricBundle (prodSlice prodTerm)

/-- Parallel maps which respect the symbols commute with the operators of first order. -/
theorem IsParallel.mapSections_operator (hL : IsParallel F F' L.toLinearMap)
    (h : IsParallelSymbol F F β) (h' : IsParallelSymbol F' F' β')
    (hβ : ∀ i p, L (β i p) = β' i (L p)) (v : SmoothSection F) :
    hL.mapSections (h.operator v) = h'.operator (hL.mapSections v) :=
  DFunLike.ext _ _ fun x => by
    refine (congrArg L (h.operator_apply v x)).trans ?_
    rw [map_sum, h'.operator_apply]
    exact Finset.sum_congr rfl fun i _ => (hβ i _).trans
      (congrArg (β' i) (hL.deriv (v.isSmooth.isDiffAt x) i).symm)

variable (F F') in
/-- The first part of a section of a sum. -/
private def firstPart : SmoothSection (F.prod F') →L[ℝ] SmoothSection (F.prod F') :=
  (isParallel_lpInl (F := F) (F' := F')).mapSections ∘L
    (isParallel_fstL (F := F) (F' := F')).mapSections

private theorem prodSlice_firstPart (x : Completion (SmoothSection (F.prod F'))) :
    prodSlice F F' ((firstPart F F').completion x) = ((prodSlice F F' x).1, 0) := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih v =>
    rw [ContinuousLinearMap.completion_apply_coe, MetricBundle.prodSlice_coe,
      MetricBundle.prodSlice_coe]
    exact Prod.ext rfl rfl

variable {b c : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {b' c' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {b₀ c₀ : Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}
  {β₀ : Fin n → WithLp 2 (V × V') →L[ℝ] WithLp 2 (V × V')}
  {h₀ : IsParallelSymbol (F.prod F') (F.prod F') β₀} {h : IsParallelSymbol F F β}
  {h' : IsParallelSymbol F' F' β'} {U₀ : SmoothSection (F.prod F') ≃ₗᵢ[ℝ] SmoothSection (F.prod F')}
  {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {U' : SmoothSection F' ≃ₗᵢ[ℝ] SmoothSection F'}

namespace CarriesTerm

variable (hc : CarriesTerm h₀.operator U₀ b₀ c₀)
  (hβ : ∀ i p, β₀ i p = toLp 2 (β i p.fst, β' i p.snd)) (hb : b₀ = prodTerm F F' (b, b'))
include hc hβ hb

/-- The first part of a term which is carried along. -/
theorem fst (hc₀ : c₀ = prodTerm F F' (c, c')) (hU : ∀ v, (isParallel_fstL (F := F)
    (F' := F')).mapSections (U₀ v) = U ((isParallel_fstL (F := F) (F' := F')).mapSections v)) :
    CarriesTerm h.operator U b c :=
  hc.map (q := (isParallel_fstL (F := F) (F' := F')).mapSections)
    (fun v => ⟨(isParallel_lpInl (F := F) (F' := F')).mapSections v, DFunLike.ext _ _ fun _ => rfl⟩)
    ((isParallel_fstL (F := F) (F' := F')).mapSections_operator h₀ h
      fun i p => congrArg WithLp.fst (hβ i p)) hU
    (fun x => (congrArg _ (DFunLike.congr_fun hb x)).trans
      (congrArg Prod.fst (MetricBundle.prodSlice_prodTerm x)))
    fun x => (congrArg _ (DFunLike.congr_fun hc₀ x)).trans
      (congrArg Prod.fst (MetricBundle.prodSlice_prodTerm x))

/-- The second part of a term which is carried along. -/
theorem snd (hc₀ : c₀ = prodTerm F F' (c, c')) (hU : ∀ v, (isParallel_sndL (F := F)
    (F' := F')).mapSections (U₀ v) = U' ((isParallel_sndL (F := F) (F' := F')).mapSections v)) :
    CarriesTerm h'.operator U' b' c' :=
  hc.map (q := (isParallel_sndL (F := F) (F' := F')).mapSections)
    (fun v => ⟨(isParallel_lpInr (F := F) (F' := F')).mapSections v, DFunLike.ext _ _ fun _ => rfl⟩)
    ((isParallel_sndL (F := F) (F' := F')).mapSections_operator h₀ h'
      fun i p => congrArg WithLp.snd (hβ i p)) hU
    (fun x => (congrArg _ (DFunLike.congr_fun hb x)).trans
      (congrArg Prod.snd (MetricBundle.prodSlice_prodTerm x)))
    fun x => (congrArg _ (DFunLike.congr_fun hc₀ x)).trans
      (congrArg Prod.snd (MetricBundle.prodSlice_prodTerm x))

include h in
/-- **Terms which act on both parts** are carried to such terms. -/
theorem exists_eq_prodTerm {A : N → V →L[ℝ] V} {A' : N → V' →L[ℝ] V'}
    (hU : ∀ v x, U₀ v x = toLp 2 (A x (v x).fst, A' x (v x).snd)) :
    ∃ c c', c₀ = prodTerm F F' (c, c') := by
  have h1 (x) : (firstPart F F').completion (c₀ x) = c₀ ((firstPart F F').completion x) := by
    refine hc.completion_apply (fun v => ?_) (fun v => DFunLike.ext _ _ fun x => ?_)
      (fun x => (prodSlice F F').injective ?_) x
    · refine (congrArg _ ((isParallel_fstL (F := F) (F' := F')).mapSections_operator h₀ h
        (fun i p => congrArg WithLp.fst (hβ i p)) v)).trans
          ((isParallel_lpInl (F := F) (F' := F')).mapSections_operator h h₀
            (fun i p => Eq.trans ?_ (hβ i (lpInl V V' p)).symm) _)
      exact ofLp_injective 2 (Prod.ext rfl (map_zero (β' i)).symm)
    · refine (congrArg (fun p => lpInl V V' (fstL 2 ℝ V V' p)) (hU v x)).trans
        (Eq.trans ?_ (hU _ x).symm)
      exact ofLp_injective 2 (Prod.ext rfl (map_zero (A' x)).symm)
    · rw [hb, prodSlice_firstPart, MetricBundle.prodSlice_prodTerm,
        MetricBundle.prodSlice_prodTerm, prodSlice_firstPart, map_zero]
  obtain ⟨c, c', h2⟩ := exists_parts_of_commute prodSlice_firstPart h1
  exact ⟨c, c', ContinuousLinearMap.ext fun x => (prodSlice F F').injective
    ((h2 x).trans (MetricBundle.prodSlice_prodTerm x).symm)⟩

end CarriesTerm

end Bundles

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V V' X X' W W' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup X'] [InnerProductSpace ℝ X']
  [FiniteDimensional ℝ X'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame V'}
  {G : MetricBundle Ψ.frame.cylinder X} {G' : MetricBundle Ψ.frame.cylinder X'}
  {γ : Fin (n + 1) → X →L[ℝ] W} {γ' : Fin (n + 1) → X' →L[ℝ] W'} {L : X →L[ℝ] V} {L' : X' →L[ℝ] V'}
  {K : V →L[ℝ] W} {K' : V' →L[ℝ] W'} {L₀ : WithLp 2 (X × X') →L[ℝ] WithLp 2 (V × V')}
  {K₀ : WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W')}
  {β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {β' : Completion (SmoothSection F') →L[ℝ] Completion (SmoothSection F')}
  {β₀ : Completion (SmoothSection (F.prod F')) →L[ℝ] Completion (SmoothSection (F.prod F'))}

/-- The second part of an invertible operator over a cylinder is invertible. -/
private theorem isInvertible_lineOperator_snd (h : ∀ p, L₀ p = toLp 2 (L p.fst, L' p.snd))
    (h' : ∀ p, K₀ p = toLp 2 (K p.fst, K' p.snd)) (hβ : β₀ = MetricBundle.prodTerm F F' (β, β'))
    (hi : ((F.prod F').lineOperator (G.prod G') (prodSymbol γ γ') L₀ K₀
      (.const ℝ β₀)).IsInvertible) :
    (F'.lineOperator G' γ' L' K' (.const ℝ β')).IsInvertible := by
  have h1 := MetricBundle.lineOperator_prod (G := G) (G' := G') (γ := γ) (γ' := γ') h h'
    (b := .const ℝ β) (b' := .const ℝ β') (c := .const ℝ β₀) fun _ => hβ
  have h2 := (ContinuousLinearMap.isInvertible_equiv_comp (e := lpProd W W' _)).2
    ((ContinuousLinearMap.isInvertible_comp_equiv (e := (MetricBundle.prodJets G G').symm)).2 hi)
  exact (isInvertible_summands ((congrArg _ h1).mp h2)).2

end Lines

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot MetricBundle

variable {N : SliceDatum}
  {ρ : Completion (SmoothSection N.metric.sliceForms) →L[ℝ]
    Completion (SmoothSection N.metric.sliceForms)}
  {c : Completion (SmoothSection N.spinors) →L[ℝ] Completion (SmoothSection N.spinors)}

/-- **The operator on spinors** is invertible if that on forms and spinors is. -/
theorem isInvertible_spinorLine {β : N.ZeroTerm}
    (hβ : β = prodTerm N.metric.sliceForms N.spinors (ρ, c))
    (hi : (N.line (.const ℝ β)).IsInvertible) : (N.spinorLine (.const ℝ c)).IsInvertible := by
  have h := isInvertible_lineOperator_snd (Ψ := N.metric.cylinderEnd 1 (by norm_num))
    (F := N.metric.sliceForms) (F' := N.spinors) (G := N.metric.lineForms) (G' := N.spinc.plus)
    (γ := valueSymbol ℝ) (γ' := cliffordSymbol)
    (L := (consForm 3 ℝ).symm.toContinuousLinearEquiv) (L' := .id ℝ ℍ[ℝ])
    (K := (consForm 3 ℝ).toContinuousLinearEquiv) (K' := .id ℝ ℍ[ℝ])
    (L₀ := slicePair.toContinuousLinearEquiv) (K₀ := slicePair.symm.toContinuousLinearEquiv)
    (fun _ => rfl) (fun _ => rfl) hβ
  exact h hi

variable {β : N.ComplexTerm} (hβ : β.1 = prodTerm N.metric.sliceForms N.spinors (ρ, c))
include hβ

/-- The second part of a complex linear term is complex linear. -/
private theorem isLinearTerm_snd :
    N.isComplexField_spinors.IsLinearTerm N.isParallelSymbol_spinors c := by
  have h1 : CarriesTerm N.isParallelSymbol_slicePairSymbol.operator N.isComplexField.sections
    β.1 β.1 := β.2.1
  have h2 := h1.snd (F := N.metric.sliceForms) (F' := N.spinors) (β := hessianSymbol ℝ)
    (h' := N.isParallelSymbol_spinors) (U' := N.isComplexField_spinors.sections)
    slicePairSymbol_apply hβ hβ
  exact h2 fun v => DFunLike.ext _ _ fun y => rfl

/-- **Gauge transformations of the slice** keep the part of a limit which acts on forms. -/
theorem exists_smul_eq_prodTerm (g : N.turns) :
    ∃ c' : N.SpinorTerm, (g • β).1 = prodTerm N.metric.sliceForms N.spinors (ρ, c'.1) := by
  have h1 := carriesTerm_smul g (.inr β)
  have h2 := h1.exists_eq_prodTerm (h := N.metric.isParallelSymbol_sliceForms)
    slicePairSymbol_apply hβ (A := fun _ => .id ℝ _)
      (A' := fun y => (phase (g.1 y)).toContinuousLinearMap) fun _ _ => rfl
  exact h2.elim fun ρ' h => h.elim fun c' h => by
    have h3 := h1.fst (F := N.metric.sliceForms) (F' := N.spinors) (β' := fun i => cliffordSymbol
      i.succ) (h := N.metric.isParallelSymbol_sliceForms) (U := 1) slicePairSymbol_apply hβ h
      fun v => DFunLike.ext _ _ fun y => rfl
    exact ⟨⟨c', isLinearTerm_snd h, isInvertible_spinorLine h (g • β).2.2⟩, h.trans (congrArg
      (fun a => prodTerm N.metric.sliceForms N.spinors (a, c')) (h3.eq (.one ρ)))⟩

end FurtherProofs.MonopoleKnot.SliceDatum
