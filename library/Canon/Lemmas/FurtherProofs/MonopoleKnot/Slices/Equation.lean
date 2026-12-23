/-
Families of perturbed Seiberg-Witten equations on pairs of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.SecondSliceMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Centre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.SliceEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.Metrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.NeckTerm

/-!
# Families of monopole equations on pairs of class `L²_2`

A family of metrics and perturbations gives, near a pair which is bounded with its derivatives and
constant far out on the necks of the perturbations, a smooth map from the parameters and the
variations of class `L²_2` to the sections of class `L²_1`: the equations with gauge fixing.  The
pair need not solve the equations; it is enough that the equations have a value of class `L²_1`.

## Main results

* `FurtherProofs.MonopoleKnot.hasContinuousFixing`: the gauge fixing is continuous in the
  parameter.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCentre.exists_isSecondEquation`: the equations
  with gauge fixing as a smooth map.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open PropertyP (IsSobolevPiece)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **The gauge fixing** is continuous in the parameter. -/
theorem hasContinuousFixing [BoundarylessManifold I M] {Φ : Type*} {P : Problem S.theory Λ Φ}
    (hG : MetricFrame.IsSmoothFamily P.metric) {z : Λ × (M → PairSpace)}
    (hz : S.pairs.IsSmooth z.2) : P.HasContinuousFixing z where
  fixing_smul G _ hw s x := theory_fixing_smul G z.2 hw s x
  continuous l _ hw x := continuousOn_univ.1 ((SpincBundle.isSmoothFamily_fixing
    (hG.comp (φ := fun s : ℝ => z.1 + s • l)
      (contDiff_const.add (contDiff_id.smul contDiff_const))) hz hw).contDiffOn x).continuousOn

namespace SpincBundle

section Operators

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The sections `f l w` are of class `L²_1` and depend smoothly on the parameter `l` and on the
variation `w` of class `L²_2`. -/
private def IsSmoothOperator (S : SpincBundle T) (f : Λ → (M → PairSpace) → M → PairSpace) : Prop :=
  ∃ Ψ : Λ × S.pairs.secondJets → S.targets.jets, ContDiff ℝ ∞ Ψ ∧
    ∀ l (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
      S.targets.jetValue (Ψ (l, J)) =ᵐ[T.volume] f l w

namespace IsSmoothOperator

variable {f g : Λ → (M → PairSpace) → M → PairSpace}

private theorem add (hf : S.IsSmoothOperator f) (hg : S.IsSmoothOperator g) :
    S.IsSmoothOperator fun l w x => f l w x + g l w x := by
  obtain ⟨Ψ, h, hΨ⟩ := hf
  obtain ⟨Θ, h', hΘ⟩ := hg
  refine ⟨fun z => Ψ z + Θ z, h.add h', fun l J w hJ => ?_⟩
  rw [map_add]
  filter_upwards [Lp.coeFn_add (S.targets.jetValue (Ψ (l, J))) (S.targets.jetValue (Θ (l, J))),
    hΨ l J w hJ, hΘ l J w hJ] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

private theorem smul (hf : S.IsSmoothOperator f) {c : Λ → ℝ} (hc : ContDiff ℝ ∞ c) :
    S.IsSmoothOperator fun l w x => c l • f l w x := by
  obtain ⟨Ψ, h, hΨ⟩ := hf
  refine ⟨fun z => c z.1 • Ψ z, (hc.comp contDiff_fst).smul h, fun l J w hJ => ?_⟩
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (c l) (S.targets.jetValue (Ψ (l, J))), hΨ l J w hJ] with x h1 h2
  rw [h1, Pi.smul_apply, h2]

private theorem sum {ι : Type*} {f : ι → Λ → (M → PairSpace) → M → PairSpace}
    (h : ∀ i, S.IsSmoothOperator (f i)) (s : Finset ι) :
    S.IsSmoothOperator fun l w x => ∑ i ∈ s, f i l w x := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, contDiff_const, fun l J w _ => ?_⟩
    simp only [Pi.zero_apply, map_zero, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem congr (hf : S.IsSmoothOperator f) (h : ∀ l w x, g l w x = f l w x) :
    S.IsSmoothOperator g :=
  hf.imp fun _ hΨ => ⟨hΨ.1, fun l J w hJ => (hΨ.2 l J w hJ).trans
    (ae_of_all _ fun x => (h l w x).symm)⟩

/-- Sections of class `L²_1` which depend smoothly on the parameter. -/
private theorem of_jets {f : Λ → M → PairSpace} {J : Λ → S.targets.jets} (hJ : ContDiff ℝ ∞ J)
    (h : ∀ l, S.targets.jetValue (J l) =ᵐ[T.volume] f l) : S.IsSmoothOperator fun l _ => f l :=
  ⟨fun z => J z.1, hJ.comp contDiff_fst, fun l _ _ _ => h l⟩

/-- Smooth maps of the variation. -/
private theorem of_variation {f : (M → PairSpace) → M → PairSpace}
    {Q : S.pairs.secondJets → S.targets.jets} (hQ : ContDiff ℝ ∞ Q)
    (h : ∀ (J : S.pairs.secondJets) w, S.pairs.IsSecondJet J.1 w →
      S.targets.jetValue (Q J) =ᵐ[T.volume] f w) :
    S.IsSmoothOperator fun (_ : Λ) w => f w :=
  ⟨fun z => Q z.2, hQ.comp contDiff_snd, fun _ J w hJ => h J w hJ⟩

end IsSmoothOperator

end Operators

namespace Family

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {P : S.Family Λ}
  {u : M → PairSpace}

/-- Centres are bounded with their derivatives. -/
theorem IsCentre.isBounded (hu : P.IsCentre u) : S.pairs.IsBounded u := by
  obtain ⟨C, hC⟩ := hu.exists_orderSize_le 1
  have h1 (x : M) : ‖S.pairs.gradient u x‖ₑ ≤ S.pairs.orderSize 1 u x := by
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero]
    exact le_add_self
  exact ⟨hu.isSmooth, C, fun x => ⟨enorm_le_coe.1 ((S.pairs.enorm_le_orderSize 1 u x).trans (hC x)),
    enorm_le_coe.1 ((h1 x).trans (hC x))⟩⟩

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- The perturbations on the necks near a centre. -/
private theorem IsCentre.isSmoothOperator_neckTerm (hu : P.IsCentre u) (m : P.Index) :
    S.IsSmoothOperator fun (_ : Λ) w x => (P.neckTerm m).term (P.neckTerm m).weight (u + w) x -
      (P.neckTerm m).term (P.neckTerm m).weight u x := by
  obtain ⟨v, hv, hvm, J₀, hJ₀⟩ := hu.exists_isConstantFarOut
  obtain ⟨Q, hQ, hQv⟩ := (P.neckTerm m).exists_contDiff hv (hvm m)
  have h0 (w : M → PairSpace) : v + (fun x => u x - v x + w x) = u + w :=
    funext fun x => (add_assoc _ _ _).symm.trans (congrArg (· + w x) (add_sub_cancel _ _))
  refine .of_variation (Q := fun J => Q (J₀ + J) - Q J₀)
    ((hQ.comp (contDiff_const.add contDiff_id)).sub contDiff_const) fun J w hJ => ?_
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (S.targets.jetValue (Q (J₀ + J))) (S.targets.jetValue (Q J₀)),
    hQv J₀ _ hJ₀, hQv (J₀ + J) _ (hJ₀.add hJ)] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, sub_sub_sub_cancel_right]
  have h4 : v + (fun x => u x - v x) = u := funext fun x => add_sub_cancel _ _
  rw [h4]
  exact congrArg (fun v => (P.neckTerm m).term (P.neckTerm m).weight v x - _) (h0 w)

omit [SigmaCompactSpace M] in
/-- The coefficients of the perturbations on the necks. -/
private theorem isSmoothOperator_coefficient (P : S.Family Λ) (hu : S.pairs.IsSmooth u) (l₀ : Λ)
    (m : P.Index) : S.IsSmoothOperator fun l _ x =>
      (P.coefficient m (l₀ + l) - P.coefficient m l₀) •
        (P.neckTerm m).term (P.neckTerm m).weight u x := by
  have hc : ContDiff ℝ ∞ fun l => P.coefficient m (l₀ + l) - P.coefficient m l₀ :=
    ((P.contDiff_coefficient m).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  rcases P.support_subset m with h | h
  · obtain ⟨K, hK⟩ := ((P.neckTerm m).isSmooth_term hu).exists_isJet
      (HasCompactSupport.intro P.isCompact_core fun x hx =>
        (P.neckTerm m).term_eq_zero u fun h' => hx (h h'))
    exact (IsSmoothOperator.of_jets contDiff_const fun _ => hK.fst_ae_eq).smul hc
  · refine (IsSmoothOperator.of_jets (J := 0) contDiff_const fun l => ?_)
    simp only [h _ l₀, sub_self, zero_smul]
    exact (Lp.coeFn_zero _ _ _)

variable [FiniteDimensional ℝ Λ]

/-- The self-dual forms. -/
private theorem isSmoothOperator_form (P : S.Family Λ) (l₀ : Λ) :
    S.IsSmoothOperator fun l _ x => P.form (l₀ + l) x - P.form l₀ x := by
  have h1 : S.targets.IsSmoothFamily univ P.form := P.contMDiffOn_form
  obtain ⟨J, hJ, hJv⟩ := MetricBundle.exists_contDiff_isJet
    ((h1.comp_param (φ := fun l => l₀ + l) (contDiff_const.add contDiff_id).contDiffOn
      (mapsTo_univ _ _)).sub (h1.isSmooth (mem_univ l₀)).isSmoothFamily) P.isCompact_core
    fun l x hx => by rw [P.form_eq_zero _ hx, P.form_eq_zero _ hx, sub_zero]
  exact .of_jets hJ fun l => (hJv l).fst_ae_eq

/-- The perturbations of the family near a centre. -/
private theorem IsCentre.isSmoothOperator_term (hu : P.IsCentre u) (l₀ : Λ) :
    S.IsSmoothOperator fun l w x => P.term (l₀ + l) (u + w) x - P.term l₀ u x := by
  have h1 (m : P.Index) := ((hu.isSmoothOperator_neckTerm (Λ := Λ) m).smul
    (c := fun l => P.coefficient m (l₀ + l))
    ((P.contDiff_coefficient m).comp (contDiff_const.add contDiff_id))).add
      (P.isSmoothOperator_coefficient hu.isSmooth l₀ m)
  refine ((P.isSmoothOperator_form l₀).add (.sum h1 Finset.univ)).congr fun l w x => ?_
  rw [term, term, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine congrArg (P.form (l₀ + l) x - P.form l₀ x + ·) (Finset.sum_congr rfl fun m _ => ?_)
  module

/-- **Families of monopole equations are smooth** near a centre at which the equations have a value
of class `L²_1`. -/
theorem IsCentre.exists_isSecondEquation {C : ℝ≥0} (hC : IsSobolevPiece I T.frame univ C)
    (hu : P.IsCentre u) {Φ : Type*} {c : Λ → (M → PairSpace) → Φ} {l₀ : Λ} {K : S.targets.jets}
    (hK : S.targets.jetValue K =ᵐ[T.volume] (P.problem c).equation (l₀, u)) :
    ∃ Ψ, (P.problem c).IsSecondEquation S.targets (l₀, u) Ψ := by
  obtain ⟨m, f, hm, hf, hmf⟩ := S.exists_metricPart hC
    (G := fun l => P.metric (l₀ + l))
    (P.isSmoothFamily_metric.comp (contDiff_const.add contDiff_id)) P.isCompact_core
    (fun l x hx => P.metric_eq_one _ hx) hu.isSmooth
  have h1 : S.IsSmoothOperator fun (l : Λ) w x =>
      S.theory.equation (P.metric (l₀ + l)) (u + w) x - S.equation (u + w) x :=
    ⟨m, hm, fun l J w hJ => (hmf l J w hJ).1⟩
  have h2 : S.IsSmoothOperator fun (l : Λ) w x =>
      S.theory.fixing (P.metric (l₀ + l)) u w x - fixing T u w x :=
    ⟨f, hf, fun l J w hJ => (hmf l J w hJ).2⟩
  have h3 : S.IsSmoothOperator fun (_ : Λ) w x =>
      S.equation (fun y => u y + w y) x + fixing T u w x - S.equation u x :=
    .of_variation (contDiff_secondEquation hC hu.isBounded)
      fun J w hJ => coeFn_jetValue_secondEquation hC hu.isBounded hJ
  have h4 : S.IsSmoothOperator fun (_ : Λ) _ x =>
      S.theory.equation (P.metric (l₀ + 0)) (u + 0) x - S.equation (u + 0) x :=
    .of_jets contDiff_const fun _ => (hmf 0 0 0 .zero).1
  have h5 : S.IsSmoothOperator fun (_ : Λ) _ x => (P.problem c).equation (l₀, u) x :=
    .of_jets contDiff_const fun _ => hK
  obtain ⟨Ψ, hΨ, h⟩ := ((((h1.add h2).add h3).add (hu.isSmoothOperator_term l₀)).add h5).add
    (h4.smul (c := fun _ => -1) contDiff_const)
  refine ⟨Ψ, hΨ, fun l J w hJ => (h l J w hJ).mono fun x hx => hx.trans ?_⟩
  refine Eq.trans ?_ ((P.problem c).sliceEquation_add (l₀, u) l w x).symm
  have h6 : u + (0 : M → PairSpace) = u := add_zero u
  have h7 : l₀ + (0 : Λ) = l₀ := add_zero l₀
  simp only [Problem.equation, problem_metric, problem_term, h6, h7, Prod.mk_add_mk]
  have h8 : S.equation (fun y => u y + w y) x = S.equation (u + w) x := rfl
  rw [h8, neg_one_smul]
  abel

end Family

end SpincBundle

end FurtherProofs.MonopoleKnot
