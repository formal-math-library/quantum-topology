/-
The linearised Seiberg-Witten equations at gauge transforms of a monopole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Condition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SolutionSpace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction

/-!
# The linearised problem at gauge transforms

A gauge transformation carries a monopole to a monopole and the linearised problem at the first one
to the linearised problem at the second.

## Main definition

* `FurtherProofs.MonopoleKnot.IsGaugeInvariant P`: the terms and the conditions of the problem are
  invariant.

## Main results

* `FurtherProofs.MonopoleKnot.theory_equation_gauge`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Family.term_gauge`: the equation at a transform.
* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.isLinearization`: the linearised problem at a
  transform.
* `FurtherProofs.MonopoleKnot.IsGaugeInvariant.isRegular`: regular monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isGaugeInvariant_problem`: families of
  perturbations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u w : M → PairSpace} {x : M}

omit [FiniteDimensional ℝ E] in
/-- The transform in the frames of another metric. -/
theorem stretchPair_gauge (G : T.Stretch) (g : M → ℂ) (u : M → PairSpace) :
    stretchPair G (gauge T g u) = gauge (T.stretch G) g (stretchPair G u) := by
  funext x
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  have h1 : gaugeForm (T.stretch G) g x i = ∑ j, G.toFun x i j • gaugeForm T g x j := by
    have h (T : MetricFrame I M 4) (i : Fin 4) :
      gaugeForm T g x i = ((g x)⁻¹ * frameDeriv T.frame i g x).im := rfl
    simp only [h, frameDeriv_stretch, Finset.mul_sum, Complex.im_sum, mul_smul_comm,
      Complex.smul_im]
  refine Eq.trans ?_ (congrArg (G.components (fun y => (u y).fst) x i - ·) h1.symm)
  show G.components (fun y => (gauge T g u y).fst) x i = _
  rw [G.components_apply, G.components_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => smul_sub (G.toFun x i j) ((u x).fst j) (gaugeForm T g x j)

/-- Smooth pairs do not depend on the metric. -/
theorem isSmooth_stretchPair (G : T.Stretch) (hu : S.pairs.IsSmooth u) :
    (S.stretch G).pairs.IsSmooth (stretchPair G u) := by
  obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 hu
  exact MetricBundle.isSmooth_prod.2 ⟨((MetricBundle.trivial T ℝ).isSmooth_components G).2 h1, h2⟩

/-- **The equation at a transform.** -/
theorem theory_equation_gauge [BoundarylessManifold I M] (G : T.Stretch) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ y, ‖g y‖ = 1) (hu : S.pairs.IsSmooth u) (x : M) :
    S.theory.equation G (gauge T g u) x = turnPair (g x) (S.theory.equation G u x) :=
  (congrArg (fun v => (S.stretch G).equation v x) (stretchPair_gauge G g u)).trans
    (SpincBundle.equation_gauge hg h1 ((isSmooth_stretchPair G hu).isDiffAt x))

/-- The equation at a transform under a map with a bounded form. -/
theorem equation_turn [BoundarylessManifold I M] (G : T.Stretch) (g : boundedGaugeGroup T)
    (hu : S.pairs.IsSmooth u) (x : M) :
    S.theory.equation G (turn g u) x = turnPair (g.1 x) (S.theory.equation G u x) :=
  theory_equation_gauge G g.2.1 (fun y => (g.1 y).norm_coe) hu x

/-- **The gauge fixing at a transform.** -/
theorem fixing_turn (G : T.Stretch) (g : boundedGaugeGroup T) (u w : M → PairSpace) (x : M) :
    S.theory.fixing G (turn g u) (fun y => turnPair (g.1 y) (w y)) x =
      turnPair (g.1 x) (S.theory.fixing G u w x) := by
  have h : ⟪phase Complex.I (phase (g.1 x) (u x).snd), phase (g.1 x) (w x).snd⟫ =
      ⟪phase Complex.I (u x).snd, (w x).snd⟫ := by
    have h (p : ℍ[ℝ]) : ‖phase (g.1 x) p‖ = ‖p‖ := by rw [norm_phase, Circle.norm_coe, mul_one]
    rw [phase_comm]
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, h]
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (map_zero _).symm)
  refine Fin.cases ?_ (fun i => rfl) i
  exact congrArg ((MetricBundle.trivial (T.stretch G) ℝ).divergence
    (fun y => (stretchPair G w y).fst) x + ·) h

omit [FiniteDimensional ℝ E] in
/-- The transform of a sum. -/
theorem turn_add (g : boundedGaugeGroup T) (u w : M → PairSpace) :
    turn g (u + w) = turn g u + fun x => turnPair (g.1 x) (w x) := by
  funext x
  rw [Pi.add_apply, turn_apply, turn_apply, Pi.add_apply, map_add]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The terms and the conditions of the problem are invariant under gauge transformations. -/
structure IsGaugeInvariant (P : Problem S.theory Λ Φ) : Prop where
  term_gauge {g : M → ℂ} {u : M → PairSpace} (l : Λ) (x : M) : ContMDiff I 𝓘(ℝ, ℂ) ∞ g →
    (∀ y, ‖g y‖ = 1) → S.pairs.IsSmooth u →
      P.term l (gauge T g u) x = turnPair (g x) (P.term l u x)
  isCondition : S.theory.IsCondition P.condition

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The terms of a family at a transform.** -/
theorem SpincBundle.Family.term_gauge (P : S.Family Λ) {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (h1 : ∀ y, ‖g y‖ = 1) (hu : S.pairs.IsSmooth u) (l : Λ) (x : M) :
    P.term l (gauge T g u) x = turnPair (g x) (P.term l u x) := by
  have h2 : turnPair (g x) (P.form l x) = P.form l x := by
    obtain ⟨-, h⟩ := P.isForm l x
    refine ofLp_injective 2 (Prod.ext rfl ?_)
    exact (congrArg (phase (g x)) h).trans ((map_zero _).trans h.symm)
  simp only [term, map_add, map_sum, map_smul, h2, Neck.term_gauge _ hg h1 hu]

/-- **The problem of a family of perturbations is invariant** under gauge transformations. -/
theorem SpincBundle.Family.isGaugeInvariant_problem (P : S.Family Λ) {C : Λ → (M → PairSpace) → Φ}
    (hC : S.theory.IsCondition C) : IsGaugeInvariant (P.problem C) where
  term_gauge l x hg h1 hu := P.term_gauge hg h1 hu l x
  isCondition := hC

variable {P : Problem S.theory Λ Φ}

theorem IsGaugeInvariant.term_turn (hP : IsGaugeInvariant P) (g : boundedGaugeGroup T) (l : Λ)
    (x : M) (hu : S.pairs.IsSmooth u) : P.term l (turn g u) x = turnPair (g.1 x) (P.term l u x) :=
  hP.term_gauge l x g.2.1 (fun y => (g.1 y).norm_coe) hu

variable [BoundarylessManifold I M]

/-- **The equation with gauge fixing at a transform.** -/
theorem IsGaugeInvariant.sliceEquation_turn (hP : IsGaugeInvariant P) (g : boundedGaugeGroup T)
    (hu : S.pairs.IsSmooth u) (hw : S.pairs.IsSmooth w) (l₀ l : Λ) (x : M) :
    P.sliceEquation (l₀, turn g u) (l, fun y => turnPair (g.1 y) (w y)) x =
      turnPair (g.1 x) (P.sliceEquation (l₀, u) (l, w) x) := by
  have h1 : S.pairs.IsSmooth (u + w) := hu.add hw
  rw [Problem.sliceEquation, Problem.sliceEquation, fixing_turn, map_add, Problem.equation,
    Problem.equation, map_add]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [← turn_add, equation_turn _ g h1, hP.term_turn g (l₀ + l) x h1]

/-- The equation at transforms of solutions. -/
theorem IsGaugeInvariant.equation_eq_zero (hP : IsGaugeInvariant P) {z : Λ × (M → PairSpace)}
    (hz : P.IsSolution z) {v : M → PairSpace} (h : IsGaugeEquivalent T z.2 v) :
    P.equation (z.1, v) = 0 := by
  obtain ⟨g, hg, h1, rfl⟩ := h
  funext x
  have h2 := congrFun hz.equation_eq_zero x
  rw [Problem.equation] at h2 ⊢
  rw [theory_equation_gauge _ hg h1 hz.isField.1, hP.term_gauge z.1 x hg h1 hz.isField.1, ← map_add,
    h2]
  exact map_zero _

/-- Transforms of solutions are solutions. -/
theorem IsGaugeInvariant.isInvariant (hP : IsGaugeInvariant P) {K : Set (Λ × (M → PairSpace))}
    (hK : ∀ z ∈ K, ∀ u, IsGaugeEquivalent T z.2 u → (z.1, u) ∈ K) : P.IsInvariant K where
  mem_solutions {z v} hz hv h := ⟨⟨hv, hP.equation_eq_zero hz.1 h,
    (hP.isCondition.eq_of_isGaugeEquivalent z.1 hz.1.isField h).symm.trans hz.1.condition_eq_zero⟩,
      hK z hz.2 v h⟩

variable [T2Space M]

/-- Conditions do not change if the variation is transformed as well. -/
theorem condition_turn {C : Λ → (M → PairSpace) → Φ} (hC : S.theory.IsCondition C)
    (hu : S.theory.IsField u) (g : boundedGaugeGroup T) (l : Λ) {J : S.pairs.jets}
    (hJ : S.pairs.IsJet J.1 w) :
    C l (turn g u + fun x => turnPair (g.1 x) (w x)) = C l (u + w) := by
  obtain ⟨c, hc, h⟩ := hC.exists_contDiff hu
  obtain ⟨c', hc', h'⟩ := hC.exists_contDiff (isField_turn g hu)
  suffices hs : ∀ J, c' (l, turnJets S g J) = c (l, J) from
    (h' l _ _ (isJet_turnJets g hJ)).trans ((hs J).trans (h l J w hJ).symm)
  refine MetricBundle.jets_induction (isClosed_eq ?_ ?_) fun J w hw hJ => ?_
  · exact hc'.continuous.comp (continuous_const.prodMk (turnJets S g).continuous)
  · exact hc.continuous.comp (continuous_const.prodMk continuous_id)
  · rw [← h l J w hJ, ← h' l _ _ (isJet_turnJets g hJ)]
    refine (hC.eq_of_isGaugeEquivalent l ⟨hu.1.add hJ.isSmooth, ?_⟩
      ⟨_, g.2.1, fun x => (g.1 x).norm_coe, turn_add g u w⟩).symm
    obtain ⟨K, hK⟩ := hu.2
    obtain ⟨K', hK'⟩ := hw.norm.exists_bound_of_continuous hJ.isSmooth.continuous_norm
    exact ⟨K + K', fun x => norm_add_le_of_le (hK x) ((norm_norm _).symm.trans_le (hK' x))⟩

/-- **The linearised problem at a transform.** -/
theorem IsGaugeInvariant.isLinearization (hP : IsGaugeInvariant P) {l₀ : Λ}
    (hu : S.theory.IsField u) (g : boundedGaugeGroup T)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} (h : P.IsLinearization (l₀, u) L) :
    P.IsLinearization (l₀, turn g u)
      (((turnLp g).toContinuousLinearEquiv.prodCongr (.refl ℝ Φ)).toContinuousLinearMap ∘L L ∘L
        ((ContinuousLinearEquiv.refl ℝ Λ).prodCongr
          (turnJets S g)).symm.toContinuousLinearMap) := by
  have key (l : Λ) {J : S.pairs.jets} {w : M → PairSpace} (hJ : S.pairs.IsJet J.1 w)
      {a : M → PairSpace} (ha : a = fun x => turnPair (g.1 x) (w x)) :
      (∀ᵐ x ∂T.volume, HasDerivAt (fun s : ℝ => P.sliceEquation (l₀, turn g u) (s • (l, a)) x)
        (turnLp g (L (l, J)).1 x) 0) ∧
      HasDerivAt (fun s : ℝ => P.condition (l₀ + s • l) (turn g u + s • a)) (L (l, J)).2 0 := by
    have h1 (s : ℝ) : s • a = fun x => turnPair (g.1 x) (s • w x) := by
      subst ha
      exact funext fun x => ((turnPair (g.1 x)).map_smul s (w x)).symm
    constructor
    · filter_upwards [(h l J w hJ).1, coeFn_turnLp g (L (l, J)).1] with x hx hx'
      rw [hx']
      refine ((turnPair (g.1 x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx).congr_of_eventuallyEq
        (.of_forall fun s => ?_)
      exact (congrArg (fun b => P.sliceEquation (l₀, turn g u) (s • l, b) x) (h1 s)).trans
        (hP.sliceEquation_turn g hu.1 (hJ.isSmooth.const_smul s) l₀ (s • l) x)
    · refine (h l J w hJ).2.congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact (congrArg (fun b => P.condition (l₀ + s • l) (turn g u + b)) (h1 s)).trans
        (condition_turn hP.isCondition hu g (l₀ + s • l) (J := s • J) (hJ.smul s))
  intro l J w hJ
  exact key l (isJet_turnJets_symm g hJ) (funext fun x => (turnPair_turnPair_inv _ _).symm)

/-- **Transforms of regular solutions are regular.** -/
theorem IsGaugeInvariant.isRegular (hP : IsGaugeInvariant P) {l : Λ} {v : M → PairSpace}
    (hu : S.theory.IsField u) (hv : S.theory.IsField v) (h : IsGaugeEquivalent T u v)
    (hr : P.IsRegular (l, u)) : P.IsRegular (l, v) := by
  obtain ⟨g, rfl⟩ := exists_turn_eq hu hv h
  obtain ⟨L, hL, hi⟩ := hr
  exact ⟨_, hP.isLinearization hu g hL, ContinuousLinearMap.isInvertible_equiv.comp
    (hi.comp ContinuousLinearMap.isInvertible_equiv)⟩

end FurtherProofs.MonopoleKnot
