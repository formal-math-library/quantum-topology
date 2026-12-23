/-
The Seiberg-Witten equations without gauge fixing on pairs of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.SecondOrder.Equation

/-!
# The gauge fixing on pairs of class `L²_2`

The gauge fixing at a pair which is bounded with its derivative is a bounded operator from the
variations of class `L²_2` to the sections of class `L²_1`.  So the Seiberg-Witten equations without
gauge fixing, with terms of order zero, are a smooth map, too.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_fixingMap`: the gauge fixing.
* `FurtherProofs.MonopoleKnot.SpincBundle.exists_contDiff_equation`: the equations.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp
open FurtherProofs.PropertyP (IsSobolevPiece)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- The values of sums of smooth maps of one and of two variables. -/
private theorem exists_contDiff_sum {α β E X Y V : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (j : Y →L[ℝ] Lp V 2 μ) {R : X → β → Prop} {P N : X → Y} {N' : E × X → Y} {A : X →L[ℝ] Y} {K : Y}
    {f g k : β → α → V} {h : α → V} {l : E → β → α → V} (hP : ContDiff ℝ ∞ P) (hN : ContDiff ℝ ∞ N)
    (hN' : ContDiff ℝ ∞ N') (hf : ∀ J v, R J v → j (P J) =ᵐ[μ] f v)
    (hg : ∀ J v, R J v → j (A J) =ᵐ[μ] g v) (hh : j K =ᵐ[μ] h)
    (hk : ∀ J v, R J v → j (N J) =ᵐ[μ] k v) (hl : ∀ ε J v, R J v → j (N' (ε, J)) =ᵐ[μ] l ε v) :
    ∃ Ψ : E × X → Y, ContDiff ℝ ∞ Ψ ∧ ∀ ε J v, R J v → j (Ψ (ε, J)) =ᵐ[μ]
      fun x => f v x - g v x + h x + k v x + l ε v x := by
  refine ⟨fun p => P p.2 - A p.2 + K + N p.2 + N' p, by fun_prop, fun ε J v hJ => ?_⟩
  simp only [map_add, map_sub]
  filter_upwards [hf J v hJ, hg J v hJ, hh, hk J v hJ, hl ε J v hJ,
    Lp.coeFn_add (j (P J) - j (A J) + j K + j (N J)) (j (N' (ε, J))),
    Lp.coeFn_add (j (P J) - j (A J) + j K) (j (N J)), Lp.coeFn_add (j (P J) - j (A J)) (j K),
    Lp.coeFn_sub (j (P J)) (j (A J))] with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h6, Pi.add_apply, h7, Pi.add_apply, h8, Pi.add_apply, h9, Pi.sub_apply, h1, h2, h3, h4, h5]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {u : M → PairSpace}

/-- **The gauge fixing** is a bounded operator from sections of class `L²_2` to sections of class
`L²_1`. -/
theorem exists_fixingMap (hu : S.pairs.IsBounded u) :
    ∃ B : S.pairs.secondJets →L[ℝ] S.targets.jets, ∀ (J : S.pairs.secondJets) (v : M → PairSpace),
      S.pairs.IsSecondJet J.1 v → S.targets.jetValue (B J) =ᵐ[T.volume] fixing T u v := by
  let h : PairSpace →L[ℝ] ℝ :=
    PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]
  have hh : IsParallel S.targets (MetricBundle.trivial T ℝ) h :=
    (MetricBundle.trivial T ℝ).isParallel_values_proj.comp isParallel_fstL
  have h1 (p : PairSpace) : ContinuousLinearMap.adjoint h (h p) =
      toLp 2 (toLp 2 (Fin.cons (p.fst 0) 0), 0) := ext_inner_right ℝ fun q => by
    rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply, PiLp.inner_apply,
      Fin.sum_univ_succ (n := 3)]
    simp [h]
  refine ⟨MetricBundle.mapJets (hh.adjoint.comp hh) ∘L
    (S.isParallelSymbol_pairSymbol.secondOperator +
      MetricBundle.pairJets S.isParallelPairing_pairProduct hu ∘L S.pairs.toJet),
    fun J v hv => (MetricBundle.coeFn_jetValue_mapJets (hh.adjoint.comp hh) _).trans ?_⟩
  have h2 : S.targets.jetValue (S.isParallelSymbol_pairSymbol.secondOperator J) =ᵐ[T.volume]
      fun x => ∑ i, pairSymbol i (S.pairs.deriv i v x) := by
    rw [S.isParallelSymbol_pairSymbol.jetValue_secondOperator]
    exact MetricBundle.IsJet.coeFn_diracOperator (J := S.pairs.toJet J) hv.fst pairSymbol
  filter_upwards [h2, MetricBundle.coeFn_jetValue_pairJets S.isParallelPairing_pairProduct hu
    (S.pairs.toJet J), hv.fst.fst_ae_eq, Lp.coeFn_add
      (S.targets.jetValue (S.isParallelSymbol_pairSymbol.secondOperator J))
      (S.targets.jetValue (MetricBundle.pairJets S.isParallelPairing_pairProduct hu
        (S.pairs.toJet J)))] with x h3 h4 h5 h6
  have h7 : S.pairs.jetValue (S.pairs.toJet J) x = v x := h5
  have h8 : S.targets.jetValue ((S.isParallelSymbol_pairSymbol.secondOperator +
      MetricBundle.pairJets S.isParallelPairing_pairProduct hu ∘L S.pairs.toJet) J) x =
      S.linearisation u v x := by
    refine h6.trans (congrArg₂ (· + ·) h3 (h4.trans (by rw [h7])))
  refine (congrArg (fun p => ContinuousLinearMap.adjoint h (h p)) h8).trans ((h1 _).trans ?_)
  rw [linearisation_eq (hv.fst.isSmooth.isDiffAt x), sum_valueSymbol]
  rfl

/-- **The equations with terms of order zero**, which depend on a parameter, are a smooth map. -/
theorem exists_contDiff_equation {C : ℝ≥0} (hC : IsSobolevPiece I T.frame univ C)
    (hu : S.pairs.IsBounded u) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {K : S.targets.jets} {N : S.pairs.secondJets → S.targets.jets}
    {N' : Λ × S.pairs.secondJets → S.targets.jets} {h : M → PairSpace}
    {k : (M → PairSpace) → M → PairSpace} {l : Λ → (M → PairSpace) → M → PairSpace}
    (hK : S.targets.jetValue K =ᵐ[T.volume] h) (hN : ContDiff ℝ ∞ N) (hN' : ContDiff ℝ ∞ N')
    (hk : ∀ (J : S.pairs.secondJets) v, S.pairs.IsSecondJet J.1 v →
      S.targets.jetValue (N J) =ᵐ[T.volume] k v)
    (hl : ∀ ε (J : S.pairs.secondJets) v, S.pairs.IsSecondJet J.1 v →
      S.targets.jetValue (N' (ε, J)) =ᵐ[T.volume] l ε v) :
    ∃ Ψ : Λ × S.pairs.secondJets → S.targets.jets, ContDiff ℝ ∞ Ψ ∧
      ∀ ε (J : S.pairs.secondJets) v, S.pairs.IsSecondJet J.1 v →
        S.targets.jetValue (Ψ (ε, J)) =ᵐ[T.volume] fun x =>
          S.equation (u + v) x - S.equation u x + h x + k v x + l ε v x := by
  obtain ⟨A, hA⟩ := exists_fixingMap hu
  obtain ⟨Ψ, hΨ, h1⟩ := exists_contDiff_sum S.targets.jetValue
    (R := fun (J : S.pairs.secondJets) v => S.pairs.IsSecondJet J.1 v)
    (contDiff_secondEquation hC hu) hN hN'
    (fun J v hJ => coeFn_jetValue_secondEquation hC hu hJ) hA hK hk hl
  refine ⟨Ψ, hΨ, fun ε J v hJ => (h1 ε J v hJ).trans (.of_forall fun x => ?_)⟩
  refine congrArg (· + h x + k v x + l ε v x) ?_
  exact sub_right_comm _ _ _ |>.trans (congrArg (· - _) (add_sub_cancel_right _ _))

end FurtherProofs.MonopoleKnot.SpincBundle
