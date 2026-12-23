/-
Operators on a sum of two bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ProdSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SumPieces

/-!
# Sums of bundles and operators

An operator on a sum of two bundles is a direct sum if its symbol and its part of order zero are.
We show this for operators of Dirac type and for the operators which belong to all metrics.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {F : MetricBundle T V} {F' : MetricBundle T V'}

/-- An operator on a sum which acts on both parts is a direct sum. -/
private theorem comp_prodJets_symm {D : (F.prod F').jets →L[ℝ] Lp (WithLp 2 (W × W')) 2 T.volume}
    {D₁ : F.jets →L[ℝ] Lp W 2 T.volume} {D₂ : F'.jets →L[ℝ] Lp W' 2 T.volume}
    (h₁ : ∀ J, (fstL 2 ℝ W W').compLpL 2 T.volume (D J) = D₁ (prodJets F F' J).1)
    (h₂ : ∀ J, (sndL 2 ℝ W W').compLpL 2 T.volume (D J) = D₂ (prodJets F F' J).2) :
    (lpProd W W' T.volume).toContinuousLinearMap ∘L D ∘L
      (prodJets F F').symm.toContinuousLinearMap = D₁.prodMap D₂ :=
  ContinuousLinearMap.ext fun v => by
    obtain ⟨J, rfl⟩ := (prodJets F F').surjective v
    have h : (prodJets F F').symm (prodJets F F' J) = J := (prodJets F F').symm_apply_apply J
    refine (congrArg (fun K => lpProd W W' T.volume (D K)) h).trans (Prod.ext (h₁ J) (h₂ J))

section Metric

variable {a : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
  {a' : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V') →L[ℝ] W'}
  {b : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => WithLp 2 (V × V')) →L[ℝ]
    WithLp 2 (W × W')} {ha : Continuous a} {ha' : Continuous a'} {hb : Continuous b}

/-- **Operators on a sum for all metrics** are direct sums if their symbols are. -/
theorem metricOperator_prod
    (h : ∀ m v, (b m v).fst = a m (mapForm n (fstL 2 ℝ V V').toLinearMap v))
    (h' : ∀ m v, (b m v).snd = a' m (mapForm n (sndL 2 ℝ V V').toLinearMap v)) (G : T.Metric) :
    (lpProd W W' T.volume).toContinuousLinearMap ∘L (F.prod F').metricOperator hb G ∘L
      (prodJets F F').symm.toContinuousLinearMap =
        (F.metricOperator ha G).prodMap (F'.metricOperator ha' G) := by
  refine comp_prodJets_symm (fun J => Lp.ext ?_) fun J => Lp.ext ?_
  · filter_upwards [(fstL 2 ℝ W W').coeFn_compLpL (p := 2) ((F.prod F').metricOperator hb G J),
      coeFn_fieldMulL (G.memLp hb T.volume) ((F.prod F').jetGradient J),
      coeFn_fieldMulL (G.memLp ha T.volume) (F.jetGradient (prodJets F F' J).1),
      coeFn_jetGradient_mapJets (isParallel_fstL (F := F) (F' := F')) J] with x h1 h2 h3 h4
    refine h1.trans ((congrArg WithLp.fst h2).trans ((h _ _).trans (Eq.trans ?_ h3.symm)))
    exact congrArg (a (G.toFun x)) h4.symm
  · filter_upwards [(sndL 2 ℝ W W').coeFn_compLpL (p := 2) ((F.prod F').metricOperator hb G J),
      coeFn_fieldMulL (G.memLp hb T.volume) ((F.prod F').jetGradient J),
      coeFn_fieldMulL (G.memLp ha' T.volume) (F'.jetGradient (prodJets F F' J).2),
      coeFn_jetGradient_mapJets (isParallel_sndL (F := F) (F' := F')) J] with x h1 h2 h3 h4
    refine h1.trans ((congrArg WithLp.snd h2).trans ((h' _ _).trans (Eq.trans ?_ h3.symm)))
    exact congrArg (a' (G.toFun x)) h4.symm

end Metric

section Dirac

variable {γ : Fin n → V →L[ℝ] W} {γ' : Fin n → V' →L[ℝ] W'}
  {B : Lp (WithLp 2 (V × V')) 2 T.volume →L[ℝ] Lp (WithLp 2 (W × W')) 2 T.volume}
  {B₁ : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume} {B₂ : Lp V' 2 T.volume →L[ℝ] Lp W' 2 T.volume}

private theorem fst_diracOperator_zero (J : (F.prod F').jets) :
    (fstL 2 ℝ W W').compLpL 2 T.volume ((F.prod F').diracOperator (prodSymbol γ γ') 0 J) =
      F.diracOperator γ 0 (prodJets F F' J).1 := Lp.ext <| by
  filter_upwards [(fstL 2 ℝ W W').coeFn_compLpL (p := 2)
    ((F.prod F').diracOperator (prodSymbol γ γ') 0 J),
    coeFn_diracOperator_zero (γ := prodSymbol γ γ') J,
    coeFn_diracOperator_zero (γ := γ) (prodJets F F' J).1,
    coeFn_jetGradient_mapJets (isParallel_fstL (F := F) (F' := F')) J] with x h1 h2 h3 h4
  rw [h1, h2, h3, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => γ i (a i)) h4.symm

private theorem snd_diracOperator_zero (J : (F.prod F').jets) :
    (sndL 2 ℝ W W').compLpL 2 T.volume ((F.prod F').diracOperator (prodSymbol γ γ') 0 J) =
      F'.diracOperator γ' 0 (prodJets F F' J).2 := Lp.ext <| by
  filter_upwards [(sndL 2 ℝ W W').coeFn_compLpL (p := 2)
    ((F.prod F').diracOperator (prodSymbol γ γ') 0 J),
    coeFn_diracOperator_zero (γ := prodSymbol γ γ') J,
    coeFn_diracOperator_zero (γ := γ') (prodJets F F' J).2,
    coeFn_jetGradient_mapJets (isParallel_sndL (F := F) (F' := F')) J] with x h1 h2 h3 h4
  rw [h1, h2, h3, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun a => γ' i (a i)) h4.symm

/-- **Operators of Dirac type on a sum** are direct sums if their parts of order zero are. -/
theorem diracOperator_prod (h : ∀ f, lpProd W W' T.volume (B f) =
    B₁.prodMap B₂ (lpProd V V' T.volume f)) :
    (lpProd W W' T.volume).toContinuousLinearMap ∘L
      (F.prod F').diracOperator (prodSymbol γ γ') B ∘L
        (prodJets F F').symm.toContinuousLinearMap =
          (F.diracOperator γ B₁).prodMap (F'.diracOperator γ' B₂) := by
  refine comp_prodJets_symm (fun J => ?_) fun J => ?_
  · have h1 := map_add ((fstL 2 ℝ W W').compLpL 2 T.volume)
      ((F.prod F').diracOperator (prodSymbol γ γ') 0 J) (B ((F.prod F').jetValue J))
    refine (congrArg _ (diracOperator_eq_add J)).trans (h1.trans
      ((congrArg₂ (· + ·) (fst_diracOperator_zero J) (congrArg Prod.fst (h _))).trans
        (diracOperator_eq_add _).symm))
  · have h1 := map_add ((sndL 2 ℝ W W').compLpL 2 T.volume)
      ((F.prod F').diracOperator (prodSymbol γ γ') 0 J) (B ((F.prod F').jetValue J))
    refine (congrArg _ (diracOperator_eq_add J)).trans (h1.trans
      ((congrArg₂ (· + ·) (snd_diracOperator_zero J) (congrArg Prod.snd (h _))).trans
        (diracOperator_eq_add _).symm))

end Dirac

end FurtherProofs.InstantonKnot.MetricBundle
