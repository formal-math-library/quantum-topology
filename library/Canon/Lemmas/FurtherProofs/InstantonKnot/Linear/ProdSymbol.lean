/-
Sums of symbols of operators of first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Symbol

/-!
# Sums of symbols

Two operators of first order between metric bundles give an operator between the sums of the
bundles.  Its symbol is of Dirac type or parallel if both symbols are so.

## Main definition

* `FurtherProofs.InstantonKnot.prodSymbol`: the sum of two symbols.

## Main results

* `FurtherProofs.InstantonKnot.isDiracSymbol_prodSymbol`: symbols of Dirac type.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.prod`: parallel symbols.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  {γ : Fin n → V →L[ℝ] W} {γ' : Fin n → V' →L[ℝ] W'}

/-- The sum of two symbols. -/
def prodSymbol (γ : Fin n → V →L[ℝ] W) (γ' : Fin n → V' →L[ℝ] W') (i : Fin n) :
    WithLp 2 (V × V') →L[ℝ] WithLp 2 (W × W') :=
  (prodContinuousLinearEquiv 2 ℝ W W').symm ∘L (γ i).prodMap (γ' i) ∘L
    prodContinuousLinearEquiv 2 ℝ V V'

theorem prodSymbol_apply (γ : Fin n → V →L[ℝ] W) (γ' : Fin n → V' →L[ℝ] W') (i : Fin n)
    (p : WithLp 2 (V × V')) : prodSymbol γ γ' i p = toLp 2 (γ i p.fst, γ' i p.snd) := rfl

/-- The sum of symbols of Dirac type. -/
theorem isDiracSymbol_prodSymbol (h : PropertyP.IsDiracSymbol γ) (h' : PropertyP.IsDiracSymbol γ') :
    PropertyP.IsDiracSymbol (prodSymbol γ γ') where
  inner_add_inner i j p q := by
    have h1 := h.inner_add_inner i j p.fst q.fst
    have h2 := h'.inner_add_inner i j p.snd q.snd
    have h3 : ⟪p, q⟫ = ⟪p.fst, q.fst⟫ + ⟪p.snd, q.snd⟫ := prod_inner_apply p q
    have h4 (i j : Fin n) : ⟪prodSymbol γ γ' i p, prodSymbol γ γ' j q⟫ =
        ⟪γ i p.fst, γ j q.fst⟫ + ⟪γ' i p.snd, γ' j q.snd⟫ := prod_inner_apply _ _
    rw [h3, h4, h4]
    split_ifs at h1 h2 ⊢ <;> linarith
  surjective i q := by
    obtain ⟨p, hp⟩ := h.surjective i q.fst
    obtain ⟨p', hp'⟩ := h'.surjective i q.snd
    exact ⟨toLp 2 (p, p'), ofLp_injective 2 (Prod.ext hp hp')⟩

private theorem sum_smul_toLp (c : Fin n → ℝ) (v : Fin n → W) (v' : Fin n → W') :
    (toLp 2 (∑ m, c m • v m, ∑ m, c m • v' m) : WithLp 2 (W × W')) =
      ∑ m, c m • toLp 2 (v m, v' m) :=
  ofLp_injective 2 (Prod.ext
    (map_sum (fstL 2 ℝ W W') (fun m => c m • toLp 2 (v m, v' m)) Finset.univ).symm
    (map_sum (sndL 2 ℝ W W') (fun m => c m • toLp 2 (v m, v' m)) Finset.univ).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M n} [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {G : MetricBundle T W} {G' : MetricBundle T W'}

/-- **The sum of parallel symbols is parallel.** -/
theorem IsParallelSymbol.prod (h : IsParallelSymbol F G γ) (h' : IsParallelSymbol F' G' γ') :
    IsParallelSymbol (F.prod F') (G.prod G') (prodSymbol γ γ') where
  turn hk i p := (congrArg (toLp 2) (Prod.ext (h.turn hk i p.fst)
    (h'.turn hk i p.snd))).trans (sum_smul_toLp _ _ _)
  form {k x} hk i j p := (congrArg (toLp 2) (Prod.ext (h.form hk i j p.fst)
    (h'.form hk i j p.snd))).trans
      (congrArg (prodSymbol γ γ' j ((F.prod F').form k i x p) - ·) (sum_smul_toLp _ _ _))

end FurtherProofs.InstantonKnot
