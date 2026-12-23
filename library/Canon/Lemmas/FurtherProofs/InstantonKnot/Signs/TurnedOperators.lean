/-
Automorphisms of the fibres and operators of first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.AllMetrics

/-!
# Automorphisms of the fibres and operators of first order

If automorphisms of the fibres commute with the symbol of an operator of first order, they commute
with the operator up to a term of order zero.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_metricOperator_eq`.
-/

open scoped Manifold ContDiff ENNReal
open MeasureTheory

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {a : Matrix (Fin n) (Fin n) ℝ → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

/-- **Automorphisms of the fibres** change an operator of first order by a term of order zero. -/
theorem exists_metricOperator_eq (F : MetricBundle T V) (ha : Continuous a) (G : T.Metric)
    {φ : F.jets →L[ℝ] F.jets} {b : Lp W 2 T.volume →L[ℝ] Lp W 2 T.volume} {A : M → V →L[ℝ] V}
    {B : M → W →L[ℝ] W} {C : M → V →L[ℝ] PiLp 2 fun _ : Fin n => V} (hC : MemLp C ∞ T.volume)
    (hφ : ∀ (J : F.jets) w, F.IsJet J.1 w → F.IsJet (φ J).1 fun x => A x (w x))
    (hb : ∀ f, b f =ᵐ[T.volume] fun x => B x (f x))
    (h : ∀ w, F.IsSmooth w → ∀ x, a (G.toFun x) (F.gradient (fun y => A y (w y)) x) =
      B x (a (G.toFun x) (F.gradient w x + C x (w x)))) :
    ∃ R : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, ∀ J,
      F.metricOperator ha G (φ J) = b (F.metricOperator ha G J + R (F.jetValue J)) := by
  have hG : MemLp (fun x => a (G.toFun x)) ∞ T.volume :=
    G.memLp (a := a) ha T.volume
  refine ⟨fieldMulL T.volume _ hG ∘L fieldMulL T.volume _ hC, jets_induction
    (isClosed_eq (by fun_prop) (by fun_prop)) fun J w _ hJ => Lp.ext ?_⟩
  filter_upwards [coeFn_fieldMulL hG (F.jetGradient (φ J)), coeFn_fieldMulL hG (F.jetGradient J),
    coeFn_fieldMulL hG (fieldMulL T.volume _ hC (F.jetValue J)), coeFn_fieldMulL hC (F.jetValue J),
    hb (F.metricOperator ha G J + fieldMulL T.volume _ hG (fieldMulL T.volume _ hC (F.jetValue J))),
    (hφ J w hJ).snd_ae_eq, hJ.snd_ae_eq, hJ.fst_ae_eq, Lp.coeFn_add (F.metricOperator ha G J)
      (fieldMulL T.volume _ hG (fieldMulL T.volume _ hC (F.jetValue J)))]
    with x h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine h2.trans ((congrArg _ h7).trans ((h w hJ.isSmooth x).trans
    (Eq.trans (congrArg _ ?_) h6.symm)))
  rw [map_add]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) h10.symm
  · exact (congrArg _ h8.symm).trans h3.symm
  · exact (congrArg _ ((congrArg _ h9.symm).trans h5.symm)).trans h4.symm

end FurtherProofs.InstantonKnot.MetricBundle
