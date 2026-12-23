/-
Smooth pairs over a framed three-manifold as sections of a metric bundle.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PairFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.FrameBundle

/-!
# Smooth pairs as sections of a metric bundle

A frame of a three-manifold gives a metric and a trivial bundle of quaternion algebras.  The pairs
of a function and a form are the smooth sections of a metric bundle, and the extended Hessian of the
trivial connection is the operator with a parallel symbol.

## Main definitions

* `FarTopology.InstantonClosed.framedBundle e`: the trivial bundle.
* `FarTopology.InstantonClosed.pairSections e`: the pairs as sections.

## Main result

* `FarTopology.InstantonClosed.neg_operator_pairSections`: the extended Hessian.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory InstantonFloer.Closed
open FurtherProofs.InstantonKnot

noncomputable section

namespace FarTopology.InstantonClosed

/-- Four imaginary quaternions as a value of a function, with the other sign, and one of a form. -/
def pairValue : imaginaryValues ≃ₗᵢ[ℝ] pairsIn imaginary (valuesIn 3 imaginary) where
  toFun p := ⟨WithLp.toLp 2 (-p.1 0, WithLp.toLp 2 fun a => p.1 a.succ),
    neg_mem (p.2 0), fun a => p.2 a.succ⟩
  invFun q := ⟨WithLp.toLp 2 (Fin.cons (-q.1.fst) q.1.snd), Fin.cases (neg_mem q.2.1) q.2.2⟩
  map_add' p q := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (neg_add _ _) rfl))
  map_smul' c p := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (smul_neg c _).symm rfl))
  left_inv p := Subtype.ext (PiLp.ext (Fin.cases (neg_neg _) fun _ => rfl))
  right_inv q := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (neg_neg _) rfl))
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    refine (WithLp.prod_norm_sq_eq_of_L2 _).trans ?_
    refine Eq.trans ?_ (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℍ[ℝ]) p.1).symm
    rw [Fin.sum_univ_succ]
    exact congrArg₂ (· + ·) (congrArg (· ^ 2) (norm_neg _)) (PiLp.norm_sq_eq_of_L2 _ _)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The trivial bundle of quaternion algebras over a manifold with the metric of a frame. -/
def framedBundle : QuaternionBundle (MetricFrame.ofFrame e.isFrame) := .trivial _

/-- The one gauge of the bundle changes nothing. -/
theorem turn_framedBundle (x : M) (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    (framedBundle e).imaginaryPairs.turn () x p = p := by
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_)))
  show ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j • p.1.snd j = p.1.snd i
  simp [Matrix.one_apply]

/-- The smooth sections are the smooth functions. -/
theorem isSmooth_framedBundle {f : M → pairsIn imaginary (valuesIn 3 imaginary)} :
    (framedBundle e).imaginaryPairs.IsSmooth f ↔
      ContMDiff (𝓡 3) 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞ f := by
  have h : (framedBundle e).imaginaryPairs.read () f = f :=
    funext fun x => turn_framedBundle e x (f x)
  exact ⟨fun hf => contMDiffOn_univ.1 (h ▸ hf ()), fun hf k => h.symm ▸ hf.contMDiffOn⟩

/-- The symbol of the extended Hessian, with the sign of its values in `pairValue`. -/
def framedSymbol (i : Fin 3) : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ]
    pairsIn imaginary (valuesIn 3 imaginary) :=
  -(hessianSymbol ℍ[ℝ] i).restrict (QuaternionBundle.hessianSymbol_mem i)

/-- The symbol is skew. -/
theorem inner_framedSymbol (i : Fin 3) (p q : pairsIn imaginary (valuesIn 3 imaginary)) :
    ⟪framedSymbol i p, q⟫ = -⟪p, framedSymbol i q⟫ := by
  show ⟪-hessianMap i p.1, q.1⟫ = -⟪p.1, -hessianMap i q.1⟫
  rw [inner_neg_left, inner_neg_right, inner_hessianMap]

/-- The Clifford relations. -/
theorem framedSymbol_framedSymbol (i j : Fin 3) (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    framedSymbol i (framedSymbol j p) + framedSymbol j (framedSymbol i p) =
      (if i = j then (-2 : ℝ) else 0) • p := by
  refine Subtype.ext ?_
  show -hessianMap i (-hessianMap j p.1) + -hessianMap j (-hessianMap i p.1) =
    (if i = j then (-2 : ℝ) else 0) • p.1
  rw [map_neg, neg_neg, map_neg, neg_neg, hessianMap_hessianMap]

/-- The symbol is parallel. -/
theorem isParallelSymbol_framedBundle : IsParallelSymbol (framedBundle e).imaginaryPairs
    (framedBundle e).imaginaryPairs framedSymbol where
  turn hk i p := by
    have h := (framedBundle e).isParallelSymbol_imaginaryPairs.turn hk i p
    simp only [framedSymbol, _root_.neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib]
    exact congrArg _ h
  form hk i j p := by
    have h := (framedBundle e).isParallelSymbol_imaginaryPairs.form hk i j p
    simp only [framedSymbol, _root_.neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib]
    rw [sub_neg_eq_add, neg_add_eq_sub]
    exact (congrArg _ h).trans (neg_sub _ _)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Smooth pairs are the sections** of the bundle. -/
def pairSections : PairFields e ≃ₗᵢ[ℝ] SmoothSection (framedBundle e).imaginaryPairs where
  toFun u := .mk _ (fun x => pairValue (u x))
    ((isSmooth_framedBundle e).2 (pairValue.contDiff.comp_contMDiff u.contMDiff))
  invFun s := .mk e.isFrame (fun x => pairValue.symm (s x))
    (pairValue.symm.contDiff.comp_contMDiff ((isSmooth_framedBundle e).1 s.isSmooth))
  map_add' u v := DFunLike.ext _ _ fun x => map_add pairValue (u x) (v x)
  map_smul' c u := DFunLike.ext _ _ fun x => map_smul pairValue c (u x)
  left_inv u := DFunLike.ext _ _ fun x => pairValue.symm_apply_apply (u x)
  right_inv s := DFunLike.ext _ _ fun x => pairValue.apply_symm_apply (s x)
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      FrameFields.inner_def]
    have h (x : M) : ⟪pairValue (u x), pairValue (u x)⟫ = ⟪u x, u x⟫ := by
      rw [real_inner_self_eq_norm_sq, pairValue.norm_map, real_inner_self_eq_norm_sq]
    exact integral_congr_ae (μ := frameVolume e.toFun) (ae_of_all _ h)

/-- **The extended Hessian** of the trivial connection is the operator with this symbol. -/
theorem neg_operator_pairSections (h0 : IsConnection (0 : Form M)) (u : PairFields e) :
    (-(isParallelSymbol_framedBundle e).operator) (pairSections e u) =
      pairSections e (extendedHessianEnd h0 u) := by
  have hQ : (framedBundle e).forms.IsSmooth 0 := MetricBundle.isSmooth_zero
  have h1 : (-(isParallelSymbol_framedBundle e).operator) (pairSections e u) =
      (framedBundle e).hessian hQ (pairSections e u) := by
    rw [QuaternionBundle.hessian_eq_operator]
    refine DFunLike.ext _ _ fun x => ?_
    rw [IsParallelSymbol.operator_apply]
    refine (congrArg Neg.neg ((isParallelSymbol_framedBundle e).operator_apply _ x)).trans ?_
    simp only [framedSymbol, _root_.neg_apply, Finset.sum_neg_distrib, neg_neg]
  rw [h1]
  have hs : (framedBundle e).forms.IsSmooth fun x => (pairSections e u x).1.snd :=
    (QuaternionBundle.isSmooth_imaginaryPairs.1 (pairSections e u).isSmooth).2
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext
    fun i => ?_)))
  · refine (QuaternionBundle.hessian_fst hQ _ x).trans ?_
    have h2 := divergence_ofFrame e.isFrame (hs.isDiffAt x)
    have h3 := congrArg (fun v : Pair M => v.1 x) (toPair_extendedHessianEnd h0 u)
    refine (congrArg (· + _) h2).trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg h3).symm
    simp only [extendedHessian, covAdjoint, neg_neg, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero, sub_self, add_zero, PiLp.zero_apply, Finset.sum_const_zero]
    rfl
  · refine (QuaternionBundle.hessian_snd hQ _ x i).trans ?_
    have h2 := extDeriv_ofFrame e.isFrame (hs.isDiffAt x) (i + 1) (i + 2)
    have h3 := congrArg (fun v : Pair M => v.2 i x) (toPair_extendedHessianEnd h0 u)
    refine Eq.trans ?_ h3.symm
    have h4 : (framedBundle e).deriv i (fun y => (pairSections e u y).1.fst) x =
        -e.deriv i (toPair u).1 x := by
      refine (MetricBundle.deriv_neg (F := (framedBundle e).toMetricBundle)
        (f := (toPair u).1) ?_).trans (congrArg Neg.neg (MetricBundle.deriv_trivial i _ x))
      exact (isSmoothPair_toPair u).1.mdifferentiableAt (by simp)
    rw [QuaternionBundle.covExtDeriv_zero, QuaternionBundle.covForm_apply, h4]
    refine (congrArg (· - _) h2).trans ?_
    simp only [extendedHessian, covDeriv, starCovCurl, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero, sub_self, add_zero, sub_zero, PiLp.zero_apply, sub_neg_eq_add]
    exact add_comm _ _

end FarTopology.InstantonClosed
