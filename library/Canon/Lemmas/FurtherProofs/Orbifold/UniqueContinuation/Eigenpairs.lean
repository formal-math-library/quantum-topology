/-
Unique continuation for eigenvectors of the extended Hessian over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Class
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Jets

/-!
# Eigenvectors of the Hessian which vanish over an open set

The extended Hessian of the Chern-Simons function over a closed orbifold of dimension three is an
operator of Dirac type.  So its eigenvectors are zero if they vanish over an open set.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.eq_zero_of_hessian_eq_smul`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (hessianMap hessianMap_hessianMap hessianSymbol inner_hessianMap
  isDiracSymbol_of_skew)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X] [T2Space X]
  [PreconnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Eigenvectors of the extended Hessian** are zero if they vanish over an open set. -/
theorem eq_zero_of_hessian_eq_smul (hA : F.forms.IsSmooth A)
    {u : SmoothSection F.imaginaryPairs} {r : ℝ} (hu : F.hessian hA u = r • u) {V : Set X}
    (hV : IsOpen V) (hne : V.Nonempty) (h0 : ∀ x ∈ V, u x = 0) : u = 0 := by
  set Q := F.recentre hA
  have hs : (Q.prod Q.forms).IsSmooth fun x => (u x).1 := MetricBundle.isSmooth_prod.2
    (isSmooth_imaginaryPairs.1 ((isSmooth_imaginaryPairs_recentre hA).2 u.isSmooth))
  have hγ : PropertyP.IsDiracSymbol (hessianSymbol ℍ[ℝ]) :=
    isDiracSymbol_of_skew inner_hessianMap hessianMap_hessianMap
  have h1 (x : X) : ∑ i, hessianMap i ((Q.prod Q.forms).deriv i (fun y => (u y).1) x) =
      r • (u x).1 := by
    refine Eq.trans (WithLp.ofLp_injective 2 (Prod.ext ?_ (PiLp.ext fun i => ?_)))
      (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1) hu)
    · exact ((sum_hessianMap_fst (hs.isDiffAt x)).trans (divergence_recentre hA _ x)).trans
        (hessian_fst hA u x).symm
    · exact ((sum_hessianMap_snd (hs.isDiffAt x) i).trans (congrArg₂ (· - ·)
        (extDeriv_recentre hA _ _ _ x) (deriv_recentre hA i _ x))).trans
          (hessian_snd hA u x i).symm
  have h2 := hs.isLocalJet.ae_eq_zero hγ (isParallelSymbol_hessianSymbol Q.toMetricBundle)
    isOpen_univ isPreconnected_univ (B := fun _ => -r • .id ℝ _)
    (fun k p => contMDiffOn_const.congr (f := fun _ => -r • p) fun v _ => by simp)
    (.of_forall fun x _ => (congrArg (· + _) (h1 x)).trans (by simp)) hV (by rwa [univ_inter])
    (.of_forall fun x hx => congrArg Subtype.val (h0 x hx))
  exact DFunLike.ext _ _ fun x => Subtype.ext (MetricBundle.eqOn_of_ae_eq (g := fun _ => 0)
    isOpen_univ (fun x _ => hs.isSmoothAt x) (fun x _ => MetricBundle.isSmooth_zero.isSmoothAt x)
    h2 (mem_univ x))

end FurtherProofs.Orbifold.QuaternionBundle
