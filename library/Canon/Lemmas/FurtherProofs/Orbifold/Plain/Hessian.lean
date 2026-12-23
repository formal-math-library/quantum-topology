/-
Regular perturbations over manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Terms

/-!
# The extended Hessian over manifolds and orbifolds

If an orbifold of dimension three with a bundle is a manifold with a bundle, then the extended
Hessians of the perturbations of the Chern-Simons function are the same.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.hessian_sectionEquiv`
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isRegular_ofTerm`: **regular perturbations** over
  the manifold are regular over the orbifold.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (hessianBracket hessianMap)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace I N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The pairs of a section and a one-form. -/
theorem pairs {n : ℕ} {T : MetricFrame I N n} {S : InstantonKnot.MetricFrame I N n} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G) :
    (F.prod F.forms).IsPlain (G.prod G.forms) where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet hy := by
    have := FiniteDimensional.complete ℝ E
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    exact ⟨j, h1, h2, h3, h4.prod h4.forms⟩
  regular_eq := h.regular_eq

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {S : InstantonKnot.MetricFrame I N 3}
  {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
  (h : F.toMetricBundle.IsPlain G.toMetricBundle)
include h

omit [CompactSpace N] [T2Space N] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [I.Boundaryless] in
theorem imaginaryPairs : F.imaginaryPairs.IsPlain G.imaginaryPairs := h.pairs.restrict _ _

/-- **The extended Hessians** are the same. -/
theorem hessian_sectionEquiv (P : InstantonKnot.SliceTerm G) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    P.hessian (h.isConnection_iff.1 hA) (h.imaginaryPairs.sectionEquiv u) =
      h.imaginaryPairs.sectionEquiv ((h.ofTerm P).hessian hA u) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext (congrArg₂ (· + ·)
    ((InstantonKnot.QuaternionBundle.coe_hessian (h.isConnection_iff.1 hA).1 _ x).trans
      (Eq.trans ?_ (QuaternionBundle.coe_hessian hA.1 u x).symm)) ?_)
  · refine congrArg (· + hessianBracket (A x) (u x).1) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (hessianMap i) (congrFun (h.pairs.deriv_eq
      ((MetricBundle.isSmooth_restrict _).1 u.isSmooth) i) x).symm
  · exact congrArg (fun a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => WithLp.toLp 2 ((0 : ℍ[ℝ]), a x))
      (h.ofTerm_deriv P A fun y => (u y).1.snd).symm

/-- **Regular perturbations** over the manifold are regular over the orbifold. -/
theorem isRegular_ofTerm {P : InstantonKnot.SliceTerm G} (hP : P.IsRegular) :
    (h.ofTerm P).IsRegular := fun A hA u hu => by
  have hA' : P.IsCritical A := (h.isCritical_iff fun A _ => h.ofTerm_toFun P A).1 hA
  refine h.imaginaryPairs.sectionEquiv.injective ((hP A hA' _ ?_).trans (map_zero _).symm)
  rw [h.hessian_sectionEquiv P hA.1, hu, map_zero]

end FurtherProofs.Orbifold.MetricBundle.IsPlain
