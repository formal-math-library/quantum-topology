/-
The function spaces of slices for the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Slice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Embedding
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Jets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction

/-!
# Function spaces for slices of monopoles

The perturbed Seiberg-Witten equations with gauge fixing are differentiable on the variations of
class `L²_2`, with values of class `L²_1`.  So these are the function spaces of slices.  For the
metrics of a family the inner products of variations are those of their images under a continuous
family of maps, which commutes with gauge transformations.

## Main definitions

* `FurtherProofs.MonopoleKnot.stretchMap`: a pair at a point in the frames of another metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.sliceSpaces`: the function spaces.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.inner_embedding`: inner products for another metric.
* `FurtherProofs.MonopoleKnot.SpincBundle.embedding_turnLp`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Linear maps act on the form and on the spinor of a pair. -/
private def pairMap (A : (PiLp 2 fun _ : Fin 4 => ℝ) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℝ)
    (B : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : PairSpace →L[ℝ] PairSpace :=
  (prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L A.prodMap B ∘L
    (prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A pair at a point in the frames of another metric. -/
def stretchMap (G : T.Stretch) (x : M) : PairSpace →L[ℝ] PairSpace :=
  pairMap (G.componentMap ℝ x) (.id ℝ _)

theorem stretchMap_apply (G : T.Stretch) (u : M → PairSpace) (x : M) :
    stretchMap G x (u x) = stretchPair G u x :=
  congrArg (fun a => toLp 2 (a, (u x).snd)) (G.componentMap_apply (fun y => (u y).fst) x)

/-- Gauge transformations act on the spinor. -/
theorem stretchMap_turnPair (G : T.Stretch) (z : ℂ) (x : M) (p : PairSpace) :
    stretchMap G x (turnPair z p) = turnPair z (stretchMap G x p) := rfl

namespace SpincBundle

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] (S : SpincBundle T) {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}
  (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
  (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)

include hG hK h1

omit S in
private theorem exists_embedding : ∃ e : Λ → Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume,
    Continuous e ∧ (∀ l, Function.Injective (e l)) ∧
      (∀ l f, e l f =ᵐ[T.volume] fun x => √((G l).toFun x).det⁻¹ • stretchMap (G l) x (f x)) ∧
        ∀ l f g, ⟪e l f, e l g⟫ =
          ∫ x, ⟪stretchMap (G l) x (f x), stretchMap (G l) x (g x)⟫ ∂(T.stretch (G l)).volume :=
  hG.exists_embedding hK h1 (b := pairMap 0 (.id ℝ _))
    (c := fun i j => pairMap (MetricFrame.entryMap ℝ i j) 0)
    (fun l x => by
      ext1 p
      refine ofLp_injective 2 (Prod.ext ?_ ?_)
      · simp [stretchMap, pairMap, MetricFrame.Stretch.componentMap_eq_sum, Prod.fst_sum]
      · simp [stretchMap, pairMap, Prod.snd_sum])
    fun l x p q h => ofLp_injective 2 (Prod.ext
      ((G l).injective_componentMap ℝ x (congrArg WithLp.fst h))
      (show (stretchMap (G l) x p).snd = (stretchMap (G l) x q).snd from congrArg _ h))

/-- **The function spaces of slices** for the metrics of a family. -/
def sliceSpaces : SliceSpaces S.theory Λ S.pairs.secondJets S.targets.jets where
  variation := S.pairs.toJet
  value := S.targets.jetValue
  embedding := (exists_embedding hG hK h1).choose
  continuous_embedding := (exists_embedding hG hK h1).choose_spec.1
  injective_embedding := (exists_embedding hG hK h1).choose_spec.2.1

theorem coeFn_embedding (l : Λ) (f : Lp PairSpace 2 T.volume) :
    (S.sliceSpaces hG hK h1).embedding l f =ᵐ[T.volume] fun x =>
      √((G l).toFun x).det⁻¹ • stretchMap (G l) x (f x) :=
  (exists_embedding hG hK h1).choose_spec.2.2.1 l f

/-- **Inner products for the metric of the parameter `l`.** -/
theorem inner_embedding (l : Λ) (f g : Lp PairSpace 2 T.volume) :
    ⟪(S.sliceSpaces hG hK h1).embedding l f, (S.sliceSpaces hG hK h1).embedding l g⟫ =
      ∫ x, ⟪stretchMap (G l) x (f x), stretchMap (G l) x (g x)⟫ ∂(T.stretch (G l)).volume :=
  (exists_embedding hG hK h1).choose_spec.2.2.2 l f g

/-- **Gauge transformations** commute with the change of the metric. -/
theorem embedding_turnLp (l : Λ) (g : boundedGaugeGroup T) (f : Lp PairSpace 2 T.volume) :
    (S.sliceSpaces hG hK h1).embedding l (turnLp g f) =
      turnLp g ((S.sliceSpaces hG hK h1).embedding l f) := by
  refine Lp.ext ?_
  filter_upwards [S.coeFn_embedding hG hK h1 l (turnLp g f), S.coeFn_embedding hG hK h1 l f,
    coeFn_turnLp g f, coeFn_turnLp g ((S.sliceSpaces hG hK h1).embedding l f)] with x h2 h3 h4 h5
  rw [h2, h4, h5, h3, map_smul, stretchMap_turnPair]

end SpincBundle

end FurtherProofs.MonopoleKnot
