/-
The function spaces of slices for the instanton equation, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FormAction
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Embedding

/-!
# Function spaces for slices over orbifolds

The equation of anti-self-duality with gauge fixing is differentiable on the variations of class
`L²_1`.  So these are the function spaces of slices.  For the metrics of a family the inner products
of variations are those of their images under a continuous family of maps, which commutes with gauge
transformations.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.sliceSpaces`: the function spaces.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.inner_embedding`: inner products for another
  metric.
* `FurtherProofs.Orbifold.QuaternionBundle.embedding_conjugateLp`: gauge transformations.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
  (ImaginaryForm conjugate imaginary imaginaryPart re_toForm toForm toForm_conjugate
  toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4}

namespace MetricFrame.Stretch

variable (G : T.Stretch)

/-- The components of a one-form with imaginary values along the frame of another metric. -/
def formMap (x : M) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
  imaginaryPart ∘L G.componentMap ℍ[ℝ] x ∘L toForm.toContinuousLinearMap

private theorem componentMap_toForm (x : M) (a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (i : Fin 4) :
    G.componentMap ℍ[ℝ] x a i = ∑ j, G.toFun x i j • a j := by
  simp [componentMap]

theorem toForm_formMap (x : M) (a : ImaginaryForm 4) :
    toForm (G.formMap x a) = G.componentMap ℍ[ℝ] x (toForm a) :=
  toForm_imaginaryPart fun i => by
    show G.componentMap ℍ[ℝ] x (toForm a) i ∈ imaginary
    rw [componentMap_toForm]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (re_toForm a j)

/-- Conjugation acts on the values of a one-form. -/
theorem formMap_conjugate (u : M → ℍ[ℝ]) (x : M) (a : ImaginaryForm 4) :
    G.formMap x (conjugate u x a) = conjugate u x (G.formMap x a) :=
  toForm.injective <| PiLp.ext fun i => by
    rw [toForm_formMap, toForm_conjugate, toForm_conjugate, toForm_formMap]
    show G.componentMap ℍ[ℝ] x _ i = u x * G.componentMap ℍ[ℝ] x (toForm a) i * (u x)⁻¹
    rw [componentMap_toForm, componentMap_toForm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    rfl

end MetricFrame.Stretch

namespace QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (F : QuaternionBundle T) {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {G : Λ → T.Stretch}
  (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
  (h1 : ∀ l, ∀ x ∉ K, (G l).toFun x = 1)

include hG hK h1

omit F in
private theorem exists_embedding [I.Boundaryless] : ∃ e : Λ → Lp (ImaginaryForm 4) 2 T.volume →L[ℝ]
    Lp (ImaginaryForm 4) 2 T.volume, Continuous e ∧ (∀ l, Function.Injective (e l)) ∧
      (∀ l f, e l f =ᵐ[T.volume] fun x => √((G l).toFun x).det⁻¹ • (G l).formMap x (f x)) ∧
        ∀ l f g, ⟪e l f, e l g⟫ =
          ∫ x, ⟪(G l).formMap x (f x), (G l).formMap x (g x)⟫ ∂(T.stretch (G l)).volume :=
  hG.exists_embedding hK h1 (b := 0) (c := fun i j =>
      imaginaryPart ∘L InstantonKnot.MetricFrame.entryMap ℍ[ℝ] i j ∘L toForm.toContinuousLinearMap)
    (fun l x => by
      ext1 a
      simp [MetricFrame.Stretch.formMap, MetricFrame.Stretch.componentMap_eq_sum, map_sum])
    fun l x a b h => toForm.injective ((G l).injective_componentMap ℍ[ℝ] x (by
      rw [← MetricFrame.Stretch.toForm_formMap, ← MetricFrame.Stretch.toForm_formMap, h]))

/-- **The function spaces of slices** for the metrics of a family. -/
def sliceSpaces [I.Boundaryless] :
    SliceSpaces F.theory Λ F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) where
  variation := .id ℝ _
  value := .id ℝ _
  embedding := (exists_embedding hG hK h1).choose
  continuous_embedding := (exists_embedding hG hK h1).choose_spec.1
  injective_embedding := (exists_embedding hG hK h1).choose_spec.2.1

theorem coeFn_embedding [I.Boundaryless] (l : Λ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
    (F.sliceSpaces hG hK h1).embedding l f =ᵐ[T.volume] fun x =>
      √((G l).toFun x).det⁻¹ • (G l).formMap x (f x) :=
  (exists_embedding hG hK h1).choose_spec.2.2.1 l f

/-- **Inner products for the metric of the parameter `l`.** -/
theorem inner_embedding [I.Boundaryless] (l : Λ) (f g : Lp (ImaginaryForm 4) 2 T.volume) :
    ⟪(F.sliceSpaces hG hK h1).embedding l f, (F.sliceSpaces hG hK h1).embedding l g⟫ =
      ∫ x, ⟪(G l).formMap x (f x), (G l).formMap x (g x)⟫ ∂(T.stretch (G l)).volume :=
  (exists_embedding hG hK h1).choose_spec.2.2.2 l f g

/-- **Gauge transformations** commute with the change of the metric. -/
theorem embedding_conjugateLp [I.Boundaryless] (l : Λ) (g : F.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 T.volume) : (F.sliceSpaces hG hK h1).embedding l (conjugateLp g f) =
      conjugateLp g ((F.sliceSpaces hG hK h1).embedding l f) := by
  refine Lp.ext ?_
  filter_upwards [F.coeFn_embedding hG hK h1 l (conjugateLp g f), F.coeFn_embedding hG hK h1 l f,
    coeFn_conjugateLp g f, coeFn_conjugateLp g ((F.sliceSpaces hG hK h1).embedding l f)]
    with x h2 h3 h4 h5
  rw [h2, h4, h5, h3, map_smul, MetricFrame.Stretch.formMap_conjugate]

end QuaternionBundle

end FurtherProofs.Orbifold
