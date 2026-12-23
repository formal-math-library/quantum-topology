/-
Banach models of the Sobolev spaces of functions on a closed manifold.
-/
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionFredholm

/-!
# Banach models of the Sobolev spaces of functions

The Sobolev space of order `k` of functions on a closed Riemannian manifold is the completion of
the smooth functions in finitely many test operators, a Banach space.  One such model is chosen
for every order.

## Main definitions

* `FurtherTheory.Faithful.SobolevModel g 𝕜 k`: the Sobolev space of order `k`.
* `FurtherTheory.Faithful.toModel g k`: smooth functions as its elements.
* `FurtherTheory.Faithful.modelExtension g k hD`: the extension of a differential operator.
-/

open Bundle Set Filter EllipticPatch Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (𝕜 : Type*) [RCLike 𝕜]

/-- Finitely many test operators on functions dominate all others. -/
theorem exists_dominatingFamily (k : ℕ) :
    ∃ Q : Σ N : ℕ, Fin N → SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k,
      ∀ P : SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k, ∃ c : ℝ, ∀ s,
        ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ a, ‖smoothFunToL2 g ((Q.2 a).1 s)‖ := by
  choose P hP _ using fun p : M => exists_patch (n := n) p univ_mem
  obtain ⟨A, -⟩ := exists_atlas_of_patches P hP
  have hA : A.Fits 𝕜 (Bundle.Trivial M 𝕜) := fun i x _ => mem_univ x
  obtain ⟨N, Q, hQ⟩ := (Atlas.measuresSobolev (𝕜 := 𝕜) g hA k).exists_dominatingFamily
  exact ⟨⟨N, Q⟩, hQ⟩

/-- The test operators of the model of order `k`. -/
def modelOperators (k : ℕ) : Σ N : ℕ, Fin N → SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k :=
  (exists_dominatingFamily g 𝕜 k).choose

/-- The Sobolev space of order `k` of functions, as a Banach space. -/
abbrev SobolevModel (k : ℕ) : Type _ :=
  finiteSobolevModel g (modelOperators g 𝕜 k).2

instance (k : ℕ) : CompleteSpace (SobolevModel g 𝕜 k) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable {𝕜}

/-- A smooth function as an element of the Sobolev space. -/
abbrev toModel (k : ℕ) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜] SobolevModel g 𝕜 k :=
  toFiniteSobolevModel g (modelOperators g 𝕜 k).2

/-- The smooth functions are dense in the model. -/
theorem denseRange_toModel (k : ℕ) : DenseRange (toModel (𝕜 := 𝕜) g k) :=
  denseRange_toFiniteSobolevModel g _

variable (𝕜) in
/-- The model is the Sobolev space. -/
theorem exists_modelEquiv (k : ℕ) :
    ∃ e : SobolevModel g 𝕜 k ≃L[𝕜] sobolevSections g 𝕜 𝕜 (Bundle.Trivial M 𝕜) k,
      ∀ s, e (toModel g k s) = toSobolevSections g k s :=
  exists_finiteSobolevModel g _ (exists_dominatingFamily g 𝕜 k).choose_spec

variable (𝕜) in
/-- The equivalence of the model with the Sobolev space. -/
def modelEquiv (k : ℕ) :
    SobolevModel g 𝕜 k ≃L[𝕜] sobolevSections g 𝕜 𝕜 (Bundle.Trivial M 𝕜) k :=
  (exists_modelEquiv g 𝕜 k).choose

/-- The equivalence on smooth functions. -/
@[simp]
theorem modelEquiv_toModel (k : ℕ) (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    modelEquiv g 𝕜 k (toModel g k s) = toSobolevSections g k s :=
  (exists_modelEquiv g 𝕜 k).choose_spec s

/-- The inverse of the equivalence on smooth functions. -/
@[simp]
theorem modelEquiv_symm_toSobolevSections (k : ℕ)
    (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    (modelEquiv g 𝕜 k).symm (toSobolevSections g k s) = toModel g k s :=
  (modelEquiv g 𝕜 k).symm_apply_eq.2 (modelEquiv_toModel g k s).symm

/-- The smooth functions embed in the model. -/
theorem toModel_injective (k : ℕ) : Function.Injective (toModel (𝕜 := 𝕜) g k) := fun s t h =>
  toSobolevSections_injective g k (by rw [← modelEquiv_toModel, h, modelEquiv_toModel])

/-- The value of a test operator on the model, in the square integrable functions. -/
def modelComponent {k : ℕ} (P : SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k) :
    SobolevModel g 𝕜 k →L[𝕜] Lp 𝕜 2 (Riemannian.volumeMeasure g) :=
  (ContinuousLinearMap.proj P ∘L (sobolevSections g 𝕜 𝕜 (Bundle.Trivial M 𝕜) k).subtypeL) ∘L
    (modelEquiv g 𝕜 k : SobolevModel g 𝕜 k →L[𝕜] _)

/-- The value of a test operator on a smooth function. -/
@[simp]
theorem modelComponent_toModel {k : ℕ} (P : SobolevTestOperator n 𝕜 𝕜 (Bundle.Trivial M 𝕜) k)
    (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    modelComponent g P (toModel g k s) = smoothFunToL2 g (P.1 s) := by
  show (modelEquiv g 𝕜 k (toModel g k s)).1 P = _
  rw [modelEquiv_toModel]
  rfl

/-- The extension of a differential operator of order at most `m` to the models. -/
def modelExtension (k : ℕ) {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)} (hD : IsDifferentialOperator m D) :
    SobolevModel g 𝕜 (k + m) →L[𝕜] SobolevModel g 𝕜 k :=
  ((modelEquiv g 𝕜 k).symm : _ →L[𝕜] SobolevModel g 𝕜 k) ∘L sobolevExtension g k hD ∘L
    (modelEquiv g 𝕜 (k + m) : SobolevModel g 𝕜 (k + m) →L[𝕜] _)

/-- The extension on smooth functions. -/
@[simp]
theorem modelExtension_toModel (k : ℕ) {m : ℕ}
    {D : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)} (hD : IsDifferentialOperator m D)
    (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    modelExtension g k hD (toModel g (k + m) s) = toModel g k (D s) := by
  simp [modelExtension]

end FurtherTheory.Faithful

end
