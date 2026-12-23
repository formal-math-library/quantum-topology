/-
The integral identity of the kernel along one section.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Codifferential
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Extension
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.KernelOn
import Canon.Lemmas.Gauge.CurvatureEquivariant

/-!
# The integral identity along sections

An equivariant family that gives `d* Δ⁻¹` at the points of one section, paired with the points of
one choice of points of the bundle, gives it at every point over the same set and for every
choice: the pairing depends on the point over `x` only through the adjoint action on the vector
it is contracted with, and not on the point over `y` at all.

## Main results

* `Gauge.AxelrodSinger.kernelPairing_smul_smul`: the pairing at translated points.
* `Gauge.AxelrodSinger.isIntegralOverConfigurations_of_section`: the reduction.
-/

open MulOpposite Set Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E} {U V : Set M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace H' P.E] [IsManifold I' ∞ P.E] [FiniteDimensional ℝ E]
  [T2Space G] [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- At translated points the pairing of an equivariant kernel with an equivariant form is the
pairing at the points themselves, contracted with the image of the vector. -/
theorem kernelPairing_smul_smul {k : ℕ}
    {ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hψ : ∀ (b : G) (q : P.E) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin 3)),
      ψ (op b • q) v = LieGroup.adjoint I G b⁻¹ (ψ q v))
    (a b : G) (p q : P.E)
    (hL : ∀ (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
      L (op a • p) (op b • q) u ξ ζ =
        L p q u (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ (op a • p) (op b • q) ξ v w =
      kernelPairing L ψ p q (LieGroup.adjoint I G a ξ) v w := by
  have h : ∀ x : E, @id E (LieGroup.adjoint I G b (LieGroup.adjoint I G b⁻¹ x)) = x := fun x => by
    rw [← LieGroup.adjoint_mul_apply I b b⁻¹ x, mul_inv_cancel]
    exact adjointMap_one_apply I x
  simp only [kernelPairing, hψ]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  exact (hL _ ξ _).trans (congrArg (fun z : E => L p q _ (LieGroup.adjoint I G a ξ) z) (h _))

/-- **The integral identity is local in a section.**  An equivariant family that gives `d* Δ⁻¹`
at the points of a parallel section over `U`, for one choice of the second points, gives it at
all points over `V ⊆ U` for every choice. -/
theorem isIntegralOverConfigurations_of_section [T2Space M] [CompactSpace M]
    (hinv : IsInvariantUnderAdjointAction I G B) {s : M → P.E} (hs : IsParallelSection Θ U s)
    (hVU : V ⊆ U)
    (hL : ∀ (a b : G) (p q : P.E), P.proj p ∈ V →
      ∀ (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
        L (op a • p) (op b • q) v ξ ζ =
          L p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    {q₀ : M → P.E} (hq₀ : ∀ y, P.proj (q₀ y) = y)
    (h : ∀ (k : ℕ) (φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
      (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      IsAdjointForm Θ φ → IsAdjointForm Θ ψ → IsTwistedLaplacian Θ g o φ ψ →
        IsTwistedCodiff Θ g o φ η →
        ∀ x ∈ V, ∀ (ξ : E) (v : Fin k → EuclideanSpace ℝ (Fin 3)),
          Jacobi.Diagram.IsIntegralOverConfigurations o
            (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
              kernelPairing L ψ (s x) (q₀ (y 0)) ξ v fun i => u (0, i))
            (B (η (s x) v) ξ))
    (k : ℕ) (φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E)
    (hφ : IsAdjointForm Θ φ) (hψ : IsAdjointForm Θ ψ) (hlap : IsTwistedLaplacian Θ g o φ ψ)
    (hη : IsTwistedCodiff Θ g o φ η) (p : P.E) (hp : P.proj p ∈ V) (ξ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (q : M → P.E) (hq : ∀ y, P.proj (q y) = y) :
    Jacobi.Diagram.IsIntegralOverConfigurations o
      (fun (y : Fin 1 → M) (u : Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) =>
        kernelPairing L ψ p (q (y 0)) ξ v fun i => u (0, i))
      (B (η p v) ξ) := by
  have hps : P.proj (s (P.proj p)) = P.proj p := (hs.2.2 _ (hVU hp)).1
  obtain ⟨a, ha⟩ := P.exists_smul_eq hps
  choose b hb using fun y => P.exists_smul_eq ((hq₀ y).trans (hq y).symm)
  have key : ∀ (y : M) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      kernelPairing L ψ p (q y) ξ v w =
        kernelPairing L ψ (s (P.proj p)) (q₀ y) (LieGroup.adjoint I G a ξ) v w := fun y w => by
    conv_lhs => rw [← ha, ← hb y]
    exact kernelPairing_smul_smul hψ.1 a (b y) _ _ (hL a (b y) _ _ (by rwa [hps])) ξ v w
  have hB : B (η p v) ξ = B (η (s (P.proj p)) v) (LieGroup.adjoint I G a ξ) := by
    conv_lhs => rw [← ha, (isAdjointForm_of_isTwistedCodiff g o hφ hη).1 a _ v]
    refine (hinv a _ ξ).symm.trans ?_
    refine congrArg (fun z : E => B z (LieGroup.adjoint I G a ξ)) ?_
    refine (LieGroup.adjoint_mul_apply I a a⁻¹ _).symm.trans ?_
    rw [mul_inv_cancel]
    exact adjointMap_one_apply I _
  simp only [key, hB]
  exact h k φ ψ η hφ hψ hlap hη _ hp (LieGroup.adjoint I G a ξ) v

end Gauge.AxelrodSinger

end
