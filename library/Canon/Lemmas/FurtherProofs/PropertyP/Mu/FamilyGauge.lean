/-
Gauge transformations of the derivatives of the conditions of families of insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Transverse

/-!
# Gauge transformations and families of insertions

Gauge transformations act on the derivatives of the conditions of a family of insertions in the
parameter, the connection and the points.

## Main result

* `FurtherProofs.PropertyP.Insertions.IsFamily.familyDeriv_gaugeTransform`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

/-- **The sums of the transports of a connection** are as smooth as the weights. -/
theorem IsWeightFamily.contMDiff_transportSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → (x : M) → TangentSpace I x} {x₀ : M} {γ : κ → PathSystem e G x₀} {F : κ → Set M}
    {W : Z → κ → M → ℝ} (hW : IsWeightFamily n γ F W) {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (z : Z) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) n (transportSum q γ (W z) A) := fun x =>
  (hW.contMDiffAt_transportSum (q := q) (A := fun _ => A) (z := z) (x := x)
    (.of_forall fun _ i => (hA i).1.continuous) (.of_forall fun _ i => (hA i).2.1)
    fun _ _ _ _ i => ((hA i).1.of_le (mod_cast le_top)).contMDiffAt.comp _ contMDiffAt_snd).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)

variable [FiniteDimensional ℝ E] {e : Fin 4 → (x : M) → TangentSpace I x}
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι κ Φ}
  {F : ι → κ → Set M} {W : Z → ι → κ → M → ℝ} {φ : Z → ι → M → Φ}

/-- **Gauge transformations act on the derivative of the conditions** where they hold. -/
theorem Insertions.IsFamily.familyDeriv_gaugeTransform (hC : C.IsFamily n F W φ) (hn : n ≠ 0)
    (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q) {x : ι → M} (t s : Z)
    (hx : (C.vary (W t) (φ t)).value q A x = 0) (a : Fin 4 → M → ℍ[ℝ]) (ξ : ι → ℍ[ℝ]) :
    C.familyDeriv q W φ t s (gaugeTransform e u A) (fun i y => (u y)⁻¹ * a i y * u y) x ξ =
      conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i))
        (C.familyDeriv q W φ t s A a x ξ) := by
  have h0 : ∀ i k y, y ∉ (C.path i k).source → ∀ t, W t i k y = 0 := fun i k y hy t =>
    (hC.isWeightFamily i).eq_zero t k fun h => hy ((hC.isWeightFamily i).subset_source k h)
  rw [familyDeriv, familyDeriv, map_add, map_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact derivForm_gaugeTransform (C := C.vary (W t) (φ t)) ht he hA hu
      (fun i k y hy => h0 i k y hy t) a
  · refine value_gaugeTransform (C := C.vary _ _) ht he hA hu fun i k y hy => ?_
    show fderiv ℝ (fun t => W t i k y) t s = 0
    simp [h0 i k y hy]
  · exact DFunLike.congr_fun (derivPoints_gaugeTransform (C := C.vary (W t) (φ t)) ht he hA hu
      (fun i k y hy => h0 i k y hy t) (fun i => ((hC.isWeightFamily i).contMDiff_transportSum
        hA t).mdifferentiable (by exact_mod_cast hn) (x i)) hx) ξ

end FurtherProofs.PropertyP
