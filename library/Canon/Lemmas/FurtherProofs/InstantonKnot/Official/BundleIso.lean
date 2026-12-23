/-
Isomorphic bundles in the sense of bifolds have isomorphic bundles of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Isomorphisms of bundles of quaternion algebras

The rotations of the frames which make up an isomorphism of bundles with structure group `SO(3)`
act on the quaternions, and are an isomorphism of the bundles of quaternion algebras.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_isCovered_of_isBundleIso`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-- The automorphism over a rotation is a smooth function of its entries. -/
theorem exists_contDiff_quaternionTurn : ∃ Λ : End3 → ℍ[ℝ] →L[ℝ] ℍ[ℝ], ContDiff ℝ ∞ Λ ∧
    ∀ h, IsRotation h → ∀ p, Λ h p = quaternionTurn h p := by
  let R : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun p => (p.re : ℍ[ℝ])
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let L : End3 →ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (LinearMap.toContinuousLinearMap : (ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ≃ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]).toLinearMap ∘ₗ
      imAction
  exact ⟨fun h => R.toContinuousLinearMap + L h, contDiff_const.add (ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := End3) (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (LinearMap.toContinuousLinearMap L)),
    fun h hh p => (quaternionTurn_eq hh p).symm⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P Q : BifoldBundle A}
  {B B' : FrameOneForm A}

/-- **Isomorphic bundles have isomorphic bundles of quaternion algebras.** -/
theorem exists_isCovered_of_isBundleIso (hB : P.IsConnection B) (hB' : Q.IsConnection B')
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso Q τ) :
    ∃ U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      (quaternionBundle (I := I) g ho hA hB).IsCovered
        (quaternionBundle (I := I) g ho hA hB').toMetricBundle (.refl M) U := by
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
  set C := frameCover (I := I) g ho hA
  let F := bundleCover (I := I) g ho hA hB
  let F' := bundleCover (I := I) g ho hA hB'
  let t (k : C.Index) (x : M) : End3 := τ k.1 (inv A k.1 x)
  have ht (k : C.Index) {x : M} (hx : x ∈ C.source k) : IsRotation (t k x) :=
    hτ.2.1 k.1 _ (inv_spec hx).1
  refine ⟨fun x => quaternionTurn (t (C.first x) x), fun x => quaternionTurn_mul _,
    fun k l x _ hk hl => ?_⟩
  have hσ := (wholeSection (I := I) (hA k.1)).contMDiffOn_toFun.contMDiffAt
    ((wholeSection (hA k.1)).isOpen_baseSet.mem_nhds hk)
  have htk : ContMDiffAt I 𝓘(ℝ, End3) ∞ (t k) x := (((hτ.1 k.1).contDiffAt
    ((A.isOpen_domain k.1).mem_nhds (inv_spec hk).1)).contMDiffAt).comp x hσ
  have hsm : ContMDiffAt I 𝓘(ℝ, End3) ∞ (fun y => t k y * change P hA k.1 l.1 y) x :=
    ContMDiffAt.clm_comp htk (contMDiffAt_change P hA hk hl)
  refine (hΛ.contMDiff.contMDiffAt.comp x hsm).congr_of_eventuallyEq ?_
  filter_upwards [(C.isOpen_source k).mem_nhds hk, (C.isOpen_source l).mem_nhds hl] with y hk hl
  refine ContinuousLinearMap.ext fun p => ?_
  have hf := C.mem_source_first y
  have h1 : (F.turn l y).symm p = F.change (C.first y) l y p := by
    rw [← F.turn_symm_turn hf hl, F.turn_of_mem hf]
    exact ((F.change _ _ y).injective (F.change_change _ _ _ y _ hf hf hf)).symm
  have h2 : change Q hA k.1 (C.first y).1 y * t (C.first y) y =
      t k y * change P hA k.1 (C.first y).1 y :=
    hτ.2.2 _ _ _ _ (isRegularPoint_of_mem_domain (inv_spec hf).1)
      (isRegularPoint_of_mem_domain (inv_spec hk).1) ((inv_spec hf).2.trans (inv_spec hk).2.symm)
  have h3 : t k y * change P hA k.1 l.1 y = change Q hA k.1 (C.first y).1 y *
      (t (C.first y) y * change P hA (C.first y).1 l.1 y) := by
    rw [← mul_assoc, h2, mul_assoc]
    exact congrArg (t k y * ·) (cocycle_mul (ρ := wholeSection (hA k.1))
      (σ := wholeSection (hA (C.first y).1)) (θ := wholeSection (hA l.1)) hk hf hl).symm
  have h4 := isRotation_change P hA hf hl
  show F'.turn k y (quaternionTurn (t (C.first y) y) ((F.turn l y).symm p)) = Λ _ p
  rw [hΛ' _ (isRotation_mul (ht k hk) (isRotation_change P hA hk hl)), h3, h1, F'.turn_of_mem hk,
    quaternionTurn_mul_apply (isRotation_change Q hA hk hf) (isRotation_mul (ht _ hf) h4),
    quaternionTurn_mul_apply (ht _ hf) h4]
  rfl

end FurtherProofs.InstantonKnot.Official
