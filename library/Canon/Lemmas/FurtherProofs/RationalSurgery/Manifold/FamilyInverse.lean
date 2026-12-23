/-
Inverses and differentials of smooth families of diffeomorphisms.
-/
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Smooth families of diffeomorphisms

For a jointly smooth family `θ t`, `t ∈ ℝ`, of diffeomorphisms the inverses are jointly smooth at
interior points, the differentials act continuously on the tangent vectors, jointly with the time,
and tangent vectors are continuous in a parameter when their base points and their images under
the differentials are.

## Main results

* `Manifold.contMDiffAt_symm_family`.
-/

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A family read as a map of the product with the time has bijective differentials. -/
theorem bijective_mfderiv_prodMk_fst [FiniteDimensional ℝ E] {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) (q : ℝ × M) :
    Bijective (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (fun p : ℝ × M => (p.1, θ p.1 p.2)) q) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  refine bijective_mfderiv_of_injective (I := 𝓘(ℝ, ℝ).prod I) ?_
  rw [injective_mfderiv_iff_of_fst_eq ((contMDiff_fst.prodMk hθ).mdifferentiableAt (by simp))
    fun p => rfl]
  show Injective (mfderiv I I (θ q.1) q.2)
  exact (((θ q.1).isLocalDiffeomorph q.2).mfderivToContinuousLinearEquiv (by simp)).injective

/-- **The inverses of a smooth family are smooth** at interior points. -/
theorem contMDiffAt_symm_family [FiniteDimensional ℝ E] [T2Space M]
    {θ : ℝ → M ≃ₘ^∞⟮I, I⟯ M}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => θ q.1 q.2) {t : ℝ} {y : M}
    (hy : I.IsInteriorPoint ((θ t).symm y)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (θ q.1).symm q.2) (t, y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨φ, hxφ, hφ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (I := 𝓘(ℝ, ℝ).prod I) (J := 𝓘(ℝ, ℝ).prod I) (f := fun p : ℝ × M => (p.1, θ p.1 p.2))
    (x := (t, (θ t).symm y)) (by simp)
    (by
      show (t, (θ t).symm y) ∈ (𝓘(ℝ, ℝ).prod I).interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hy⟩)
    (Eventually.of_forall fun p => (contMDiff_fst.prodMk hθ) p)
    (bijective_mfderiv_prodMk_fst hθ _)
  have hval : φ (t, (θ t).symm y) = (t, y) := (hφ hxφ).symm.trans (by simp)
  have hmem : (t, y) ∈ φ.target := hval ▸ φ.map_source hxφ
  have hinv := φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hmem)
  refine ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I) _).comp (t, y) hinv).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hmem] with q hq
  have h2 : (fun p : ℝ × M => (p.1, θ p.1 p.2)) (φ.symm q) = q :=
    (hφ (φ.map_target hq)).trans (φ.right_inv hq)
  have h1 : (φ.symm q).1 = q.1 := (congrArg Prod.fst h2 :)
  have h3 : θ (φ.symm q).1 (φ.symm q).2 = q.2 := (congrArg Prod.snd h2 :)
  show (θ q.1).symm q.2 = (φ.symm q).2
  rw [← h3, h1, Diffeomorph.symm_apply_apply]

end FurtherProofs.RationalSurgery.Manifold

end
