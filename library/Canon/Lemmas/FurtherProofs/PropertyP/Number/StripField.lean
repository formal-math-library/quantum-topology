/-
The complex structure on a manifold which is covered by the plane times a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The complex structure on a covered manifold

Let the product of the plane and a closed surface cover a framed manifold, such that the translation
by `i` belongs to an element of the group.  Then the normal of the surface gives a complex structure
on the forms of the manifold without torsion.

## Main result

* `FurtherProofs.PropertyP.IsStripCover.exists_isComplexField`: the complex structure.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {G : Type*} [Group G] [MulAction G M]
  [MulAction G R] {a : G} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {P : ℂ × R → M}
  (h : IsStripCover a (stableFrame planeFrame n u) e τ P)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R]

include h in
/-- **The complex structure** given by the normal of the surface has no torsion. -/
theorem IsStripCover.exists_isComplexField (he : IsLocalFrameOn I E ∞ e univ)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hnG : ∀ i (g : G) r, n i (g • r) = n i r) :
    ∃ s : M → ℍ[ℝ], IsComplexField he G s ∧ (∀ z, s (P z) = normalField n z.2) ∧
      leftCommutator he s = 0 := by
  have hg : ∀ (g : G) r, normalField n (g • r) = normalField n r := fun g r => by
    simp only [normalField]
    rw [hnG, hnG, hnG]
  have hF : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : ℂ × R => normalField n z.2 :=
    hn.contMDiff_normalField.comp contMDiff_snd
  set s := h.descend fun z => normalField n z.2
  have hsm : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s := h.contMDiff_descend hF fun w p _ _ => hg a p
  have hsP : ∀ z, s (P z) = normalField n z.2 := h.descend_apply_of_forall fun w p => hg a p
  have hp := isLocalFrameOn_planeFrame
  have h0 : leftCommutator he s = 0 := funext fun x => by
    obtain ⟨z, -, rfl⟩ := h.exists_eq x
    obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := R)
    rw [← leftCommutator_eq_of_mfderiv he (isLocalFrameOn_stableFrame hp hn)
      h.isLocalDiffeomorph.contMDiff (fun i z => h.mfderiv_eq z i) hsm z]
    simp only [hsP]
    refine congrFun (leftCommutator_normalField hp hn (φ := (id : ℂ → ℂ)) contMDiff_id (fun z => ?_)
      hψ hψ') z
    rw [mfderiv_id]
    exact Function.injective_id
  have h1 : ∀ i : Fin 3, ∃ C, ∀ r ∈ univ, ‖frameDeriv u i (normalField n) r‖ ≤ C := fun i =>
    isCompact_univ.exists_bound_of_continuousOn (contMDiff_frameDeriv (hn.contMDiff_tangent i)
      hn.contMDiff_normalField).continuous.continuousOn
  choose C hC using h1
  refine ⟨s, ⟨hsm, fun x => ?_, fun g x => ?_, ⟨∑ i, max (C i) 0, fun i x => ?_⟩, ?_⟩, hsP, h0⟩
  · obtain ⟨z, -, rfl⟩ := h.exists_eq x
    rw [hsP]
    exact hn.normalField_mul_self z.2
  · obtain ⟨z, -, rfl⟩ := h.exists_eq x
    rw [← h.smul g z.1 z.2, hsP, hsP, hg]
  · obtain ⟨z, -, rfl⟩ := h.exists_eq x
    rw [← frameDeriv_eq_of_mfderiv ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
      (h.mfderiv_eq z i) ((hsm _).mdifferentiableAt (by simp))]
    simp only [hsP]
    rw [frameDeriv_stableFrame_comp_snd ((hn.contMDiff_normalField _).mdifferentiableAt (by simp))]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero, norm_zero]
      exact Finset.sum_nonneg fun i _ => le_max_right _ _
    · exact ((hC j _ (mem_univ _)).trans (le_max_left _ _)).trans (Finset.single_le_sum
        (f := fun i => max (C i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ j))
  · rw [h0]
    exact HasCompactSupport.zero

end FurtherProofs.PropertyP
