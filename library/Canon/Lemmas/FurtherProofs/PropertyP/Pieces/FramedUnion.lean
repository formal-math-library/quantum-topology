/-
Disjoint unions of framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Disjoint unions of framed manifolds

Finitely many closed framed manifolds with an action of a group are the parts of one closed framed
manifold.

## Main result

* `FurtherProofs.PropertyP.exists_framed_union`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function FieldTheoryResults.RTDefect

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {G ι κ : Type} [Group G] {q : G → ℍ[ℝ]}
  {N : κ → Type} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)]
  [∀ k, IsManifold J ∞ (N k)] [∀ k, MulAction G (N k)] {f : ∀ k, ι → (y : N k) → TangentSpace J y}

/-- **Disjoint unions of framed manifolds.** -/
theorem exists_framed_union [Finite κ] [Nonempty κ] [∀ k, CompactSpace (N k)] [∀ k, T2Space (N k)]
    (hf : ∀ k, IsLocalFrameOn J E' ∞ (f k) univ) (ht : ∀ k, IsTwist (f k) q) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace H' S) (_ : IsManifold J ∞ S)
      (_ : CompactSpace S) (_ : T2Space S) (_ : MulAction G S)
      (F : ι → (z : S) → TangentSpace J z) (φ : ∀ k, N k → S),
      IsLocalFrameOn J E' ∞ F univ ∧ IsTwist F q ∧
        (∀ k, IsFrameEmbedding J J G (f k) F (φ k)) ∧ Bijective fun p : Σ k, N k => φ p.1 p.2 := by
  let _ : ChartedSpace H' (Σ k, N k) := sigmaChartedSpace N
  have := isManifold_sigmaChartedSpace (n := ∞) N J
  have h1 : ∀ k, IsLocalDiffeomorph J J ∞ (Sigma.mk k : N k → Σ k, N k) :=
    isLocalDiffeomorph_sigmaMk N J
  let F : ι → (z : Σ k, N k) → TangentSpace J z := fun i z =>
    mfderiv J J (Sigma.mk z.1 : N z.1 → Σ k, N k) z.2 (f z.1 i z.2)
  have h2 : ∀ k, IsFrameEmbedding J J G (f k) F (Sigma.mk k) := fun k =>
    ⟨h1 k, sigma_mk_injective, fun _ _ => rfl, fun _ _ => rfl⟩
  -- maps on the union are smooth if they are smooth on the parts
  have h3 : ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) [TopologicalSpace Z] [ChartedSpace H Z] {Φ : (Σ k, N k) → Z},
      (∀ k, ContMDiff J I ∞ fun y => Φ ⟨k, y⟩) → ContMDiff J I ∞ Φ := fun I _ _ Φ hΦ z => by
    obtain ⟨k, y⟩ := z
    have h4 := h1 k y
    refine ((hΦ k (h4.localInverse ⟨k, y⟩)).comp (⟨k, y⟩ : Σ k, N k)
      h4.localInverse_isLocalDiffeomorphAt.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h4.localInverse_eventuallyEq_right] with z hz
    exact congrArg Φ (show z = Sigma.mk k (h4.localInverse z) from hz.symm)
  have h4 : ∀ z, ∃ L : TangentSpace J z.2 ≃ₗ[ℝ] TangentSpace J z,
      (fun i => F i z) = L ∘ fun i => f z.1 i z.2 := fun z =>
    ⟨((h1 z.1 z.2).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, rfl⟩
  have h5 : ∀ g : G, ContMDiff J J ∞ fun z : Σ k, N k => g • z := fun g => h3 J fun k =>
    (h1 k).contMDiff.comp ((ht k).contMDiff_smul g)
  refine ⟨Σ k, N k, _, _, this, inferInstance, inferInstance, _, F, fun k => Sigma.mk k,
    ⟨fun {z} _ => ?_, fun {z} _ => ?_, fun i => contMDiffOn_univ.2 (h3 J.tangent fun k => ?_)⟩,
    ⟨h5, fun g z hz => ?_, fun g i z => ?_,
      (ht (Classical.arbitrary κ)).norm_eq_one, (ht (Classical.arbitrary κ)).mul⟩, h2, bijective_id⟩
  · obtain ⟨L, hL⟩ := h4 z
    rw [hL]
    exact ((hf z.1).linearIndependent (mem_univ z.2)).map' L.toLinearMap L.ker
  · obtain ⟨L, hL⟩ := h4 z
    rw [hL, range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span,
      top_le_iff.1 ((hf z.1).generating (mem_univ z.2)), Submodule.map_top, L.range]
  · exact ((h1 k).contMDiff.contMDiff_tangentMap le_rfl).comp
      (contMDiffOn_univ.1 ((hf k).contMDiffOn i))
  · exact (ht z.1).eq_one_of_smul_eq g z.2 (sigma_mk_injective hz)
  · obtain ⟨k, y⟩ := z
    have h6 := mfderiv_comp_apply y ((h5 g _).mdifferentiableAt (by simp))
      ((h1 k y).mdifferentiableAt (by simp)) (f k i y)
    exact h6.symm.trans ((mfderiv_comp_apply y ((h1 k (g • y)).mdifferentiableAt (by simp))
      (((ht k).contMDiff_smul g y).mdifferentiableAt (by simp)) (f k i y)).trans
        (congrArg _ ((ht k).mfderiv_smul g i y)))

end FurtherProofs.PropertyP
