/-
Moves in a chart which keep the cocores as sets.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Moves

/-!
# Moves that keep the cocores

A diffeomorphism which carries each cocore onto itself carries transverse balls and surfaces to
transverse ones.  A map supported in a chart is one as soon as it keeps the traces of the cocores
there.

## Main results

* `Lasagna.HandleChart.KeepsCocores`: the condition; `Lasagna.HandleChart.IsTransverse.map`.
* `Lasagna.HandleChart.keepsCocores_of_chart`: maps supported in a chart.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} (H : HandleChart o g η T)

/-- The map `φ` carries each cocore onto itself and nothing else into it. -/
def KeepsCocores (φ : W → W) : Prop :=
  ∀ i x, (∃ z : ℂ, ‖z‖ < 1 ∧ φ x = H i (0, z)) ↔ ∃ z : ℂ, ‖z‖ < 1 ∧ x = H i (0, z)

variable {H}

omit [T2Space W] in
/-- **Transversality after a diffeomorphism that keeps the cocores.** -/
theorem IsTransverse.map {ι : Type} {B : ι → Set W}
    {P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)} (h : H.IsTransverse B P)
    (hP : ∀ p ∈ P, p.2.proj = p.1.proj) (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (hφ : H.KeepsCocores φ) :
    H.IsTransverse (fun j => φ '' B j)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' P) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hc
    obtain ⟨i, z, hz, e⟩ := mem_iUnion.1 hc
    obtain ⟨z', hz', e'⟩ := (hφ i x).1 ⟨z, mem_ball_zero_iff.1 hz, e.symm⟩
    exact Set.disjoint_left.1 (h.1 j) hx
      (mem_iUnion.2 ⟨i, z', mem_ball_zero_iff.2 hz', e'.symm⟩)
  rintro _ ⟨⟨⟨x, v₁⟩, ⟨x', v₂⟩⟩, hQ, rfl⟩ i z' hz' hpr
  cases (hP _ hQ : x' = x)
  have hpr' : φ x = H i (0, z') := hpr
  obtain ⟨z, hz, hx⟩ := (hφ i x).1 ⟨z', hz', hpr'⟩
  have ht := h.2 _ hQ i z hz hx
  -- the cocore in its own chart after the diffeomorphism
  have hdom : ∀ {w : ℂ}, ‖w‖ < 1 → ((0, w) : ℂ × ℂ) ∈ handleDomain := fun hw =>
    ⟨by simp, mem_ball_zero_iff.2 hw⟩
  have hld := H.isLocalDiffeomorphAt' i _ (hdom hz)
  have hld' := H.isLocalDiffeomorphAt' i _ (hdom hz')
  set γ : ℂ → W := fun w => φ (H i (0, w)) with hγ
  set f : ℂ → ℂ := fun w => (hld'.localInverse (γ w)).2 with hf
  have hi0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun w : ℂ => ((0, w) : ℂ × ℂ)) z :=
    contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hγs : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ γ z :=
    (φ.contMDiff _).comp z (hld.contMDiffAt.comp z hi0)
  have hγz : γ z = H i (0, z') := by
    show φ (H i (0, z)) = _
    rw [← hx]; exact hpr'
  have hinv : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℂ × ℂ) ∞ hld'.localInverse (γ z) := by
    rw [hγz]
    exact hld'.contmdiffOn_localInverse.contMDiffAt
      (hld'.localInverse_open_source.mem_nhds hld'.localInverse_mem_source)
  have hfs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z :=
    (contMDiffAt_iff_contDiffAt.2 contDiffAt_snd).comp z (hinv.comp z hγs)
  have hev : γ =ᶠ[𝓝 z] fun w => H i (0, f w) := by
    have hcont : ContinuousAt (fun w => hld'.localInverse (γ w)) z :=
      hinv.continuousAt.comp hγs.continuousAt
    have hv : hld'.localInverse (γ z) = (0, z') := by
      rw [hγz]; exact hld'.localInverse_left_inv hld'.localInverse_mem_target
    filter_upwards [hγs.continuousAt.preimage_mem_nhds
        (hγz ▸ hld'.localInverse_open_source.mem_nhds hld'.localInverse_mem_source),
      hcont.preimage_mem_nhds (hv ▸ (isOpen_ball.prod isOpen_ball).mem_nhds (hdom hz')),
      isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw1 hw2 hw3
    obtain ⟨u, hu, e⟩ := (hφ i (H i (0, w))).2 ⟨w, mem_ball_zero_iff.1 hw3, rfl⟩
    obtain ⟨-, he⟩ := H.injective' i i _ hw2 _ (hdom hu)
      ((hld'.localInverse_right_inv hw1).trans e)
    show φ (H i (0, w)) = H i (0, (hld'.localInverse (γ w)).2)
    simp only at he
    rw [he]; exact e
  have hd : ∀ v : ℂ, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i (0, z) (0, v)) =
      H.push i (0, f z) (0, fderiv ℝ f z v) := fun v => by
    have key : ∀ (k : ℂ → ℂ) (u : ℂ), ‖k u‖ < 1 → MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k u →
        ∀ v : ℂ, tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun w => H i (0, k w)) ⟨u, v⟩ =
          H.push i (0, k u) (0, fderiv ℝ k u v) := fun k u hk hkd v => by
      have hd0 := hkd.differentiableAt
      have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun w => ((0, k w) : ℂ × ℂ)) u :=
        mdifferentiableAt_iff_differentiableAt.2 ((differentiableAt_const _).prodMk hd0)
      rw [show (fun w => H i (0, k w)) = H i ∘ fun w => ((0, k w) : ℂ × ℂ) from rfl,
        tangentMap_comp_at (⟨u, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
          ((H.isLocalDiffeomorphAt' i _ (hdom hk)).contMDiffAt.mdifferentiableAt (by simp)) hc]
      refine congrArg (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i)) ?_
      simp only [tangentMap, mfderiv_eq_fderiv]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show fderiv ℝ (fun w => ((0, k w) : ℂ × ℂ)) u v = _
      rw [((hasFDerivAt_const (0 : ℂ) u).prodMk hd0.hasFDerivAt).fderiv]
      simp
    have hfz : ‖f z‖ < 1 := by
      have : f z = z' := by
        show (hld'.localInverse (γ z)).2 = z'
        rw [hγz, hld'.localInverse_left_inv hld'.localInverse_mem_target]
      rwa [this]
    have h1 := key id z hz mdifferentiableAt_id v
    simp only [id_eq, fderiv_id, ContinuousLinearMap.id_apply] at h1
    have h2 : tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 4) γ ⟨z, v⟩ = tangentMap (𝓡∂ 4) (𝓡∂ 4) φ
        (tangentMap 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun w => H i (0, w)) ⟨z, v⟩) :=
      tangentMap_comp_at (f := fun w => H i (0, w)) (⟨z, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)
        (φ.mdifferentiable (by simp) _)
        ((hld.contMDiffAt.comp z hi0).mdifferentiableAt (by simp))
    rw [← h1, ← h2, ← key f z hfz (hfs.mdifferentiableAt (by simp)) v]
    simp only [tangentMap]
    exact Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq (by rw [hev.mfderiv_eq]; rfl))
  have hfz : f z = z' := by
    show (hld'.localInverse (γ z)).2 = z'
    rw [hγz, hld'.localInverse_left_inv hld'.localInverse_mem_target]
  subst hx
  let w₁ : EuclideanSpace ℝ (Fin 4) := v₁
  let w₂ : EuclideanSpace ℝ (Fin 4) := v₂
  let D : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mfderiv (𝓡∂ 4) (𝓡∂ 4) φ (H i (0, z))).toLinearMap
  have hsurj : Surjective D :=
    (φ.mfderivToContinuousLinearEquiv (by simp) (H i (0, z))).surjective
  have e := congrArg (Submodule.map D) (show Submodule.span ℝ ({w₁, w₂} : Set _) ⊔
    Submodule.span ℝ (range fun v : ℂ =>
      ((H.push i (0, z) (0, v)).snd : EuclideanSpace ℝ (Fin 4))) = ⊤ from ht)
  rw [Submodule.map_top, LinearMap.range_eq_top.2 hsurj, Submodule.map_sup, Submodule.map_span,
    Submodule.map_span, image_pair] at e
  refine top_unique (e.ge.trans (sup_le_sup le_rfl (Submodule.span_mono ?_)))
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨fderiv ℝ f z v, ?_⟩
  rw [← hfz]
  exact (congrArg (fun r : TangentBundle (𝓡∂ 4) W => (r.snd : EuclideanSpace ℝ (Fin 4)))
    (hd v)).symm

variable {V : Type}

omit [T2Space W] in
/-- A map that reads in a chart as a map keeping the traces of the cocores there, and fixes all
points outside it, keeps the cocores. -/
theorem keepsCocores_of_chart {q : V → W} {U : Set V} {φ : W → W} {θ : V → V}
    (hfix : ∀ x ∉ q '' U, φ x = x) (happ : ∀ y ∈ U, φ (q y) = q (θ y))
    (hkeep : ∀ y ∈ U, ∀ i, (∃ z : ℂ, ‖z‖ < 1 ∧ q (θ y) = H i (0, z)) ↔
      ∃ z : ℂ, ‖z‖ < 1 ∧ q y = H i (0, z)) :
    H.KeepsCocores φ := fun i x => by
  by_cases hx : x ∈ q '' U
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [happ y hy]
    exact hkeep y hy i
  · rw [hfix x hx]

end Lasagna.HandleChart

end
