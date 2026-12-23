/-
The orbifolds of Hopf maps as orbifolds of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.RootAt
import Canon.Lemmas.FurtherProofs.WebHomology.Bifold

/-!
# The orbifold of a Hopf map

The zeros of the two functions of a Hopf map on a 3-manifold are a link.  The orbifold on which
their square roots are smooth has the angle `π` along this link.

## Main results

* `FurtherProofs.Orbifold.IsRootAt.exists_sq`: the fold near a zero.
* `FurtherProofs.Orbifold.IsHopfSpace.isBifold`: the orbifold.
-/

open scoped Manifold ContDiff Topology
open Function Module Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace TightWeb GaugeAnalysis.WebAtlas

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
  [OrbifoldSpace (𝓡 3) N]

/-- Near a zero of a function with a smooth square root the orbifold is folded along a line. -/
theorem IsRootAt.exists_sq {w : N → ℂ} {r : Cover (𝓡 3) N → ℂ} {y : Cover (𝓡 3) N}
    (h : IsRootAt (𝓡 3) (𝓡 3) proj w r y)
    (hw : ∀ᶠ x in 𝓝 (proj y), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ w x) (h0 : w (proj y) = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) w (proj y))) :
    ∃ (f : Space → Cover (𝓡 3) N) (b : Space → N), f 0 = y ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f 0 ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ b 0 ∧
        ∀ᶠ v in 𝓝 0, proj (f v) = b (GaugeAnalysis.WebAtlas.sq v) := by
  have hn : finrank ℝ Space = finrank ℝ ℝ + 2 := by simp
  obtain ⟨t, ht, ht0⟩ := exists_coordinates (T := ℝ) hn hs
  obtain ⟨Φ, hy, hΦ⟩ := isLocalDiffeomorphAt_prodMk hn hw ht ht0
  obtain ⟨Ψ, hy', hΨ⟩ := h.isLocalDiffeomorphAt hn (hw.self_of_nhds.mdifferentiableAt (by simp))
    ht ht0
  let A : Space ≃ₘ^∞⟮𝓡 3, 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ℂ × ℝ :=
    { toFun := fun v => ((split v).2, (split v).1 + t (proj y))
      invFun := fun p => split.symm (p.2 - t (proj y), p.1)
      left_inv := fun v => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := (contDiff_snd.comp split.contDiff).contMDiff.prodMk
        ((contDiff_fst.comp split.contDiff).add contDiff_const).contMDiff
      contMDiff_invFun := split.symm.contDiff.contMDiff.comp
        ((contMDiff_snd.sub contMDiff_const).prodMk_space contMDiff_fst) }
  have hA (v : Space) : A v = ((split v).2, (split v).1 + t (proj y)) := rfl
  have hΦy : Φ (proj y) = A 0 := (hΦ hy).symm.trans (by simp [hA, h0])
  have hΨy : Ψ y = A 0 := (hΨ hy').symm.trans (by
    have h1 : r y = 0 := pow_eq_zero_iff two_ne_zero |>.1 (h.eventually_sq.self_of_nhds.trans h0)
    simp [hA, h1])
  have hΦt : A 0 ∈ Φ.target := hΦy ▸ Φ.map_source hy
  have hΨt : A 0 ∈ Ψ.target := hΨy ▸ Ψ.map_source hy'
  have hf0 : Ψ.symm (A 0) = y := (congrArg Ψ.symm hΨy).symm.trans (Ψ.left_inv hy')
  have hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (Ψ.symm ∘ A) 0 :=
    (A.isLocalDiffeomorph 0).comp (hg := Ψ.symm.isLocalDiffeomorphAt _ _ _ hΨt)
  refine ⟨Ψ.symm ∘ A, Φ.symm ∘ A, hf0, hf,
    (A.isLocalDiffeomorph 0).comp (hg := Φ.symm.isLocalDiffeomorphAt _ _ _ hΦt), ?_⟩
  have h1 : ContinuousAt (Ψ.symm ∘ A) 0 := hf.contMDiffAt.continuousAt
  have h2 : Filter.Tendsto (Ψ.symm ∘ A) (𝓝 0) (𝓝 y) := by
    rw [ContinuousAt, comp_apply, hf0] at h1
    exact h1
  filter_upwards [A.continuous.continuousAt.eventually (Ψ.open_target.mem_nhds hΨt),
    h2.eventually (h.eventually_sq.and
      (h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually
        (Φ.open_source.mem_nhds hy)))] with v hv ⟨h3, h4⟩
  have h5 := (hΨ (Ψ.map_target hv)).trans (Ψ.right_inv hv)
  have h6 : Φ (proj (Ψ.symm (A v))) = A (GaugeAnalysis.WebAtlas.sq v) := (hΦ h4).symm.trans <|
    Prod.ext (h3.symm.trans ((congrArg (·.1 ^ 2) h5).trans (by simp [hA, GaugeAnalysis.WebAtlas.sq])))
      ((congrArg Prod.snd h5).trans (by simp [hA, GaugeAnalysis.WebAtlas.sq]))
  exact (Φ.left_inv h4).symm.trans (congrArg Φ.symm h6)

variable {ψ : N → ℂ × ℂ}

/-- **The orbifold of a Hopf map** is an orbifold of the link of its zeros. -/
theorem IsHopfSpace.isBifold (h : IsHopfSpace (𝓡 3) ψ) (hψ : IsHopfMap (𝓡 3) ψ) :
    WebHomology.IsBifold {x | (ψ x).1 = 0 ∨ (ψ x).2 = 0} ∅ where
  mem_regular_iff y := by
    rw [h.mem_regular_iff, mem_ofPred_eq, not_or]
  isLocalDiffeomorphAt {y} hy := by
    have h1 (L : Space →L[ℝ] Space) (hL : Injective L) : Surjective L :=
      LinearMap.injective_iff_surjective (f := L.toLinearMap).1 hL
    have h2 := h.injective_mfderiv_proj hψ.contMDiff (h.mem_regular_iff.2 (not_or.1 hy))
    exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall h.contMDiff_proj) ⟨h2, h1 _ h2⟩
  exists_edge {y} hy := by
    have h0 := hψ.ne_zero (proj y)
    obtain ⟨h1 | h1, -⟩ := hy
    · obtain ⟨r, hr⟩ := h.exists_isRootAt_of_ne_zero hψ (c := .fst ℝ ℂ ℂ) (c' := .snd ℝ ℂ ℂ)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ h2 h3 => Prod.ext h2 h3)
        fun h2 => h0 (Prod.ext h1 h2)
      exact hr.exists_sq (.of_forall (contDiff_fst.contMDiff.comp hψ.contMDiff)) h1
        (hψ.surjective_fst h1)
    · obtain ⟨r, hr⟩ := h.exists_isRootAt_of_ne_zero hψ (c := .snd ℝ ℂ ℂ) (c' := .fst ℝ ℂ ℂ)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ h2 h3 => Prod.ext h3 h2)
        fun h2 => h0 (Prod.ext h2 h1)
      exact hr.exists_sq (.of_forall (contDiff_snd.contMDiff.comp hψ.contMDiff)) h1
        (hψ.surjective_snd h1)
  exists_vertex hy := hy.elim

end FurtherProofs.Orbifold
