import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Tangent spaces of a family of manifolds with walls

Near every point of a family of manifolds with walls the derivative of a parametrisation is
injective, and its values are the vectors of the tangent spaces.

## Main results

* `HigherFusion.FramedFamily.IsChartAt.tangent_eq`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {w₀ : Q.Points W.dim}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- The directions in a standard manifold with a wall. -/
theorem tangentConeAt_wallModels (hm : m ∈ wallModels) {q : Fin 3 → ℝ} (hq : q 2 ∈ m.1) :
    tangentConeAt ℝ {p : Fin 3 → ℝ | p 2 ∈ m.1} q = {v | m.1 = {0} → v 2 = 0} := by
  refine Subset.antisymm (fun v hv h => ?_) fun v hv => ?_
  · have h' := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      2).hasFDerivWithinAt.mapsTo_tangent_cone hv
    refine tangentConeAt_subset_zero (s := {0}) (fun hacc => ?_) (tangentConeAt_mono ?_ h')
    · obtain ⟨y, hy, hy'⟩ := (accPt_iff_frequently.1 hacc).exists
      exact hy (hy'.trans (h.le hq).symm)
    · rintro _ ⟨p, hp, rfl⟩
      exact h ▸ hp
  · have key : (∀ t : ℝ, 0 < t → q 2 + t * v 2 ∈ m.1) ∨ (∀ t : ℝ, t < 0 → q 2 + t * v 2 ∈ m.1) := by
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact .inl fun _ _ => mem_univ _
      · exact .inl fun _ _ => mem_univ _
      · exact (le_total 0 (v 2)).imp (fun h t ht => add_nonneg hq (mul_nonneg ht.le h))
          fun h t ht => add_nonneg hq (mul_nonneg_of_nonpos_of_nonpos ht.le h)
      · exact (le_total (v 2) 0).imp
          (fun h t ht => add_nonpos hq (mul_nonpos_of_nonneg_of_nonpos ht.le h))
          fun h t ht => add_nonpos hq (mul_nonpos_of_nonpos_of_nonneg ht.le h)
      · exact .inl fun t _ => by simpa [hv rfl] using hq
    rcases key with h | h
    · exact mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
        (tendsto_id'.2 (nhdsGT_le_nhdsNE 0)) (eventually_mem_nhdsWithin.mono h)
    · exact mem_tangentConeAt_of_add_smul_mem (l := 𝓝[<] (0 : ℝ)) (c := id)
        (tendsto_id'.2 (nhdsLT_le_nhdsNE 0)) (eventually_mem_nhdsWithin.mono h)

/-- The coordinates of a chart are continuous. -/
theorem IsChartAt.continuousAt (h : W.IsChartAt B w₀ m φ κ) :
    ContinuousAt (fun w : Q.Points W.dim => (φ (Q.toVec w), Q.vec w.2)) w₀ :=
  (h.contDiffAt.self_of_nhds.continuousAt.comp Q.continuous_toVec.continuousAt).prodMk
    (Q.continuous_vec.comp' continuous_snd).continuousAt

/-- Near a point of a family the parametrisation and its left inverse are a chart of the manifold
that contains the point. -/
theorem IsChartAt.eventually (h : W.IsChartAt B w₀ m φ κ) : ∀ᶠ w in 𝓝[W.space] w₀,
    (φ (Q.toVec w) 2 ∈ m.1 ∧ κ (φ (Q.toVec w), Q.vec w.2) = w.1) ∧
      (DifferentiableAt ℝ φ (Q.toVec w) ∧ DifferentiableAt ℝ κ (φ (Q.toVec w), Q.vec w.2)) ∧
        (∀ᶠ y in 𝓝 w.1, (y, w.2) ∈ W.space →
          φ (y, Q.vec w.2) 2 ∈ m.1 ∧ κ (φ (y, Q.vec w.2), Q.vec w.2) = y) ∧
          ∀ᶠ q in 𝓝 (φ (Q.toVec w)), φ (κ (q, Q.vec w.2), Q.vec w.2) = q ∧
            (q 2 ∈ m.1 → (κ (q, Q.vec w.2), w.2) ∈ W.space) := by
  have hv := (Q.continuous_toVec (N := W.dim)).continuousAt (x := w₀)
  have hc := h.continuousAt
  filter_upwards [nhdsWithin_le_nhds (hv.eventually h.contDiffAt),
    nhdsWithin_le_nhds (hc.eventually h.contDiffAt_symm),
    nhdsWithin_le_nhds (hc.eventually (eventually_eventually_nhds.2 h.left_inv)),
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 h.mem_space), eventually_mem_nhdsWithin]
    with w h1 h2 h3 h4 hw
  have hw' := h4.self_of_nhds.1 hw
  have hκ : κ (φ (Q.toVec w), Q.vec w.2) = w.1 := hw'.2.2
  refine ⟨hw'.2, ⟨h1.differentiableAt (by simp), h2.differentiableAt (by simp)⟩, ?_, ?_⟩
  · exact ((Continuous.prodMk_left w.2).tendsto w.1 |>.eventually h4).mono
      fun y hy hyS => (hy.1 hyS).2
  · have hβ : Continuous fun q : Fin 3 → ℝ => (q, Q.vec w.2) := .prodMk_left _
    have hz : Tendsto (fun q => κ (q, Q.vec w.2)) (𝓝 (φ (Q.toVec w))) (𝓝 w.1) :=
      hκ ▸ h2.continuousAt.comp (f := fun q => (q, Q.vec w.2)) hβ.continuousAt
    filter_upwards [hβ.continuousAt.eventually h3,
      (hz.prodMk_nhds tendsto_const_nhds).eventually h4] with q hq hq'
    exact ⟨hq, fun hm => hq'.2 ⟨hw'.1, (congrFun hq 2).symm ▸ hm, congrArg (κ ⟨·, _⟩) hq⟩⟩

/-- Near a point the derivative of a parametrisation is injective, and the tangent spaces are the
images of the directions of the standard manifold. -/
theorem IsChartAt.tangent_eq (h : W.IsChartAt B w₀ m φ κ) : ∀ᶠ w in 𝓝[W.space] w₀,
    (Function.Injective fun v => fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (v, 0)) ∧
      W.tangent w = (fun v => fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (v, 0)) ''
        {v | m.1 = {0} → v 2 = 0} := by
  filter_upwards [h.eventually] with w ⟨⟨hm, hκ⟩, ⟨hφ', hκ'⟩, hS, hq⟩
  have hK : HasFDerivAt (fun q => κ (q, Q.vec w.2)) _ (φ (Q.toVec w)) :=
    hκ'.hasFDerivAt.comp (f := fun q => (q, Q.vec w.2)) _ (hasFDerivAt_prodMk_left _ _)
  have hG : HasFDerivAt (fun y => φ (y, Q.vec w.2)) _ w.1 :=
    hφ'.hasFDerivAt.comp (f := fun y => (y, Q.vec w.2)) w.1 (hasFDerivAt_prodMk_left _ _)
  have hGK : HasFDerivAt (fun q => φ (κ (q, Q.vec w.2), Q.vec w.2)) _ (φ (Q.toVec w)) :=
    HasFDerivAt.comp _ (g := fun y => φ (y, Q.vec w.2)) (hκ.symm ▸ hG) hK
  have hGK' := hGK.unique ((hasFDerivAt_id _).congr_of_eventuallyEq (hq.mono fun q hq => hq.1))
  have hinj : Function.LeftInverse (fun u => fderiv ℝ φ (Q.toVec w) (u, 0)) fun v =>
      fderiv ℝ κ (φ (Q.toVec w), Q.vec w.2) (v, 0) := DFunLike.congr_fun hGK'
  refine ⟨hinj.injective, ?_⟩
  rw [← tangentConeAt_wallModels h.mem_wallModels hm]
  refine Subset.antisymm (fun u hu => ?_) ?_
  · obtain ⟨N, hN, hNS⟩ := eventually_iff_exists_mem.1 hS
    rw [tangent, ← tangentConeAt_inter_nhds hN] at hu
    have hu' := tangentConeAt_mono (t := {p : Fin 3 → ℝ | p 2 ∈ m.1}) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hNS y hy.2 hy.1).1) (hG.hasFDerivWithinAt.mapsTo_tangent_cone hu)
    have hKG := (HasFDerivAt.comp w.1 (g := fun q => κ (q, Q.vec w.2)) hK hG).hasFDerivWithinAt
      (s := {y | (y, w.2) ∈ W.space} ∩ N)
    exact ⟨_, hu', hKG.unique_on ((hasFDerivWithinAt_id _ _).congr
      (fun y hy => (hNS y hy.2 hy.1).2) hκ) hu⟩
  · obtain ⟨N, hN, hNS⟩ := eventually_iff_exists_mem.1 hq
    rw [← tangentConeAt_inter_nhds hN]
    rintro _ ⟨v, hv, rfl⟩
    have hv' := tangentConeAt_mono (t := {y | (y, w.2) ∈ W.space}) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hNS q hq.2).2 hq.1) (hK.hasFDerivWithinAt.mapsTo_tangent_cone hv)
    rwa [hκ] at hv'

end HigherFusion.FramedFamily

end
