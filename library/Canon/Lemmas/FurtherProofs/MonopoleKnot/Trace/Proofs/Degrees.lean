/-
Values of the first Chern class on both sides of a crosswise gluing.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CommonDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CylinderJoin
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Reglued
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Flux
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Basic

/-!
# Values of the first Chern class and the trace

A spin-c structure on the part of a trace with negative times has vector fields on the old slices
and on the new ones.  The values of its first Chern class agree on a surface in the old slices and
the one in the new slices that is made of it by cutting and gluing, and on the copies of the surface
along which the slices are cut.

## Main results

* `FurtherProofs.MonopoleKnot.Trace.apply_neck`: continuous functions near time zero.
* `FurtherProofs.MonopoleKnot.Trace.IsPast.sum_degree_eq`: surfaces which cross the cuts.
* `FurtherProofs.MonopoleKnot.Trace.IsPast.sum_degree_dual`: the copies of the surface.
-/

open scoped Manifold ContDiff
open Set Manifold Function SeibergWitten
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}

/-- Continuous functions near time zero. -/
theorem Trace.apply_neck (hΨ : IsCrossing oS o o' u v Ψ) (J : Trace o o' u Ψ) {V : Type*}
    [TopologicalSpace V] [T2Space V] {G : J.Space → V} (hG : Continuous G) {g : Y' → V}
    (hg : Continuous g)
    (h : ∀ t x, |t| < 1 → x ∉ range (fun p => u (p, 0)) → G (J.left (t, x)) = g (Ψ x))
    {t : ℝ} (ht : |t| < 1) (y : Y') : G (J.neck (t, y)) = g y := by
  have h1 : Continuous fun y => J.neck (t, y) := J.neck.continuousOn.comp_continuous (by fun_prop)
    fun y => J.source_neck.ge ⟨abs_lt.1 ht, mem_univ y⟩
  refine congrFun (Continuous.ext_on hΨ.dense_compl_middle (hG.comp h1) hg
    fun y hy => ?_) y
  have h2 : Ψ.symm y ∉ range fun p => u (p, 0) := fun h2 => hy (by
    rwa [← hΨ.isReglued.apply_mem_iff, Ψ.apply_symm_apply] at h2)
  have h3 := h t _ ht h2
  rwa [← J.neck_apply t _ ht h2, Ψ.apply_symm_apply] at h3

variable {m n : ℕ} {N : Fin m → FramedSlice} {N' : Fin n → FramedSlice}
  {a : ∀ i, (N i).Slice → Y} {a' : ∀ i, (N' i).Slice → Y'}
  {oN : ∀ i, Manifold.Orientation (𝓡 3) (N i).Slice}
  {oN' : ∀ i, Manifold.Orientation (𝓡 3) (N' i).Slice} {J : Trace o o' u Ψ} {W : Bordism N N'}
  {s : SpincStructure W.frame} {w : ∀ i, (y : (N i).Slice) → TangentSpace (𝓡 3) y}
  {w' : ∀ i, (y : (N' i).Slice) → TangentSpace (𝓡 3) y}

/-- **Surfaces which cross the cuts.**  The map is constant along the collars. -/
theorem Trace.IsPast.sum_degree_eq (hΨ : IsCrossing oS o o' u v Ψ)
    (hN : ∀ i, (N i).metric.IsOriented (oN i)) (hN' : ∀ i, (N' i).metric.IsOriented (oN' i))
    (hW : J.IsPast a a' W) (hw : ∀ i, s.bundle.HasField (W.incoming i).map (w i))
    (hw' : ∀ i, s.bundle.HasField (W.outgoing i).map (w' i)) {θ : Y → ℂ} (hθ : IsCircleMap θ)
    {p : S → ℂ} (hp : ∀ b z x, |x| ≤ far → θ (u (copy b z, x)) = p z) :
    ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => θ (a i y)) (w i) =
      ∑ i, IsTuraevClass.degree (oN' i) (N' i).isLocalFrameOn (fun y => θ (Ψ.symm (a' i y)))
        (w' i) := by
  obtain ⟨f, hf⟩ := hW
  have h0 : 0 < far := Real.exp_pos _
  have hp' (s x) (hx : |x| ≤ far) : θ (u (.inl s, x)) = p s ∧ θ (u (.inr s, x)) = p s :=
    ⟨hp true s x hx, hp false s x hx⟩
  obtain ⟨G, hG, hGl, hGr⟩ := J.isCylinderJoin.exists_map hΨ hθ.contMDiff hp'
  have hl (t : ℝ) (x : Y) (h : 1 < |t| ∨ x ∉ range fun p => u (p, 0)) :
      G (J.left (t, x)) = θ x := by
    refine hGl _ ?_
    rw [J.isCylinderJoin.source_left, mem_compl_iff, mem_slits_collarTube_iff]
    exact fun h' => h.elim h'.1.not_gt fun h => h h'.2
  have hG1 (z : J.Space) : ‖G z‖ = 1 := by
    by_cases hz : z ∈ J.left.target
    · rw [← J.left.right_inv hz, hGl _ (J.left.map_target hz)]
      exact hθ.norm_eq_one _
    · obtain ⟨⟨s, w⟩, hw, rfl⟩ := J.isCylinderJoin.compl_target.subset hz
      have hw : ‖w‖ = 1 := hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
      rw [hGr s w hw0 (by rw [((fold_mem_slit_iff hw0).2 hw).1, abs_zero]; exact h0.le),
        ← (hp' s 0 (by rw [abs_zero]; exact h0.le)).1]
      exact hθ.norm_eq_one _
  refine Bordism.sum_degree_eq hw hw' (θ := G ∘ f) (r := 0)
    (contMDiffOn_univ.1 (hG.comp_contMDiffOn (hf.source_eq ▸ hf.contMDiffOn)))
    (fun x => hG1 _) (fun i q hq => ?_) (fun i q hq => ?_) hN hN'
  · rw [neg_zero] at hq
    refine (congrArg G (hf.incoming i q hq)).trans (hl _ _ (.inl (lt_abs.2 (.inr ?_))))
    have : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
    linarith
  · refine (congrArg G (hf.outgoing i q hq)).trans (J.apply_neck hΨ hG.continuous (g := θ ∘ Ψ.symm)
      (hΨ.contMDiff_comp_symm hθ.contMDiff h0 hp').1.continuous (fun t x _ hx => ?_) ?_ _)
    · rw [hl _ _ (.inr hx), comp_apply, Ψ.symm_apply_apply]
    · have h1 : 0 < (1 + q.1)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (1 + q.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      exact abs_lt.2 ⟨by linarith, by linarith⟩

variable [CompactSpace S] [T2Space Y] [T2Space Y']

/-- **The two copies of the surface.** -/
theorem Trace.IsPast.sum_degree_dual (hΨ : IsCrossing oS o o' u v Ψ) (ha : IsDivision o a)
    (ha' : IsDivision o' a') (hN : ∀ i, (N i).metric.IsOriented (oN i))
    (hN' : ∀ i, (N' i).metric.IsOriented (oN' i)) (hW : J.IsPast a a' W)
    (hw : ∀ i, s.bundle.HasField (W.incoming i).map (w i))
    (hw' : ∀ i, s.bundle.HasField (W.outgoing i).map (w' i)) {b b' : Bool} {D : Y → ℂ}
    (hD : IsCircleMap D) (hDu : IsDual D fun p : S × ℝ => u (copy b p.1, p.2)) {D' : Y' → ℂ}
    (hD' : IsCircleMap D') (hDv : IsDual D' fun p : S × ℝ => v (copy b' p.1, p.2)) :
    ∑ i, IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (w i) =
      ∑ i, IsTuraevClass.degree (oN' i) (N' i).isLocalFrameOn (fun y => D' (a' i y)) (w' i) := by
  obtain ⟨θ, hθ, hθ1, h1, h2⟩ := hΨ.exists_dual b b'
  have hθ' := (hΨ.contMDiff_comp_symm hθ.contMDiff (Real.exp_pos _)
    fun s x hx => ⟨hθ1 true s x hx, hθ1 false s x hx⟩).1
  have h3 (i) : IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => D (a i y)) (w i) =
      IsTuraevClass.degree (oN i) (N i).isLocalFrameOn (fun y => θ (a i y)) (w i) := by
    have h4 := (ha.isLocalDiffeomorph i).contMDiff
    obtain ⟨hv, hv0, -⟩ := hw i
    exact FramedSlice.degree_congr (hN i) hv hv0 ⟨hD.contMDiff.comp h4, fun y => hD.norm_eq_one _⟩
      ⟨hθ.contMDiff.comp h4, fun y => hθ.norm_eq_one _⟩
      ((h1 D hDu).comp h4.continuous.continuousOn (mapsTo_univ _ _))
  have h3' (i) : IsTuraevClass.degree (oN' i) (N' i).isLocalFrameOn (fun y => D' (a' i y)) (w' i) =
      IsTuraevClass.degree (oN' i) (N' i).isLocalFrameOn (fun y => θ (Ψ.symm (a' i y))) (w' i) := by
    have h4 := (ha'.isLocalDiffeomorph i).contMDiff
    obtain ⟨hv, hv0, -⟩ := hw' i
    exact FramedSlice.degree_congr (hN' i) hv hv0
      ⟨hD'.contMDiff.comp h4, fun y => hD'.norm_eq_one _⟩
      ⟨hθ'.comp h4, fun y => hθ.norm_eq_one _⟩
      ((h2 D' hDv).comp h4.continuous.continuousOn (mapsTo_univ _ _))
  simp_rw [h3, h3']
  exact hW.sum_degree_eq hΨ hN hN' hw hw' hθ hθ1

end FurtherProofs.MonopoleKnot
