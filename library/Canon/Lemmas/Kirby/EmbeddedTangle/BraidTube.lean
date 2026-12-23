/-
The strands of a braid as a tube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.TubeShift
import Canon.Lemmas.Manifold.PlaneBraidMotion

/-!
# Tubes of braids

A tangle all strands of which rise is a tube over its whole height.

## Main results

* `Kirby.exists_isTube_of_graphs`: the tube, with coordinates that keep the horizontal disks round
  all strands.
-/

open Filter Function Metric Set TangleB Manifold
open scoped ContDiff Topology

noncomputable section

namespace Kirby

/-- A tube may be made smaller. -/
theorem IsTube.mono {S : Set (ℝ × ℝ × ℝ)} {B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O O' : Set (ℝ × ℝ × ℝ)}
    {P : Set (ℝ × ℝ)} (h : IsTube S B O P) (hO : IsOpen O') (hOO : O' ⊆ O) : IsTube S B O' P :=
  ⟨hO, h.contDiffOn.mono hOO, h.injOn.mono hOO, fun q hq => h.bijective_fderiv q (hOO hq), h.finite,
    fun q hq => h.mem_iff q (hOO hq), fun q hq => h.fderiv_apply q (hOO hq)⟩

/-- **The tube of a braid.**  The graphs of the functions `P i` over the unit interval, which have
their values in the open set `V` of the plane, form a tube.  Its coordinates keep the heights and
the horizontal disks round `V`. -/
theorem exists_isTube_of_graphs {ι : Type*} [Finite ι] {P : ι → ℝ → ℝ × ℝ}
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hPV : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, P i t ∈ V)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective fun i => P i t) {S : Set (ℝ × ℝ × ℝ)}
    (hS : ∀ p, p.2.2 ∈ Ioo (0 : ℝ) 1 → (p ∈ S ↔ ∃ i, (p.1, p.2.1) = P i p.2.2)) :
    ∃ B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsTube S B (Ioo 0 1 ×ˢ univ) (range fun i => P i 0) ∧
      ∀ D, V ⊆ D → ∀ t, B '' ({t} ×ˢ D) = {p | (p.1, p.2.1) ∈ D ∧ p.2.2 = t} := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  obtain ⟨Φ, δ, hδ, hΦ, hγ⟩ := exists_isSupportedFamily_braid (γ := fun i t => e.symm (P i t))
    (hV.preimage e.continuous) (fun i => e.symm.contDiff.comp (hP i))
    (fun i t ht => by simpa using hPV i t ht)
    fun t ht i j h => hinj t ht (e.symm.injective h)
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  let F : (ℝ → ℂ → ℂ) → ℝ → ℝ × ℝ → ℝ × ℝ := fun Ψ t w => e (Ψ t (e.symm w))
  have hF : ∀ {Ψ : ℝ → ℂ → ℂ}, ContDiff ℝ ∞ (uncurry Ψ) → ContDiff ℝ ∞ (uncurry (F Ψ)) :=
    fun hΨ => e.contDiff.comp
      (hΨ.comp (contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)))
  have hFF : ∀ t w, F Φ' t (F Φ t w) = w ∧ F Φ t (F Φ' t w) = w := fun t w => by
    simp [F, (hinv t _).1, (hinv t _).2]
  have hF0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, ‖e.symm w - e.symm (P i 0)‖ < δ →
      F Φ t w = w + (P i t - P i 0) := fun i t ht w hw => by
    simp only [F, hγ i t ht _ hw, map_add, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  let B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => ((F Φ q.1 q.2).1, (F Φ q.1 q.2).2, q.1)
  let B' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.2.2, F Φ' p.2.2 (p.1, p.2.1))
  have hB : ContDiff ℝ ∞ B := (contDiff_fst.comp (hF hΦ.1)).prodMk
    ((contDiff_snd.comp (hF hΦ.1)).prodMk contDiff_fst)
  have hB' : ContDiff ℝ ∞ B' := contDiff_snd.snd.prodMk
    ((hF hΦ'.1).comp (contDiff_snd.snd.prodMk (contDiff_fst.prodMk contDiff_snd.fst)))
  have hBB : LeftInverse B' B := fun q => Prod.ext rfl (hFF q.1 q.2).1
  refine ⟨B, ⟨isOpen_Ioo.prod isOpen_univ, hB.contDiffOn, hBB.injective.injOn, fun q _ => ?_,
    finite_range _, ?_, ?_⟩, fun D hD t => ?_⟩
  · have h1 : (fderiv ℝ B' (B q)).comp (fderiv ℝ B q) = ContinuousLinearMap.id ℝ _ := by
      rw [← fderiv_comp q (hB'.differentiable (by simp) _) (hB.differentiable (by simp) q),
        hBB.comp_eq_id, fderiv_id]
    have h2 : Injective (fderiv ℝ B q) :=
      LeftInverse.injective (g := fderiv ℝ B' (B q)) fun v => DFunLike.congr_fun h1 v
    exact ⟨h2, LinearMap.injective_iff_surjective.1
      (show Injective (fderiv ℝ B q : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ) from h2)⟩
  · rintro ⟨t, w⟩ ⟨ht, -⟩
    have ht' := Ioo_subset_Icc_self ht
    rw [hS (B (t, w)) ht]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h1 : F Φ t w = F Φ t (P i 0) := by
        rw [hF0 i t ht' (P i 0) (by simpa using hδ), add_sub_cancel]
        exact hi
      have h2 := congrArg (F Φ' t) h1
      rw [(hFF t _).1, (hFF t _).1] at h2
      exact h2.symm
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      show F Φ t (P i 0) = P i t
      rw [hF0 i t ht' (P i 0) (by simpa using hδ), add_sub_cancel]
  · rintro ⟨t, w⟩ ⟨ht, -⟩ ⟨i, rfl⟩
    -- near the strand the plane is translated
    have h1 : HasDerivAt (fun s : ℝ => (t, P i 0) + s • ((0 : ℝ), (0 : ℝ), (-1 : ℝ)))
        (0, 0, -1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (-1 : ℝ))).const_add
        (t, P i 0)
    have h2 := (hB.differentiable (by simp) ((t, P i 0) + (0 : ℝ) • (0, 0, -1))).hasFDerivAt
      |>.comp_hasDerivAt 0 h1
    rw [zero_smul, add_zero] at h2
    have h3 : HasDerivAt (fun s : ℝ => ((P i t).1, (P i t).2, t) + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))
        (0, -1, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ), (0 : ℝ))).const_add
        ((P i t).1, (P i t).2, t)
    refine h2.unique (h3.congr_of_eventuallyEq ?_)
    have h4 : Continuous fun s : ℝ => ‖e.symm (P i 0 + s • (0, -1)) - e.symm (P i 0)‖ :=
      ((e.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
        continuous_const).norm
    filter_upwards [h4.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)] with s hs
    have h5 : F Φ t (P i 0 + s • (0, -1)) = P i t + s • (0, -1) := by
      rw [hF0 i t (Ioo_subset_Icc_self ht) _ hs]
      abel
    have h6 : B ((t, P i 0) + s • (0, 0, -1)) =
        ((F Φ t (P i 0 + s • (0, -1))).1, (F Φ t (P i 0 + s • (0, -1))).2, t) := by
      simp [B]
    rw [comp_apply, h6, h5]
    simp
  · have hm : ∀ w, F Φ t w ∈ D ↔ w ∈ D := fun w => by
      have h := (hΦ.mono (preimage_mono hD)).mem_iff t (e.symm w)
      rwa [mem_preimage, mem_preimage, e.apply_symm_apply] at h
    ext ⟨x, y, z⟩
    constructor
    · rintro ⟨⟨_, w⟩, ⟨rfl, hw⟩, h⟩
      rw [← h]
      exact ⟨(hm w).2 hw, rfl⟩
    · rintro ⟨h, rfl⟩
      refine ⟨(z, F Φ' z (x, y)), ⟨rfl, (hm _).1 (by rwa [(hFF _ _).2])⟩, ?_⟩
      simp only [B, (hFF _ _).2]

end Kirby

end
