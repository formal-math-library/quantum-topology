/-
Tubes squeezed into the left part of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.RightBall
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Invisible
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined

/-!
# Tubes squeezed to the left

Right of the line at `-1/32` the level lies in a parametrised ball, and thin tubes miss a small
ball inside it.  So an isotopy which blows the small ball up carries the thin tubes to the left.

## Main results

* `HandleCalculus.Calculus.exists_squeezed`
-/

noncomputable section

open Set Metric Filter Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open HandleCalculus.Cerf (IsTubes squeezeMix)

namespace HandleCalculus.Calculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d : ℕ} {A : E4 ≃ₗᵢ[ℝ] E4} {α β m : ℝ → ℝ} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → E4} {ψ : SphereThree → Y.carrier} {σ : Fin k → ℝ × ℂ → Y.carrier}
  {T : Fin d → ℝ × ℂ → Y.carrier}

/-- An open set with a point has one off the cores of tubes. -/
theorem exists_mem_notMem_cores (hT : IsTubes T) {U : Set Y.carrier} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ y ∈ U, ∀ i s, T i (s, 0) ≠ y := by
  obtain ⟨y, hy⟩ := hne
  by_cases hcore : ∃ i s, T i (s, 0) = y
  · obtain ⟨i, s, rfl⟩ := hcore
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), T i (s, w) ∈ U :=
      (((hT.contMDiff i).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        |>.eventually_mem (hU.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw, hw0⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨_, hw, fun l t e => hw0 (hT.injective i l s t w 0 e.symm).2.1⟩
  · exact ⟨y, hy, fun i s e => hcore ⟨i, s, e⟩⟩

/-- Tubes whose cores miss a closed set miss it within some radius. -/
theorem exists_radius_notMem (hT : IsTubes T) {B : Set Y.carrier} (hB : IsClosed B)
    (hcore : ∀ i s, T i (s, 0) ∉ B) :
    ∃ r > (0 : ℝ), ∀ i s, ∀ w ∈ ball (0 : ℂ) r, T i (s, w) ∉ B := by
  have h1 : ∀ i, ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) (2 * π), T i (s, w) ∉ B := fun i =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => by
      have hc : Continuous fun q : ℂ × ℝ => T i (q.2, q.1) :=
        (hT.contMDiff i).continuous.comp (continuous_snd.prodMk continuous_fst)
      exact (hc.continuousAt (x := ((0 : ℂ), s))).eventually_mem
        (hB.isOpen_compl.mem_nhds (show T i (s, 0) ∈ Bᶜ from hcore i s))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h1)
  refine ⟨r, hr, fun i s w hw => ?_⟩
  have hp : Periodic (fun t => T i (t, w)) (2 * π) := fun t => hT.periodic i t w
  obtain ⟨t, ht, e⟩ := hp.exists_mem_Ico₀ two_pi_pos s
  rw [e]
  exact hball (by simpa using hw) i t (Ico_subset_Icc_self ht)

/-- **Tubes are squeezed to the left**: they are isotopic to tubes in the part left of `-1/32`. -/
theorem exists_squeezed (h : IsColumnLevel k (rowCentre k) Y j A ψ σ α β m) (hT : IsTubes T) :
    ∃ H : ℝ → Fin d → ℝ × ℂ → Y.carrier,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, IsTubes (H u)) ∧ H 0 = T ∧ ∀ i p, H 1 i p ∈ leftRegion j (1 / 32) := by
  obtain ⟨f, R, hf, hfi, -, hfs⟩ := exists_rightBall h
  have hfc : Continuous f := hf.contMDiff.continuous
  have hUo : IsOpen (range f) := hf.isLocalHomeomorph.isOpenMap.isOpen_range
  have hUc : IsPreconnected (range f) := isPreconnected_range hfc
  -- a point of the ball off the cores is moved to the middle
  obtain ⟨y, hyU, hy⟩ := exists_mem_notMem_cores hT hUo (range_nonempty f)
  obtain ⟨g, hg, hgy⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3) hUo hUc hyU
    (mem_range_self 0)
  obtain ⟨δ, hδ, hcore⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ closedBall (0 : E3) δ, ∀ i s,
      g (T i (s, 0)) ≠ f x := by
    have hK : IsClosed (⋃ i, range fun s : ℝ => g (T i (s, 0))) := by
      refine isClosed_iUnion_of_finite fun i => ?_
      rw [← Periodic.image_Icc (f := fun s : ℝ => g (T i (s, 0)))
        (fun s => congrArg g (hT.periodic i s 0)) two_pi_pos 0]
      exact (isCompact_Icc.image (hg.contMDiff.continuous.comp ((hT.contMDiff i).continuous.comp
        (continuous_id.prodMk continuous_const)))).isClosed
    have hev : ∀ᶠ x in 𝓝 (0 : E3), f x ∈ (⋃ i, range fun s : ℝ => g (T i (s, 0)))ᶜ :=
      hfc.continuousAt.eventually_mem (hK.isOpen_compl.mem_nhds fun hm => by
        obtain ⟨i, s, e⟩ := mem_iUnion.1 hm
        exact hy i s (hg.bijective.injective (e.trans hgy.symm)))
    obtain ⟨δ, hδ, hb⟩ := nhds_basis_closedBall.mem_iff.1 hev
    exact ⟨δ, hδ, fun x hx i s e => hb hx (mem_iUnion.2 ⟨i, s, e⟩)⟩
  -- the small ball is blown up
  set c := δ / (|R| + 1)
  have hc : 0 < c := div_pos hδ (by positivity)
  obtain ⟨L, hL, hLe⟩ := Canon.LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := c • ContinuousLinearMap.id ℝ E3) (by
      rw [show (c • ContinuousLinearMap.id ℝ E3).toLinearMap = c • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hc _) R
  obtain ⟨G, hG, -, hGr⟩ := (Canon.isIsotopicToIdIn_extendById_of_supported hf hfi
    (U := range f) subset_rfl hL).exists_inverse
  have hmove : ∀ y', (∀ x ∈ closedBall (0 : E3) δ, y' ≠ f x) →
      G y' ∈ leftRegion j (1 / 32) := fun y' hy' => by
    show planeAbscissa j (G y') < -(1 / 32)
    refine not_le.1 fun hle => ?_
    obtain ⟨x, hx, e⟩ := hfs _ hle
    refine hy' (L x) ?_ ?_
    · rw [hLe x hx, mem_closedBall_zero_iff]
      show ‖c • x‖ ≤ δ
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      calc c * ‖x‖ ≤ c * (|R| + 1) := mul_le_mul_of_nonneg_left
            (by linarith [mem_closedBall_zero_iff.1 hx, le_abs_self R]) hc.le
        _ = δ := div_mul_cancel₀ _ (by positivity)
    · rw [← Canon.extendById_apply hfi, e, hGr]
  -- thin tubes miss the small ball
  obtain ⟨Φ₁, hΦ₁, -, -, hΦ₁g, -⟩ := id hg
  obtain ⟨r, hr, hthin⟩ := exists_radius_notMem (T := fun i => Φ₁ 1 ∘ T i)
    (isTubes_comp_diffeomorph hT (Φ₁ 1))
    ((isCompact_closedBall (0 : E3) δ).image hfc).isClosed fun i s ⟨x, hx, e⟩ =>
      hcore x hx i s (by simpa [hΦ₁g] using e.symm)
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hG.comp hg
  set C : ℝ → ℝ := fun u => 1 - smoothTransition u
  set D : ℝ → ℝ := fun u => smoothTransition u * (r / 2)
  have hC : ∀ u, 0 ≤ C u := fun u => sub_nonneg.2 (smoothTransition.le_one u)
  have hD : ∀ u, 0 ≤ D u := fun u => mul_nonneg (smoothTransition.nonneg u) (half_pos hr).le
  have hCD : ∀ u, 0 < C u + D u := fun u => by
    rcases eq_or_lt_of_le (smoothTransition.le_one u) with h' | h'
    · simp [C, D, h', hr]
    · linarith [hD u, (sub_pos.2 h' : 0 < C u)]
  refine ⟨fun u i => Φ u ∘ fun p => T i (p.1, squeezeMix (C u) (D u) p.2), fun i => ?_,
    fun u => isTubes_comp_diffeomorph ?_ (Φ u), ?_, fun i p => ?_⟩
  · exact hΦ.comp (contMDiff_fst.prodMk (Cerf.contMDiff_mix (K := fun _ => T)
      (fun i => (hT.contMDiff i).comp contMDiff_snd) contDiff_id
      (contDiff_const.sub smoothTransition.contDiff)
      (smoothTransition.contDiff.mul contDiff_const) i))
  · exact Cerf.isTubes_squeezeMix hT.contMDiff hT.periodic (S := univ)
      (fun i s w _ => hT.mfderiv_bijective i (s, w))
      (fun i l s t w _ w' _ => hT.injective i l s t w w') (hC u) (hD u) (hCD u)
      fun _ => mem_univ _
  · funext i p
    simp [C, D, hΦ0, squeezeMix, smoothTransition.zero]
  · have hw := Cerf.norm_squeezeMix_zero_lt (half_pos hr) p.2
    simp only [C, D, comp_apply, smoothTransition.one, sub_self, one_mul, hΦ1]
    refine hmove _ fun x hx e => hthin i p.1 (squeezeMix 0 (r / 2) p.2) ?_ ⟨x, hx, ?_⟩
    · rw [mem_ball_zero_iff]
      linarith
    · simpa [hΦ₁g] using e.symm

end HandleCalculus.Calculus

end
