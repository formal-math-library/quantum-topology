/-
Solid tori in a surgered 3-manifold, and maps that are glued along them.
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.FurtherTheory.NullMove.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# Maps on surgered manifolds

A surgery takes thin solid tori about the knot to thin solid tori about the new core.  A map off a
thin solid torus and a map of the new solid torus make up one map of the surgered manifold.

## Main results

* `InstantonKnot.newTube_or_of_isFramedSurgery`: the points of the surgered manifold.
* `InstantonKnot.exists_glued_of_isFramedSurgery`: maps of the surgered manifold.
-/

open scoped Manifold ContDiff Topology
open Set Metric Clasper FurtherTheory.NullMove

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {κ : ℝ × ℂ → M} {f : M → N} {ν : ℝ × ℂ → N}

/-- The solid tori in a framed solid torus are closed. -/
theorem isClosed_image_of_isFramedTubes (h : IsFramedTubes o fun _ : Unit => κ) {a : ℝ}
    (ha : a ≤ 1) : IsClosed (κ '' (univ ×ˢ closedBall 0 a)) := by
  have h1 : κ '' (univ ×ˢ closedBall 0 a) = κ '' (Icc 0 (2 * Real.pi) ×ˢ closedBall 0 a) := by
    refine Subset.antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    have hw' : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.1 hw).trans ha
    obtain ⟨s, hs, hst⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => κ (t, w))
      (fun t => h.periodic () t hw') Real.two_pi_pos t
    exact ⟨(s, w), ⟨Ico_subset_Icc_self hs, hw⟩, hst.symm⟩
  rw [h1]
  exact ((isCompact_Icc.prod (isCompact_closedBall 0 a)).image_of_continuousOn
    ((h.2.1 ()).continuousOn.mono (prod_mono (subset_univ _)
      (closedBall_subset_closedBall ha)))).isClosed

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] in
/-- The core lies in each solid torus. -/
theorem tubeCores_subset (κ : ℝ × ℂ → M) {a : ℝ} (ha : 0 ≤ a) :
    (GraphClasper.tubeCores fun _ : Unit => κ) ⊆ κ '' (univ ×ˢ closedBall 0 a) :=
  iUnion_subset fun _ => range_subset_iff.2 fun t =>
    ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self ha⟩, rfl⟩

omit [T2Space M] in
/-- A point of a surgered manifold is in a thin new solid torus or comes from a point off the old
one. -/
theorem newTube_or_of_isFramedSurgery (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (y : N) : (∃ q : ℝ × ℂ, ‖q.2‖ ≤ a ∧ ν q = y) ∨
      ∃ p ∉ κ '' (univ ×ˢ closedBall 0 a), f p = y := by
  rcases mem_or_mem_of_isFramedSurgery h y with ⟨p, hp, rfl⟩ | ⟨x, ⟨s, v⟩, hq, rfl⟩
  · by_cases hpD : p ∈ κ '' (univ ×ˢ closedBall 0 a)
    · obtain ⟨⟨t, w⟩, hw, rfl⟩ := hpD
      have hw' : ‖w‖ ≤ a := mem_closedBall_zero_iff.1 hw.2
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hp (mem_iUnion.2 ⟨(), t, rfl⟩)
      have h1 := h.2.2.2.2.2.2.2.2.2 () t w.arg ‖w‖ ⟨norm_pos_iff.2 hw0, hw'.trans_lt ha⟩
      rw [Complex.norm_mul_exp_arg_mul_I] at h1
      exact .inl ⟨_, by simpa [Complex.norm_exp_ofReal_mul_I] using hw', h1.symm⟩
    · exact .inr ⟨p, hpD, rfl⟩
  · rcases le_or_gt ‖v‖ a with hv | hv
    · exact .inl ⟨(s, v), hv, rfl⟩
    · have hv1 := mem_ball_zero_iff.1 hq.2
      obtain ⟨h1, -, h2⟩ :=
        apply_tube_of_isFramedSurgery h () s (norm_pos_iff.1 (ha0.trans_lt hv)) hv1
      refine .inr ⟨_, ?_, h2⟩
      rintro ⟨p, hp, hpv⟩
      have h3 := ((h.1.2.2.2 () () p ⟨mem_univ _, closedBall_subset_closedBall ha.le hp.2⟩ _
        ⟨mem_univ _, mem_closedBall_zero_iff.2 (h1.trans_le hv1.le)⟩).1 hpv).2.1
      exact hv.not_ge (((congrArg norm h3).trans h1).symm.trans_le (mem_closedBall_zero_iff.1 hp.2))

omit [T2Space M] in
/-- A point off the new solid torus comes from a point off the old one. -/
theorem exists_eq_of_notMem_newTube (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    {y : N} (hy : y ∉ solidTorus (ν ∘ halfDisc)) :
    ∃ p ∉ κ '' (univ ×ˢ closedBall 0 (1 / 2)), f p = y := by
  refine (newTube_or_of_isFramedSurgery h (by norm_num) (by norm_num) y).resolve_left ?_
  rintro ⟨⟨s, w⟩, hw, rfl⟩
  refine hy ⟨(s, (2 : ℝ) • w), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, by simp [halfDisc]⟩
  rw [norm_smul, Real.norm_of_nonneg zero_le_two]
  linarith [hw]

omit [T2Space M] in
/-- A set off the old solid torus goes to one off the new solid torus. -/
theorem disjoint_newTube (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν) {w : Set M}
    (hw : Disjoint w (solidTorus κ)) : Disjoint (f '' w) (solidTorus (ν ∘ halfDisc)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨⟨s, v⟩, hv, e⟩
  have hpκ := disjoint_left.1 hw hp
  have hpc : p ∉ GraphClasper.tubeCores fun _ : Unit => κ :=
    fun hc => hpκ (tubeCores_subset κ zero_le_one hc)
  have hv1 : ‖(halfDisc (s, v)).2‖ < 1 := by
    rw [norm_halfDisc_snd]
    linarith [mem_closedBall_zero_iff.1 hv.2]
  rcases eq_or_ne (halfDisc (s, v)).2 0 with h0 | h0
  · exact h.2.2.2.2.2.2.2.1 () s ⟨p, hpc, e.symm.trans (congrArg ν (Prod.ext rfl h0))⟩
  · obtain ⟨h1, h2, h3⟩ := apply_tube_of_isFramedSurgery h () s h0 hv1
    have h4 := h.2.2.1 h2 hpc (h3.trans e)
    exact hpκ (h4 ▸ ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2 (h1.trans_le hv1.le)⟩, rfl⟩)

/-- **Maps on a surgered manifold.**  A map off a thin solid torus and a map of the new solid torus
which agree make up one map. -/
theorem exists_glued_of_isFramedSurgery (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν)
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) {X : ℝ × ℂ → ℂ} (hX : ContDiff ℝ ∞ X)
    (hper : ∀ s t : ℝ, Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) →
      ∀ w, X (s, w) = X (t, w)) {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 1)
    (hθX : ∀ t φ r : ℝ, r ∈ Ioo a 1 → θ (κ (t, (r : ℂ) * Complex.exp (φ * Complex.I))) =
      X (-φ, (r : ℂ) * Complex.exp (t * Complex.I))) :
    ∃ η : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η ∧
      (∀ p ∉ κ '' (univ ×ˢ closedBall 0 a), η (f p) = θ p) ∧
        ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → η (ν q) = X q := by
  classical
  set D := κ '' (univ ×ˢ closedBall 0 a)
  have hD : ∀ p ∉ D, p ∉ GraphClasper.tubeCores fun _ : Unit => κ := fun p =>
    mt (tubeCores_subset κ ha0 ·)
  have hfν : ∀ p ∉ D, ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → f p = ν q → θ p = X q := by
    rintro p hp ⟨s, w⟩ hw hpq
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact h.2.2.2.2.2.2.2.1 () s ⟨p, hD p hp, hpq⟩
    obtain ⟨h1, h2, h3⟩ := apply_tube_of_isFramedSurgery h () s hw0 hw
    obtain rfl := h.2.2.1 (hD p hp) h2 (hpq.trans h3.symm)
    have h4 : a < ‖w‖ := not_le.1 fun h4 => hp ⟨_, ⟨mem_univ _, by
      rwa [mem_closedBall_zero_iff, h1]⟩, rfl⟩
    rw [hθX _ _ _ ⟨h4, hw⟩, neg_neg, Complex.norm_mul_exp_arg_mul_I]
  let η : N → ℂ := fun y => if hy : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ ν q = y then X hy.choose else
    if hy : ∃ p ∉ D, f p = y then θ hy.choose else 0
  have hην : ∀ q : ℝ × ℂ, ‖q.2‖ < 1 → η (ν q) = X q := fun q hq => by
    have hy : ∃ q' : ℝ × ℂ, ‖q'.2‖ < 1 ∧ ν q' = ν q := ⟨q, hq, rfl⟩
    obtain ⟨-, h1, h2⟩ := (h.2.2.2.2.2.2.1 () () _ ⟨mem_univ _, mem_ball_zero_iff.2
      hy.choose_spec.1⟩ q ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩).1 hy.choose_spec.2
    simp only [η, dif_pos hy]
    exact (congrArg (fun w => X (hy.choose.1, w)) h1).trans (hper _ _ h2 _)
  have hηf : ∀ p ∉ D, η (f p) = θ p := fun p hp => by
    by_cases hy : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ ν q = f p
    · obtain ⟨q, hq, hqp⟩ := hy
      rw [← hqp, hην q hq, hfν p hp q hq hqp.symm]
    · have hy' : ∃ p' ∉ D, f p' = f p := ⟨p, hp, rfl⟩
      simp only [η, dif_neg hy, dif_pos hy']
      rw [h.2.2.1 (hD _ hy'.choose_spec.1) (hD p hp) hy'.choose_spec.2]
  refine ⟨η, fun y => ?_, hηf, hην⟩
  by_cases hy : ∃ q : ℝ × ℂ, ‖q.2‖ < 1 ∧ ν q = y
  · obtain ⟨q, hq, rfl⟩ := hy
    have hq' : q ∈ univ ×ˢ ball (0 : ℂ) 1 := ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩
    have hev := (isOpen_univ.prod isOpen_ball).mem_nhds hq'
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) ((h.2.2.2.2.1 ()).contMDiffAt hev)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.2.2.1 () _ hq'))
      hX.contMDiff.contMDiffAt
      (Filter.eventually_of_mem hev fun p hp => hην p (mem_ball_zero_iff.1 hp.2))
  · obtain ⟨p, hp, rfl⟩ := (newTube_or_of_isFramedSurgery h ha0 ha y).resolve_left
      fun ⟨q, hq, e⟩ => hy ⟨q, hq.trans_lt ha, e⟩
    have hev := (isClosed_image_of_isFramedTubes h.1 ha.le).isOpen_compl.mem_nhds hp
    have hev' := h.1.isCompact_tubeCores.isClosed.isOpen_compl.mem_nhds (hD p hp)
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (h.2.1.contMDiffAt hev')
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.2.2.1 p (hD p hp)))
      hθ.contMDiffAt (Filter.eventually_of_mem hev hηf)

end FurtherProofs.InstantonKnot
