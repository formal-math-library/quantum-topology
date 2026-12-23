/-
A slide is an isotopy in the level above the other handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.SlideSquare
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Down
import Mathlib.Analysis.Complex.Isometry

/-!
# A slide in the level above the other handles

Let one node slide to another in the level of a node of a field, their unmoved tubes being tubes
of the latter up to reparametrisation.  Let a cut have below it exactly the zeros of index at most
two other than the one of the moved tube.  In its level the hole of the slide is filled, so there
the moved tube, narrowed, is isotopic to the new one.

## Main results

* `HandleCalculus.exists_reparam_box`: a reparametrisation of a tube is one of its box.
* `HandleCalculus.exists_isotopic_crossPoint_of_isSlideAlong`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- A rotation or reflection of the circle with a reflection of the normal plane extends to a
linear change of the coordinates of a box. -/
theorem exists_reparam_box (a : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {σ : ℂ → ℂ}
    (hσ : σ = id ∨ σ = starRingEnd ℂ) :
    ∃ L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ), (∀ p ∈ boxDomain, L p ∈ (boxDomain : Set (ℂ × ℂ))) ∧
      (∀ t p, boxFlow t (L p) = L (boxFlow t p)) ∧
      ∀ s w, L (boxSide (s, w)) = boxSide (a + ε * s, σ w) := by
  obtain ⟨E, hE⟩ : ∃ E : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ s, E (Circle.exp s : ℂ) = (Circle.exp (ε * s) : ℂ) := by
    rcases hε with rfl | rfl
    · exact ⟨.refl ℝ ℂ, fun s => by simp⟩
    · refine ⟨Complex.conjLIE, fun s => ?_⟩
      rw [Complex.conjLIE_apply, neg_one_mul, Circle.exp_neg, Circle.coe_inv_eq_conj]
  obtain ⟨S, hS⟩ : ∃ S : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w, S w = σ w := by
    rcases hσ with rfl | rfl
    exacts [⟨.refl ℝ ℂ, fun w => rfl⟩, ⟨Complex.conjLIE, fun w => rfl⟩]
  set R : ℂ ≃ₗᵢ[ℝ] ℂ := E.trans (rotation (Circle.exp a))
  refine ⟨R.toContinuousLinearEquiv.prodCongr S.toContinuousLinearEquiv,
    fun p hp => ⟨(R.norm_map _).trans_lt hp.1, (S.norm_map _).trans_lt hp.2⟩,
    fun t p => Prod.ext (R.map_smul _ _).symm (S.map_smul _ _).symm, fun s w => ?_⟩
  refine Prod.ext ?_ ?_
  · show R (Circle.exp s : ℂ) = _
    simp only [R, LinearIsometryEquiv.trans_apply, hE, boxSide, rotation_apply, Circle.exp_add,
      Circle.coe_mul]
  · show S (squash w) = squash (σ w)
    rw [← hS, squash, squash, S.map_smul, S.norm_map]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {N A B : Node M}

/-- A slide is an isotopy in the level above all other handles. -/
theorem exists_isotopic_crossPoint_of_isSlideAlong (hf : IsMorseFunction (𝓡 4) f)
    (hX : IsPseudoGradient f X) (hN : IsFieldNode X φ N) (hA : A.IsRegular) (hB : B.IsRegular)
    (hlev : A.level = N.level) {e : Fin A.count ≃ Fin B.count} {i j : Fin A.count} {Φ : ℂ × ℝ → M}
    (hs : A.IsSlideAlong B e i j Φ) (e₀ : Fin A.count ≃ Fin N.count)
    (htube : ∀ k, k ≠ i → ∃ (a ε : ℝ) (σ : ℂ → ℂ), (ε = 1 ∨ ε = -1) ∧
      (σ = id ∨ σ = starRingEnd ℂ) ∧
      ∀ s w, ‖w‖ ≤ 1 → A.tube k (s, w) = N.tube (e₀ k) (a + ε * s, σ w))
    {b : M → ℝ} (hb : IsFlowCut X b)
    (hneg : ∀ p k, IsLinearZero X p k → (b p < 0 ↔
      k ≤ 2 ∧ ¬Tendsto (fun t => φ t (N.tube (e₀ i) (0, 0))) atTop (𝓝 p))) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧
      (∀ p : ℝ × ℂ, A.tube i (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b ∧
        B.tube (e i) (p.1, shrinkDisc l p.2) ∈ IsFlowCut.crossed φ b) ∧
      AreIsotopicTubes {x | b x = 0}
        (fun _ : Fin 1 => fun p => crossPoint φ b (A.tube i (p.1, shrinkDisc l p.2)))
        (fun _ : Fin 1 => fun p => crossPoint φ b (B.tube (e i) (p.1, shrinkDisc l p.2))) := by
  -- the cores of the other tubes of the node of the field are cores of unmoved tubes
  have hcore : ∀ k, k ≠ e₀ i → ∀ s, ∃ k₀ s₀, k₀ ≠ i ∧ N.tube k (s, 0) = A.tube k₀ (s₀, 0) := by
    intro k hk s
    have hk₀ : e₀.symm k ≠ i := fun h => hk (by rw [← h, e₀.apply_symm_apply])
    obtain ⟨a, ε, σ, hε, hσ, h⟩ := htube _ hk₀
    refine ⟨e₀.symm k, ε * (s - a), hk₀, ?_⟩
    rw [h _ 0 (by simp), e₀.apply_symm_apply]
    rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  -- the box at the handle slid over
  obtain ⟨c, hc, hdisc, hcen, hside⟩ := hN.exists_boxes
  obtain ⟨a, ε, σ, hε, hσ, hj⟩ := htube j hs.1.symm
  obtain ⟨L, hLd, hLf, hLs⟩ := exists_reparam_box a hε hσ
  have h00 : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  obtain ⟨hfar, Ξ, hΞs, hΞi, hΞd, hΞm, hΞ2, hΞΦ⟩ := exists_filledSquare hf hX hN hb hneg hs hlev
    (d := fun p => c (e₀ j) (L p)) (isFlowBox_precomp (hc (e₀ j)) L hLd hLf)
    (by rw [map_zero]; exact (hcen _).2 ⟨e₀ j, rfl⟩)
    (by
      rw [map_zero]
      exact fun h => disjoint_left.1 (hdisc (e₀.injective.ne hs.1)) ⟨0, h00, rfl⟩ ⟨0, h00,
        tendsto_nhds_unique h (tendsto_tube_core hN hc hside (e₀ i) 0)⟩)
    (fun s w hw => by rw [hLs, hj s w hw]; exact hside _ _ _) hcore
  obtain ⟨-, -, -, -, -, -, -, -, hiwin, hform, hout⟩ := hs
  set l : ℝ := 1 / 2
  have hl : (0 : ℝ) < l := by norm_num [l]
  have hl1 : l ≤ 1 := by norm_num [l]
  set g : ℂ → ℂ := shrinkDisc l
  have hg1 : ∀ w, ‖g w‖ ≤ 1 := fun w =>
    (norm_shrinkDisc_le hl le_rfl w).trans (by norm_num [l])
  have hgs : ContDiff ℝ ∞ g := contDiff_shrinkDisc hl.le hl1
  have hgi : Injective g := shrinkDisc_injective hl hl1
  have hgd : ∀ w, Injective (fderiv ℝ g w) := fderiv_shrinkDisc_injective hl hl1
  have hAl : ∀ p, A.tube i p ∈ N.level := fun p => hlev ▸ hA.isTubeSystem.mem i p
  have hc₁ : ∀ p, A.tube i p ∈ IsFlowCut.crossed φ b := fun p =>
    mem_crossed_of_level hf hX hN hb hneg (hAl p) fun k hk s h => by
      obtain ⟨k₀, s₀, hk₀, hks⟩ := hcore k hk s
      exact hk₀ (hA.isTubeSystem.injective i k₀ p.1 s₀ p.2 0 (h.trans hks)).1.symm
  have hgr : ∀ {t : ℝ}, |t| < 1 / 2 → ∀ w,
      A.tube i (t, g w) = Φ (slideArc 0 (t, g w)) ∧
      B.tube (e i) (t, g w) = Φ (slideArc 1 (t, g w)) := fun {t} ht w => by
    obtain ⟨h1, h2⟩ := hform (16 * t) (g w) (by rw [abs_mul]; norm_num; linarith) (hg1 w)
    rw [mul_div_cancel_left₀ t (by norm_num : (16 : ℝ) ≠ 0)] at h1 h2
    exact ⟨by rw [h1, slideArc_zero], by rw [h2, slideArc_one]⟩
  have hline : ∀ {t : ℝ}, |t| < 1 / 2 → ∀ w, slideArc 0 (t, g w) ∈ crossingDomain ∧
      2 ≤ ‖(slideArc 0 (t, g w)).1‖ := fun {t} ht w => by
    refine ⟨slideArc_mem (by norm_num) ht (hg1 w),
      le_trans ?_ ((neg_le_abs _).trans (Complex.abs_im_le_norm _))⟩
    rw [slideArc_im]
    linarith [(abs_le.1 ((Complex.abs_re_le_norm (g w)).trans (hg1 w))).2]
  have hc₂ : ∀ p : ℝ × ℂ, B.tube (e i) (p.1, g p.2) ∈ IsFlowCut.crossed φ b := by
    rintro ⟨s, w⟩
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
    rw [apply_add_int (hB.isTubeSystem.periodic (e i)) n t (g w)]
    by_cases hw : |t| < 1 / 2
    · rw [(hgr hw w).2]
      exact hfar _ (slideArc_mem (by norm_num) hw (hg1 w)) (two_le_norm_slideArc t (hg1 w))
    · rw [hout t (g w) (hg1 w) fun k => ?_]
      · exact hc₁ _
      · rcases eq_or_ne k 0 with rfl | hne
        · simp only [Int.cast_zero, zero_mul, sub_zero]
          linarith [not_lt.1 hw]
        · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
            rw [← Int.cast_abs]
            exact_mod_cast Int.one_le_abs hne
          have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * (2 * Real.pi)) t
          rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_sub_comm] at h2
          have h3 : |t| ≤ Real.pi := abs_le.2 ⟨ht.1.le, ht.2⟩
          nlinarith [mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le, Real.pi_gt_three]
  refine ⟨l, hl, hl1, fun p => ⟨hc₁ _, hc₂ p⟩, ?_⟩
  have hgT : IsTubeSystem ({x | N.cut x = 0} ∩ IsFlowCut.crossed φ b)
      fun (_ : Fin 1) (p : ℝ × ℂ) => A.tube i p :=
    { contMDiff := fun _ => hA.isTubeSystem.contMDiff i
      periodic := fun _ => hA.isTubeSystem.periodic i
      mfderiv_injective := fun _ => hA.isTubeSystem.mfderiv_injective i
      injective := fun a a' s t w w' h =>
        ⟨Subsingleton.elim _ _, (hA.isTubeSystem.injective i i s t w w' h).2⟩
      mem := fun _ p => ⟨hAl p, hc₁ p⟩ }
  refine areIsotopicTubes_of_square hΞs hΞi hΞd hΞm
    ((hgT.comp_normal hgs hgi hgd).crossPoint hb hN.isFlowCut hN.isFlow)
    (fun t w => congrArg (crossPoint φ b) (hB.isTubeSystem.periodic (e i) t (g w)))
    hgs hgi hgd hg1 (fun s w => ?_) (fun t w ht => ?_) (fun t w ht => ?_)
    fun s w hsk => congrArg (crossPoint φ b) (hout s (g w) (hg1 w) hsk)
  · rintro ⟨p, hp, hpe⟩
    exact hiwin s (g w) (hg1 w) (hΞΦ p hp _ (hAl _) (hc₁ _) hpe.symm)
  · rw [hΞ2 _ (hline ht w).1 (hline ht w).2, (hgr ht w).1]
  · rw [hΞ2 _ (slideArc_mem (by norm_num) ht (hg1 w)) (two_le_norm_slideArc t (hg1 w)),
      (hgr ht w).2]

end HandleCalculus

end
