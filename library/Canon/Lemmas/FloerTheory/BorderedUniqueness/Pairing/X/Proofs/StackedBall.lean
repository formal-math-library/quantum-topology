/-
A ball and a box glued along a disc of their boundaries.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamModels
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.ProductCutBall
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Proofs.Push

/-!
# A ball and a box glued along a disc

A map of a closed ball and a map of a box into a three-manifold that agree on a disc in the sphere
and in the top of the box, and are injective on the open pieces with the open disc, put an open
ball into the manifold: read both as cylinders over the disc and stack them.

## Main result

* `FloerTheory.BorderedUniqueness.nonempty_homeomorph_stackedBall`: the open ball.
-/

open scoped Manifold ContDiff unitInterval
open Set Metric Function Topology BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The box over the unit square, as the image of the ball. -/
private theorem exists_boxChart : ∃ P : E3 ≃ₜ (ℝ × ℝ) × ℝ,
    (∀ x, ‖x‖ ≤ 1 ↔ P x ∈ (Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x, ‖x‖ < 1 ↔ P x ∈ (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1 := by
  obtain ⟨f, hf⟩ := FarFloer.LensSpace.exists_homeomorph_norm_eq
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E3 =
      Module.finrank ℝ ((ℝ × ℝ) × ℝ) by simp))
  refine ⟨f.trans ((Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).trans
    (Homeomorph.addRight ((2⁻¹, 2⁻¹), 2⁻¹))), fun x => ?_, fun x => ?_⟩
  · rw [← hf x]
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, Homeomorph.trans_apply,
      Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addRight, mem_prod, mem_Icc, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [← hf x]
    simp only [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt, Homeomorph.trans_apply,
      Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addRight, mem_prod, mem_Ioo, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- **A ball and a box glued along a disc form an open ball.** -/
theorem nonempty_homeomorph_stackedBall {B : E3 → M} {L : (ℝ × ℝ) × ℝ → M} {l : E2 → E3}
    {m : E2 → ℝ × ℝ} (hB : ContinuousOn B (closedBall 0 1))
    (hL : ContinuousOn L ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (0 : ℝ) 1))
    (hlc : ContinuousOn l (closedBall 0 1)) (hli : InjOn l (closedBall 0 1))
    (hls : MapsTo l (closedBall 0 1) (sphere 0 1))
    (hmc : ContinuousOn m (closedBall 0 1)) (hmi : InjOn m (closedBall 0 1))
    (hms : MapsTo m (closedBall 0 1) (Icc 0 1 ×ˢ Icc 0 1))
    (hag : ∀ z ∈ closedBall (0 : E2) 1, B (l z) = L (m z, 1))
    (hBi : InjOn B (ball 0 1 ∪ l '' ball 0 1))
    (hLi : InjOn L ((Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1))
    (hd : Disjoint (B '' (ball 0 1 ∪ l '' ball 0 1))
      (L '' ((Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1))) :
    Nonempty (↥(B '' (ball 0 1 ∪ l '' ball 0 1) ∪ L '' ((Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1))
      ≃ₜ ball (0 : ℂ × ℝ) 1) := by
  obtain ⟨P, hPc, hPo⟩ := exists_boxChart
  obtain ⟨Φ₁, hΦ₁0, hΦ₁n⟩ := exists_cylinderChart hlc hli hls
  let l₂ : E2 → E3 := fun z => P.symm (m z, 1)
  have hl₂s : MapsTo l₂ (closedBall 0 1) (sphere 0 1) := fun z hz => by
    have h1 : ‖l₂ z‖ ≤ 1 := (hPc _).2 (by
      rw [P.apply_symm_apply]; exact ⟨hms hz, right_mem_Icc.2 zero_le_one⟩)
    refine mem_sphere_zero_iff_norm.2 (h1.antisymm (not_lt.1 fun h => ?_))
    have := ((hPo _).1 h).2
    rw [P.apply_symm_apply] at this
    exact lt_irrefl _ this.2
  obtain ⟨Φ₂, hΦ₂0, hΦ₂n⟩ := exists_cylinderChart (l := l₂)
    (P.symm.continuous.comp_continuousOn (hmc.prodMk continuousOn_const))
    (fun z hz w hw e => hmi hz hw (congrArg Prod.fst (P.symm.injective e))) hl₂s
  -- the disc of the plane and the complex one
  let w := Complex.orthonormalBasisOneI.repr
  have hr : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • w z ∈ closedBall (0 : E2) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, w.norm_map, norm_inv, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left one_pos), inv_mul_le_one₀ (lt_max_of_lt_left one_pos)]
    exact le_max_right _ _
  let r : ℂ → Canon.planeDisc := fun z => ⟨(max 1 ‖z‖)⁻¹ • w z, hr z⟩
  have hrc : Continuous r := (((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left one_pos).ne').smul w.continuous).subtype_mk _
  have hr1 : ∀ {z : ℂ}, ‖z‖ ≤ 1 → (r z : E2) = w z := fun {z} hz => by
    simp [r, max_eq_left hz]
  let dn : ℂ × ℝ → E3 := fun q => Φ₁ (r q.1, projIcc 0 1 zero_le_one (-q.2))
  let up : ℂ × ℝ → E3 := fun q => Φ₂ (r q.1, projIcc 0 1 zero_le_one q.2)
  have hdn : Continuous dn := continuous_subtype_val.comp (Φ₁.continuous.comp
    ((hrc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd.neg)))
  have hup : Continuous up := continuous_subtype_val.comp (Φ₂.continuous.comp
    ((hrc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  let f : ℂ × ℝ → M := fun q => if q.2 ≤ 0 then B (dn q) else L (P (up q))
  have hf : Continuous f := by
    refine Continuous.if_le (hB.comp_continuous hdn fun q => Subtype.coe_prop _)
      (hL.comp_continuous (P.continuous.comp hup) fun q =>
        (hPc _).1 (mem_closedBall_zero_iff.1 (Subtype.coe_prop _)))
      continuous_snd continuous_const fun q hq => ?_
    simp only [dn, up, hq, neg_zero, projIcc_left]
    rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, hΦ₁0, hΦ₂0, P.apply_symm_apply]
    exact hag _ (r q.1).2
  -- the two halves of the open cylinder
  have hlow : ∀ q : ℂ × ℝ, ‖q.1‖ < 1 → q.2 ∈ Ioc (-1 : ℝ) 0 →
      dn q ∈ ball (0 : E3) 1 ∪ l '' ball 0 1 := fun q h1 h2 => by
    have hw : ‖(r q.1 : E2)‖ < 1 := by rw [hr1 h1.le, w.norm_map]; exact h1
    rcases h2.2.eq_or_lt with h0 | h0
    · refine .inr ⟨_, mem_ball_zero_iff.2 hw, ?_⟩
      simp only [dn, h0, neg_zero, projIcc_left]
      exact (hΦ₁0 _).symm
    · refine .inl (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (Subtype.coe_prop _)).lt_of_ne
        fun he => ?_))
      have hI : -q.2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [h2.1]⟩
      rcases (hΦ₁n _).1 he with h | h | h
      · exact hw.ne h
      · rw [projIcc_of_mem _ hI] at h
        have := congrArg Subtype.val h
        simp only [Icc.coe_zero] at this
        linarith
      · rw [projIcc_of_mem _ hI] at h
        have := congrArg Subtype.val h
        simp only [Icc.coe_one] at this
        linarith [h2.1]
  have hhigh : ∀ q : ℂ × ℝ, ‖q.1‖ < 1 → q.2 ∈ Ioo (0 : ℝ) 1 →
      P (up q) ∈ (Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1 := fun q h1 h2 => by
    refine (hPo _).1 ((mem_closedBall_zero_iff.1 (Subtype.coe_prop _)).lt_of_ne fun he => ?_)
    rcases (hΦ₂n _).1 he with h | h | h
    · rw [hr1 h1.le, w.norm_map] at h
      exact h1.ne h
    · rw [projIcc_of_mem _ ⟨h2.1.le, h2.2.le⟩] at h
      exact h2.1.ne' (congrArg Subtype.val h)
    · rw [projIcc_of_mem _ ⟨h2.1.le, h2.2.le⟩] at h
      exact h2.2.ne (congrArg Subtype.val h)
  have hmem : ∀ q ∈ ball (0 : ℂ × ℝ) 1, ‖q.1‖ < 1 ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := fun q hq => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt] at hq
    exact hq
  have hinj : ∀ {a b : ℂ}, ‖a‖ < 1 → ‖b‖ < 1 → r a = r b → a = b := fun {a b} ha hb e =>
    w.injective (by rw [← hr1 ha.le, ← hr1 hb.le, e])
  have hfi : InjOn f (ball 0 1) := fun q hq q' hq' e => by
    obtain ⟨h1, h2⟩ := hmem q hq
    obtain ⟨h1', h2'⟩ := hmem q' hq'
    by_cases h : q.2 ≤ 0 <;> by_cases h' : q'.2 ≤ 0 <;> simp only [f, h, h', if_true, if_false] at e
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Φ₁.injective (Subtype.ext (hBi (hlow q h1 ⟨h2.1, h⟩)
        (hlow q' h1' ⟨h2'.1, h'⟩) e)))
      rw [projIcc_of_mem _ ⟨by linarith, by linarith [h2.1]⟩,
        projIcc_of_mem _ ⟨by linarith, by linarith [h2'.1]⟩] at e2
      exact Prod.ext (hinj h1 h1' e1) (neg_injective (congrArg Subtype.val e2))
    · exact absurd e (disjoint_left.1 hd (mem_image_of_mem B (hlow q h1 ⟨h2.1, h⟩))
        ⟨_, hhigh q' h1' ⟨not_le.1 h', h2'.2⟩, ·.symm⟩)
    · exact absurd e.symm (disjoint_left.1 hd (mem_image_of_mem B (hlow q' h1' ⟨h2'.1, h'⟩))
        ⟨_, hhigh q h1 ⟨not_le.1 h, h2.2⟩, ·.symm⟩)
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (Φ₂.injective (Subtype.ext (P.injective
        (hLi (hhigh q h1 ⟨not_le.1 h, h2.2⟩) (hhigh q' h1' ⟨not_le.1 h', h2'.2⟩) e))))
      rw [projIcc_of_mem _ ⟨(not_le.1 h).le, h2.2.le⟩,
        projIcc_of_mem _ ⟨(not_le.1 h').le, h2'.2.le⟩] at e2
      exact Prod.ext (hinj h1 h1' e1) (congrArg Subtype.val e2)
  have himg : f '' ball (0 : ℂ × ℝ) 1 = B '' (ball 0 1 ∪ l '' ball 0 1) ∪
      L '' ((Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioo (0 : ℝ) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := hmem q hq
      by_cases h : q.2 ≤ 0 <;> simp only [f, h, if_true, if_false]
      · exact .inl (mem_image_of_mem B (hlow q h1 ⟨h2.1, h⟩))
      · exact .inr (mem_image_of_mem L (hhigh q h1 ⟨not_le.1 h, h2.2⟩))
    · have key : ∀ (p : Canon.planeDisc) (s : ℝ), ‖(p : E2)‖ < 1 → |s| < 1 →
          (w.symm p, s) ∈ ball (0 : ℂ × ℝ) 1 ∧ r (w.symm p) = p := fun p s hp hs => by
        refine ⟨mem_ball_zero_iff.2 ?_, Subtype.ext ?_⟩
        · rw [Prod.norm_def, max_lt_iff, w.symm.norm_map, Real.norm_eq_abs]
          exact ⟨hp, hs⟩
        · rw [hr1 (by rw [w.symm.norm_map]; exact hp.le), w.apply_symm_apply]
      rintro _ (⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨⟨x, t⟩, hxt⟩ := Φ₁.surjective ⟨y, ball_subset_closedBall hy⟩
        have hy' : (Φ₁ (x, t) : E3) = y := congrArg Subtype.val hxt
        have hne : ‖(Φ₁ (x, t) : E3)‖ ≠ 1 := by rw [hy']; exact (mem_ball_zero_iff.1 hy).ne
        rw [Ne, hΦ₁n, not_or, not_or] at hne
        have ht : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => hne.2.2 (Subtype.ext h)
        obtain ⟨h1, h2⟩ := key x (-(t : ℝ)) ((mem_closedBall_zero_iff.1 x.2).lt_of_ne hne.1)
          (by rw [abs_neg, abs_of_nonneg t.2.1]; exact ht)
        refine ⟨_, h1, ?_⟩
        simp only [f, dn, h2, neg_nonpos.2 t.2.1, if_true, neg_neg, projIcc_val, hy']
      · obtain ⟨h1, h2⟩ := key ⟨z, ball_subset_closedBall hz⟩ 0 (mem_ball_zero_iff.1 hz) (by simp)
        refine ⟨_, h1, ?_⟩
        simp only [f, dn, h2, le_refl, if_true, neg_zero, projIcc_left]
        exact congrArg B (hΦ₁0 _)
      · have hn : ‖P.symm p‖ < 1 := (hPo _).2 (by rwa [P.apply_symm_apply])
        obtain ⟨⟨x, t⟩, hxt⟩ := Φ₂.surjective ⟨P.symm p, mem_closedBall_zero_iff.2 hn.le⟩
        have hy : (Φ₂ (x, t) : E3) = P.symm p := congrArg Subtype.val hxt
        have hne : ‖(Φ₂ (x, t) : E3)‖ ≠ 1 := by rw [hy]; exact hn.ne
        rw [Ne, hΦ₂n, not_or, not_or] at hne
        have ht0 : 0 < (t : ℝ) := t.2.1.lt_of_ne' fun h => hne.2.1 (Subtype.ext h)
        have ht : (t : ℝ) < 1 := t.2.2.lt_of_ne fun h => hne.2.2 (Subtype.ext h)
        obtain ⟨h1, h2⟩ := key x t ((mem_closedBall_zero_iff.1 x.2).lt_of_ne hne.1)
          (by rw [abs_of_nonneg t.2.1]; exact ht)
        refine ⟨_, h1, ?_⟩
        simp only [f, up, h2, not_le.2 ht0, if_false, projIcc_val, hy, P.apply_symm_apply]
  have hopen : IsOpenEmbedding ((ball (0 : ℂ × ℝ) 1).domRestrict f) :=
    .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val) hfi.injective fun O hO => by
      rw [show (ball (0 : ℂ × ℝ) 1).domRestrict f '' O = f '' (Subtype.val '' O) from
        (image_image f Subtype.val O).symm]
      exact isOpen_image_manifold (n := 2) (by simp) (isOpen_ball.isOpenMap_subtype_val O hO)
        hf.continuousOn
        (hfi.mono (Subtype.coe_image_subset _ O))
  exact ⟨(hopen.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
    ((Set.range_domRestrict _ _).trans himg))).symm⟩

end FloerTheory.BorderedUniqueness

end
