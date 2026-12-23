/-
Vertical diffeomorphisms of space acting on sets which are constant on vertical segments.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Marking
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Tangency
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph

/-!
# Vertical diffeomorphisms and vertical segments

A set is constant on a region if membership is constant along its vertical segments there. In an
open such region the boundary is vertical, so it has no tangency. A diffeomorphism which keeps
and orders the vertical lines carries such regions along; it keeps a set if it rests off the
region and on its complement in the lines, and then it is joined to the identity through
diffeomorphisms which keep the set.

## Main definitions and results

* `HandleCalculus.Gamma4.IsVertical`, `HandleCalculus.Gamma4.IsConstantOn`
* `HandleCalculus.Gamma4.IsConstantOn.not_isTangency`
* `HandleCalculus.Gamma4.IsConstantOn.markingEquiv_trans`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- Vertical lines are kept, with their direction. -/
def IsVertical (M : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop :=
  (∀ p, (M p).1 = p.1) ∧ ∀ v, StrictMono fun z => (M (v, z)).2

/-- Membership in the set is constant along the vertical segments in the region. -/
def IsConstantOn (B O : Set (ℂ × ℝ)) : Prop :=
  ∀ (v : ℂ) (z z' : ℝ), (∀ u ∈ uIcc z z', (v, u) ∈ O) → ((v, z) ∈ B ↔ (v, z') ∈ B)

variable {B O : Set (ℂ × ℝ)} {M M' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

namespace IsVertical

/-- A point of a line goes to the line. -/
theorem apply_eq (h : IsVertical M) (v : ℂ) (z : ℝ) : M (v, z) = (v, (M (v, z)).2) :=
  Prod.ext (h.1 _) rfl

/-- Heights on a line keep their order. -/
theorem le_iff (h : IsVertical M) {v : ℂ} {z z' : ℝ} :
    (M (v, z)).2 ≤ (M (v, z')).2 ↔ z ≤ z' :=
  (h.2 v).le_iff_le

/-- Composites. -/
theorem trans (h : IsVertical M) (h' : IsVertical M') : IsVertical (M.trans M') := by
  refine ⟨fun p => (h'.1 _).trans (h.1 p), fun v z z' hz => ?_⟩
  show (M' (M (v, z))).2 < (M' (M (v, z'))).2
  rw [h.apply_eq v z, h.apply_eq v z']
  exact h'.2 v (h.2 v hz)

/-- Inverses. -/
theorem symm (h : IsVertical M) : IsVertical M.symm := by
  have h1 : ∀ p, (M.symm p).1 = p.1 := fun p => by rw [← h.1 (M.symm p), M.apply_symm_apply]
  refine ⟨h1, fun v z z' hz => not_le.1 fun hle => hz.not_ge ?_⟩
  have e : ∀ y, M (v, (M.symm (v, y)).2) = (v, y) := fun y => by
    rw [show ((v, (M.symm (v, y)).2) : ℂ × ℝ) = M.symm (v, y) from Prod.ext (h1 (v, y)).symm rfl,
      M.apply_symm_apply]
  have := (h.2 v).monotone hle
  simp only [e] at this
  exact this

end IsVertical

namespace IsConstantOn

/-- Constant regions are carried along by vertical diffeomorphisms. -/
theorem image (h : IsConstantOn B O) (hM : IsVertical M) : IsConstantOn (M '' B) (M '' O) := by
  intro v z z' hs
  have e : ∀ y, (v, y) ∈ M '' B ↔ (v, (M.symm (v, y)).2) ∈ B := fun y => by
    rw [← hM.symm.apply_eq v y]
    exact ⟨fun ⟨p, hp, hpy⟩ => by rwa [← hpy, M.symm_apply_apply],
      fun hy => ⟨_, hy, M.apply_symm_apply _⟩⟩
  rw [e z, e z']
  refine h v _ _ fun y hy => ?_
  have hu : (M (v, y)).2 ∈ uIcc z z' := by
    have hb : ∀ w, (M (v, (M.symm (v, w)).2)).2 = w := fun w => by
      rw [← hM.symm.apply_eq v w, M.apply_symm_apply]
    rw [← hb z, ← hb z']
    rcases mem_uIcc.1 hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [mem_uIcc.2 (.inl ⟨hM.le_iff.2 h1, hM.le_iff.2 h2⟩),
      mem_uIcc.2 (.inr ⟨hM.le_iff.2 h1, hM.le_iff.2 h2⟩)]
  obtain ⟨p, hp, hpy⟩ := hs _ hu
  rw [← hM.apply_eq v y] at hpy
  rwa [M.injective hpy] at hp

/-- The boundary is the same at both ends of a segment in an open constant region. -/
theorem frontier_iff (h : IsConstantOn B O) (hO : IsOpen O) {v : ℂ} {z z' : ℝ}
    (hs : ∀ u ∈ uIcc z z', (v, u) ∈ O) : (v, z) ∈ frontier B ↔ (v, z') ∈ frontier B := by
  wlog hle : z ≤ z' generalizing z z'
  · exact (this (fun u hu => hs u (by rwa [uIcc_comm])) (le_of_not_ge hle)).symm
  obtain ⟨ε, hε, hεO⟩ := ((isCompact_singleton (x := v)).prod
    (isCompact_Icc (a := z) (b := z'))).exists_thickening_subset_open hO (by
      rintro ⟨v', u⟩ ⟨rfl : v' = v, hu⟩
      exact hs u (by rwa [uIcc_of_le hle]))
  set T := Homeomorph.addRight ((0 : ℂ), z' - z)
  have hT : ∀ p, T p = (p.1, p.2 + (z' - z)) := fun p => by
    show p + ((0 : ℂ), z' - z) = _
    ext <;> simp
  have he : ∀ᶠ p in 𝓝 (v, z), p ∈ B ↔ p ∈ T ⁻¹' B := by
    filter_upwards [Metric.ball_mem_nhds _ hε] with p hp
    show p ∈ B ↔ T p ∈ B
    rw [hT]
    refine h p.1 p.2 _ fun u hu => hεO ?_
    rw [uIcc_of_le (by linarith)] at hu
    refine Metric.mem_thickening_iff.2 ⟨(v, max z (min z' (u - (p.2 - z)))),
      ⟨rfl, le_max_left _ _, max_le hle (min_le_left _ _)⟩, ?_⟩
    rw [min_eq_right (by linarith [hu.2]), max_eq_right (by linarith [hu.1])]
    refine lt_of_le_of_lt (le_of_eq ?_) hp
    simp [Prod.dist_eq, Real.dist_eq]
  have hfr : (v, z) ∈ frontier B ↔ (v, z) ∈ frontier (T ⁻¹' B) := by
    rw [frontier_eq_closure_inter_closure, frontier_eq_closure_inter_closure, mem_inter_iff,
      mem_inter_iff, mem_closure_iff_frequently, mem_closure_iff_frequently,
      mem_closure_iff_frequently, mem_closure_iff_frequently]
    exact and_congr (frequently_congr he) (frequently_congr (he.mono fun p hp => not_congr hp))
  rw [hfr, ← T.preimage_frontier, mem_preimage, hT]
  simp

/-- Near a point of an open constant region the boundary is vertical. -/
theorem eventually_frontier (h : IsConstantOn B O) (hO : IsOpen O) {p : ℂ × ℝ} (hp : p ∈ O)
    (hf : p ∈ frontier B) : ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ frontier B := by
  have hev : ∀ᶠ z in 𝓝 p.2, (p.1, z) ∈ O :=
    ((continuous_const.prodMk continuous_id).tendsto p.2).eventually (hO.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  filter_upwards [Metric.ball_mem_nhds p.2 hε] with z hz
  exact (h.frontier_iff hO fun u hu => hball u (Real.ball_eq_Ioo p.2 ε ▸
    (Ioo_subset_Ioo le_rfl le_rfl) ((ordConnected_Ioo.uIcc_subset (by simp [hε])
      (Real.ball_eq_Ioo p.2 ε ▸ hz)) hu))).1 hf

/-- An open constant region holds no tangency. -/
theorem not_isTangency (h : IsConstantOn B O) (hO : IsOpen O) {p : ℂ × ℝ} (hp : p ∈ O) {τ : ℝ} :
    ¬ IsTangency B p τ := fun ht => by
  have hf : p ∈ frontier B := by
    obtain ⟨φ, rfl, h0, -⟩ := id ht
    rw [frontier_image_unitBall]
    exact h0
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (h.eventually_frontier hO hp hf)
  exact not_isTangency_of_vertical hr one_ne_zero (fun t ht' => hball (by
    simp [abs_of_nonneg ht'.1, ht'.2])) ht

/-- A vertical diffeomorphism fixing the points off a region cut out of slices by heights keeps a
set constant there. -/
theorem image_eq {S : Set ℝ} (hS : S.OrdConnected) {R : Set (ℂ × ℝ)}
    (h : IsConstantOn B (Prod.snd ⁻¹' S \ R)) (hM : IsVertical M)
    (hout : ∀ p, p.2 ∉ S → M p = p) (hR : ∀ p ∈ R, M p = p) : M '' B = B := by
  refine Set.ext fun p => ?_
  obtain ⟨q, rfl⟩ := M.surjective p
  show M q ∈ M '' B ↔ M q ∈ B
  rw [(EquivLike.injective M).mem_set_image]
  by_cases hq : M q = q
  · rw [hq]
  obtain ⟨v, z⟩ := q
  rw [hM.apply_eq v z] at hq ⊢
  set z' := (M (v, z)).2
  have hzS : z ∈ S := by
    by_contra hz
    exact hq (hM.apply_eq v z ▸ hout _ hz)
  have hz'S : z' ∈ S := by
    by_contra hz
    refine hq ?_
    have := hout (v, z') hz
    rw [← hM.apply_eq v z] at this ⊢
    exact M.injective this
  refine h v z z' fun u hu => ⟨hS.uIcc_subset hzS hz'S hu, fun hR' => hq ?_⟩
  have hfix : (M (v, u)).2 = u := by rw [hR _ hR']
  rcases mem_uIcc.1 hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : z' ≤ u := hfix ▸ hM.le_iff.2 h1
    have hu' : u = z' := le_antisymm h2 this
    subst hu'
    rw [hM.le_iff.1 (le_of_eq hfix) |>.antisymm h1]
  · have : u ≤ z' := hfix ▸ hM.le_iff.2 h2
    have hu' : u = z' := le_antisymm this h1
    subst hu'
    rw [h2.antisymm (hM.le_iff.1 (le_of_eq hfix.symm))]

end IsConstantOn

/-! ## From a vertical diffeomorphism to the identity -/

/-- A vertical diffeomorphism is joined to the identity by vertical ones fixing what it fixes. -/
theorem exists_vertical_path (hM : IsVertical M) :
    ∃ H : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsDiffeoPath H ∧ (∀ p, H 0 p = p) ∧ (∀ p, H 1 p = M p) ∧
      (∀ t, IsVertical (H t)) ∧ ∀ t p, M p = p → H t p = p := by
  set ρ := Real.smoothTransition
  have hρ0 : ∀ t, 0 ≤ ρ t := Real.smoothTransition.nonneg
  have hρ1 : ∀ t, ρ t ≤ 1 := Real.smoothTransition.le_one
  set g : ℂ × ℝ → ℝ := fun p => (M p).2
  have hg : ContDiff ℝ ∞ g := contDiff_snd.comp M.contDiff
  set f : ℝ → ℂ × ℝ → ℝ := fun t p => p.2 + ρ t * (g p - p.2)
  set F : ℝ × (ℂ × ℝ) → ℝ × (ℂ × ℝ) := fun q => (q.1, q.2.1, f q.1 q.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hg.comp contDiff_snd).sub (contDiff_snd.comp contDiff_snd)))))
  have hmono : ∀ t v, StrictMono fun z => f t (v, z) := fun t v z z' hz => by
    have h1 : g (v, z) < g (v, z') := hM.2 v hz
    show z + ρ t * (g (v, z) - z) < z' + ρ t * (g (v, z') - z')
    nlinarith [mul_nonneg (hρ0 t) (sub_nonneg.2 h1.le),
      mul_nonneg (sub_nonneg.2 (hρ1 t)) (sub_nonneg.2 hz.le)]
  have hinj : Injective F := by
    rintro ⟨t, v, z⟩ ⟨t', v', z'⟩ h
    obtain ⟨h1 : t = t', h2⟩ := Prod.mk.inj h
    obtain ⟨h3 : v = v', h4⟩ := Prod.mk.inj h2
    subst h1 h3
    exact congrArg (fun a => (t, v, a)) ((hmono t v).injective h4)
  have hsurj : Surjective F := by
    rintro ⟨t, v, y⟩
    obtain ⟨a, ha⟩ : ∃ a, g (v, a) = y := ⟨(M.symm (v, y)).2, by
      simp only [g]
      rw [← hM.symm.apply_eq v y, M.apply_symm_apply]⟩
    have hc : Continuous fun z => f t (v, z) := (continuous_id.add (continuous_const.mul
      ((hg.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_id)))
    have hgm : Monotone fun z => g (v, z) := (hM.2 v).monotone
    have hlo : f t (v, min y a) ≤ y := by
      have h1 : g (v, min y a) ≤ y := (hgm (min_le_right y a)).trans_eq ha
      show min y a + ρ t * (g (v, min y a) - min y a) ≤ y
      nlinarith [mul_le_mul_of_nonneg_left h1 (hρ0 t),
        mul_le_mul_of_nonneg_left (min_le_left y a) (sub_nonneg.2 (hρ1 t))]
    have hhi : y ≤ f t (v, max y a) := by
      have h1 : y ≤ g (v, max y a) := ha.symm.trans_le (hgm (le_max_right y a))
      show y ≤ max y a + ρ t * (g (v, max y a) - max y a)
      nlinarith [mul_le_mul_of_nonneg_left h1 (hρ0 t),
        mul_le_mul_of_nonneg_left (le_max_left y a) (sub_nonneg.2 (hρ1 t))]
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (min_le_left y a |>.trans (le_max_left y a))
      hc.continuousOn ⟨hlo, hhi⟩
    exact ⟨(t, v, z), Prod.ext rfl (Prod.ext rfl hz)⟩
  have hgpos : ∀ p : ℂ × ℝ, 0 < fderiv ℝ g p (0, 1) := by
    rintro ⟨v, z⟩
    have hd : HasDerivAt (fun y => g (v, y)) (fderiv ℝ g (v, z) (0, 1)) z :=
      (hg.differentiable (by simp) (v, z)).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z v).prodMk (hasDerivAt_id z))
    refine lt_of_le_of_ne ?_ fun h0 => ?_
    · exact hd.deriv ▸ (hM.2 v).monotone.deriv_nonneg
    · have h1 : HasDerivAt (fun y => M (v, y)) (fderiv ℝ M (v, z) (0, 1)) z :=
        (M.contDiff.differentiable (by simp) (v, z)).hasFDerivAt.comp_hasDerivAt z
          ((hasDerivAt_const z v).prodMk (hasDerivAt_id z))
      have h2 : HasDerivAt (fun y => M (v, y)) 0 z := by
        have := (hasDerivAt_const z v).prodMk (hd.congr_deriv h0.symm)
        exact this.congr_of_eventuallyEq (.of_forall fun y => hM.apply_eq v y)
      have h3 := h1.unique h2
      have h4 := congrArg (fderiv ℝ M.symm (M (v, z))) h3
      have h5 : HasFDerivAt (fun q => M.symm (M q))
          ((fderiv ℝ M.symm (M (v, z))).comp (fderiv ℝ M (v, z))) (v, z) :=
        (M.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp (v, z)
          (M.contDiff.differentiable (by simp) _).hasFDerivAt
      have h6 := h5.unique ((hasFDerivAt_id (𝕜 := ℝ) (v, z)).congr_of_eventuallyEq
        (.of_forall M.symm_apply_apply))
      rw [map_zero, ← ContinuousLinearMap.comp_apply, h6] at h4
      simpa using congrArg Prod.snd h4
  have hd : ∀ q, Injective (fderiv ℝ F q) := by
    rintro ⟨t, p⟩
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hfd := (hF.differentiable (by simp) (t, p)).hasFDerivAt
    have e1 : w.1 = 0 := by
      have hT : HasFDerivAt (fun q => (F q).1) (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)) (t, p) :=
        hasFDerivAt_fst
      simpa [hw] using (DFunLike.congr_fun (hfd.fst.unique hT) w).symm
    have e2 : w.2.1 = 0 := by
      have hT' : HasFDerivAt (fun q : ℝ × (ℂ × ℝ) => q.2.1)
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))) (t, p) :=
        hasFDerivAt_fst.comp (t, p) hasFDerivAt_snd
      have hT : HasFDerivAt (fun q => (F q).2.1) _ (t, p) := hT'
      simpa [hw] using (DFunLike.congr_fun (hfd.snd.fst.unique hT) w).symm
    have hgd : HasDerivAt (fun z => g (p.1, z)) (fderiv ℝ g p (0, 1)) p.2 :=
      (hg.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
    have hline : HasDerivAt (fun z => (F (t, p.1, z)).2.2)
        (1 + ρ t * (fderiv ℝ g p (0, 1) - 1)) p.2 :=
      (hasDerivAt_id p.2).add ((hgd.sub (hasDerivAt_id p.2)).const_mul (ρ t))
    have hline' : HasDerivAt (fun z => (F (t, p.1, z)).2.2)
        (fderiv ℝ F (t, p) (0, 0, 1)).2.2 p.2 :=
      hfd.snd.snd.comp_hasDerivAt_of_eq p.2
        ((hasDerivAt_const p.2 t).prodMk ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))
        rfl
    have hpos : 0 < (fderiv ℝ F (t, p) (0, 0, 1)).2.2 := by
      rw [hline'.unique hline]
      rcases (hρ1 t).lt_or_eq with h | h
      · nlinarith [mul_nonneg (hρ0 t) (hgpos p).le]
      · rw [h]; linarith [hgpos p]
    have e3 : w = w.2.2 • ((0 : ℝ), (0 : ℂ), (1 : ℝ)) := by
      ext <;> simp [e1, e2]
    rw [e3, map_smul] at hw
    rw [e3, (smul_eq_zero.1 hw).resolve_right fun h0 => by simp [h0] at hpos, zero_smul]
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_bijective hF ⟨hinj, hsurj⟩ hd
  have hsymm : ∀ q, (Φ.symm q).1 = q.1 := fun q => by
    conv_rhs => rw [← Φ.apply_symm_apply q]
    rw [hΦ]
  let H : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t =>
    { toFun := fun p => (F (t, p)).2
      invFun := fun p => (Φ.symm (t, p)).2
      left_inv := fun p => by
        have : (t, (F (t, p)).2) = Φ (t, p) := (congrFun hΦ (t, p)).symm
        show (Φ.symm (t, (F (t, p)).2)).2 = p
        rw [this, Φ.symm_apply_apply]
      right_inv := fun p => by
        show (F (t, (Φ.symm (t, p)).2)).2 = p
        rw [show ((t, (Φ.symm (t, p)).2) : ℝ × (ℂ × ℝ)) = Φ.symm (t, p) from
          Prod.ext (hsymm (t, p)).symm rfl, ← congrFun hΦ, Φ.apply_symm_apply]
      contMDiff_toFun :=
        (contDiff_snd.comp (hF.comp (contDiff_const.prodMk contDiff_id))).contMDiff
      contMDiff_invFun :=
        (contDiff_snd.comp (Φ.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))).contMDiff }
  refine ⟨H, ⟨contDiff_snd.comp hF, contDiff_snd.comp Φ.symm.contDiff⟩, fun p => ?_, fun p => ?_,
    fun t => ⟨fun p => rfl, hmono t⟩, fun t p hp => ?_⟩
  · show (p.1, f 0 p) = p
    simp [f, ρ]
  · show (p.1, f 1 p) = M p
    rw [hM.apply_eq p.1 p.2]
    simp [f, ρ, g]
  · show (p.1, f t p) = p
    simp [f, g, hp]

/-- A vertical diffeomorphism fixing a slab's complement and the changes of a ball in the slab
keeps the marking class. -/
theorem IsConstantOn.markingEquiv_trans {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hφ : φ '' unitBall = B)
    {S : Set ℝ} (hS : S.OrdConnected) {R : Set (ℂ × ℝ)}
    (h : IsConstantOn B (Prod.snd ⁻¹' S \ R)) (hM : IsVertical M)
    (hout : ∀ p, p.2 ∉ S → M p = p) (hR : ∀ p ∈ R, M p = p) :
    MarkingEquiv φ (φ.trans M) := by
  obtain ⟨H, hH, hH0, hH1, hHv, hHf⟩ := exists_vertical_path hM
  have himg : ∀ t, φ.trans (H t) '' unitBall = B := fun t => by
    rw [image_trans, hφ, h.image_eq hS (hHv t) (fun p hp => hHf t p (hout p hp))
      fun p hp => hHf t p (hR p hp)]
  exact (MarkingEquiv.of_eqOn fun p _ => (hH0 (φ p)).symm).trans
    ((MarkingEquiv.of_path (hH.const_trans φ) fun t _ => by rw [himg, himg]).trans
      (.of_eqOn fun p _ => hH1 (φ p)))

end HandleCalculus.Gamma4

end
