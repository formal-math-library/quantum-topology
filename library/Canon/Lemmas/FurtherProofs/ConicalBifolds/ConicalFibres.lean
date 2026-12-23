/-
Families of homogeneous quotient maps of space by even sign changes.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialCoordinates

/-!
# Families of homogeneous quotient maps

A family of homogeneous maps of space has in suitable coordinates of space-time the orbits of the
even sign changes of the coordinates as its fibres.  Then the coordinates may be taken to be
isometries of space.

## Main definition

* `FoamBifolds.turn`: sign changes on space-time.

## Main result

* `FoamBifolds.exists_isometry_orbits`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

/-- A sign change of the coordinates of space, on space-time. -/
def turn (g : Fin 3 → ℤˣ) (p : SpaceTime) : SpaceTime := (p.1, signAct g p.2)

theorem continuous_turn (g : Fin 3 → ℤˣ) : Continuous (turn g) :=
  continuous_fst.prodMk ((signEquiv g).continuous.comp continuous_snd)

/-- Only the origin is kept by all even sign changes. -/
theorem eq_zero_of_signAct_eq {y : Space}
    (h : ∀ g ∈ signGroup (Finset.univ : Finset (Fin 3)), signAct g y = y) : y = 0 := by
  refine coord_ext fun k => ?_
  have h1 := congrArg (fun x : Space => x k) (h (fun l => if l = k + 1 then 1 else -1)
    ⟨fun l hl => absurd (Finset.mem_univ l) hl, by clear h; revert k; decide⟩)
  simp at h1
  simpa using by linarith

variable {F : SpaceTime → SpaceTime} {Q : ℝ → Space → Space}

/-- **Families of homogeneous quotient maps.**  In the coordinates `F` of space-time the fibres of
the maps `Q s` are the orbits of the even sign changes.  Then they are so, up to isometries of space
which depend smoothly on `s`. -/
theorem exists_isometry_orbits (hF : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ F 0)
    (hF0 : (F 0).2 = 0) (hQc : ∀ s, Continuous (Q s))
    (hQs : ∀ s (r : ℝ) v, 0 ≤ r → Q s (r • v) = r ^ 2 • Q s v) (hQn : ∀ s v, ‖Q s v‖ = ‖v‖ ^ 2)
    (h : ∀ᶠ p : SpaceTime × SpaceTime in 𝓝 0,
      (p.1.1 = p.2.1 ∧ Q p.1.1 p.1.2 = Q p.2.1 p.2.2) ↔
        ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)), F p.2 = turn g (F p.1)) :
    ∃ B : ℝ → Space →L[ℝ] Space, ∀ᶠ s in 𝓝 0, (F (s, 0)).2 = 0 ∧
      ContDiffAt ℝ ∞ B s ∧ (∀ v, ‖B s v‖ = ‖v‖) ∧
      (∀ v w, Q s (B s v) = Q s (B s w) ↔
        ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)), w = signAct g v) ∧
      ∀ v, IsFree (Finset.univ : Finset (Fin 3)) v →
        ∀ᶠ r : ℝ in atTop, IsFree (Finset.univ : Finset (Fin 3)) (F (s, r⁻¹ • B s v)).2 := by
  obtain ⟨k, hk, hk'⟩ := exists_inverse_of_isLocalDiffeomorphAt hF
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have hF0' (g : Fin 3 → ℤˣ) : turn g (F 0) = F 0 := by
    refine Prod.ext rfl ?_
    rw [turn, hF0]
    exact (signEquiv g).map_zero
  -- sign changes in the coordinates
  let γ (g : Fin 3 → ℤˣ) (x : SpaceTime) : SpaceTime := k (turn g (F x))
  have hγ : ∀ᶠ x in 𝓝 0, ∀ g ∈ signGroup (Finset.univ : Finset (Fin 3)),
      F (γ g x) = turn g (F x) ∧ (γ g x).1 = x.1 ∧ Q x.1 (γ g x).2 = Q x.1 x.2 := by
    refine eventually_all.2 fun g => eventually_imp_distrib_left.2 fun hg => ?_
    have h1 : Tendsto (fun x => turn g (F x)) (𝓝 0) (𝓝 (F 0)) := by
      have h2 := (continuous_turn g).continuousAt.comp hk.self_of_nhds.1.continuousAt
      rwa [ContinuousAt, Function.comp_apply, hF0'] at h2
    have h2 : Tendsto (γ g) (𝓝 0) (𝓝 0) := by
      have h3 := hk.self_of_nhds.2.1.continuousAt.tendsto.comp h1
      rwa [hk.self_of_nhds.2.2.1] at h3
    filter_upwards [h1.eventually hk', (tendsto_id.prodMk_nhds h2).eventually h] with x h3 h4
    obtain ⟨h5, h6⟩ := h4.2 ⟨g, hg, h3⟩
    exact ⟨h3, h5.symm, (congrArg (fun s => Q s (γ g x).2) h5).trans h6.symm⟩
  have h0 : ∀ᶠ s : ℝ in 𝓝 0, (F (s, 0)).2 = 0 ∧
      ∀ g ∈ signGroup (Finset.univ : Finset (Fin 3)), γ g (s, 0) = (s, 0) := by
    filter_upwards [hs.eventually hγ] with s h1
    have h2 (g) (hg : g ∈ signGroup (Finset.univ : Finset (Fin 3))) : γ g (s, 0) = (s, 0) := by
      refine Prod.ext (h1 g hg).2.1 ?_
      have h3 := congrArg norm (h1 g hg).2.2
      rw [hQn, hQn, norm_zero] at h3
      simpa using h3
    refine ⟨eq_zero_of_signAct_eq fun g hg => ?_, h2⟩
    have h3 := (h1 g hg).1
    rw [h2 g hg] at h3
    exact (congrArg Prod.snd h3).symm
  -- the derivative on space and the preimages of the axes
  let A (s : ℝ) : Space →L[ℝ] Space :=
    .snd ℝ ℝ Space ∘L fderiv ℝ F (s, 0) ∘L .inr ℝ ℝ Space
  let a (s : ℝ) (i : Fin 3) : Space := (fderiv ℝ k (F (s, 0)) (0, EuclideanSpace.single i 1)).2
  have ha : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ a s ∧ (∀ i, A s (a s i) = EuclideanSpace.single i 1) ∧
      Function.Injective (A s) ∧ (fderiv ℝ k (F (s, 0)) (1, 0)).2 = 0 := by
    filter_upwards [hs.eventually hk, h0.eventually_nhds] with s ⟨h1, h2, h3, h4⟩ h5
    have h6 : ContDiffAt ℝ ∞ (fun s : ℝ => F (s, 0)) s :=
      h1.comp s (contDiffAt_id.prodMk contDiffAt_const)
    have h7 : (fderiv ℝ F (s, 0) (1, 0)).2 = 0 := by
      have h8 := (h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : Space)))
      exact ((ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s h8).unique
        ((hasDerivAt_const s (0 : Space)).congr_of_eventuallyEq (h5.mono fun t ht => ht.1))
    have h8 (i : Fin 3) : A s (a s i) = EuclideanSpace.single i 1 := by
      obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective
        (f := (fderiv ℝ F (s, 0)).toLinearMap)).1 (Function.LeftInverse.injective h4)
        (0, EuclideanSpace.single i 1)
      have h9 : a s i = u.2 := congrArg Prod.snd ((congrArg _ hu.symm).trans (h4 u))
      have h10 : (fderiv ℝ F (s, 0) (u.1 • (1, 0) + (0, u.2))).2 = EuclideanSpace.single i 1 := by
        rw [show u.1 • (1, 0) + (0, u.2) = u by simp]
        exact congrArg Prod.snd hu
      rw [map_add, map_smul, Prod.snd_add, Prod.smul_snd, h7, smul_zero, zero_add] at h10
      rwa [h9]
    refine ⟨contDiffAt_pi.2 fun i => ?_, h8, ?_, ?_⟩
    · exact (((h2.fderiv_right (m := ∞) (by simp)).comp s h6).clm_apply contDiffAt_const).snd
    · refine LinearMap.injective_iff_surjective (f := (A s).toLinearMap) |>.2 fun y => ?_
      refine ⟨∑ i, y i • a s i, ?_⟩
      have h9 := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h9
      simp [h8, h9]
    · have h9 : fderiv ℝ F (s, 0) (1, 0) = (fderiv ℝ F (s, 0) (1, 0)).1 • (1, 0) :=
        Prod.ext (by simp) (by simp [h7])
      have h10 := h4 (1, 0)
      rw [h9, map_smul] at h10
      refine (smul_eq_zero.1 (congrArg Prod.snd h10)).resolve_left fun h11 => ?_
      rw [h11, zero_smul] at h10
      exact zero_ne_one (congrArg Prod.fst h10)
  -- limits of small points
  have hlim : ∀ᶠ s in 𝓝 0, ∀ v,
      Tendsto (fun r : ℝ => r • (F (s, r⁻¹ • v)).2) atTop (𝓝 (A s v)) := by
    filter_upwards [hs.eventually hk, h0] with s h1 h2 v
    have h3 := (h1.1.differentiableAt (by simp)).hasFDerivAt.lim_real (0, v)
    refine ((continuous_snd.tendsto _).comp h3).congr fun r => ?_
    simp [h2.1]
  have hsmall (s : ℝ) (v : Space) : Tendsto (fun r : ℝ => (s, r⁻¹ • v)) atTop (𝓝 (s, 0)) := by
    simpa using (tendsto_const_nhds (x := s)).prodMk_nhds
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v)
  have hfib : ∀ᶠ s in 𝓝 0, ∀ v w, Q s v = Q s w ↔
      ∃ g ∈ signGroup (Finset.univ : Finset (Fin 3)), A s w = signAct g (A s v) := by
    have hh : Tendsto (fun s : ℝ => ((s, (0 : Space)), (s, (0 : Space)))) (𝓝 0) (𝓝 0) :=
      hs.prodMk_nhds hs
    filter_upwards [hh.eventually h.eventually_nhds, hlim, ha, hs.eventually hγ.eventually_nhds,
      hs.eventually hk, h0] with s h1 h2 h3 h4 h5 h6 v w
    constructor
    · intro e
      by_contra! h7
      have h8 : ∀ᶠ r : ℝ in atTop, ∀ g ∈ signGroup (Finset.univ : Finset (Fin 3)),
          (F (s, r⁻¹ • w)).2 ≠ signAct g (F (s, r⁻¹ • v)).2 := by
        refine eventually_all.2 fun g => eventually_imp_distrib_left.2 fun hg => ?_
        filter_upwards [((h2 w).sub (((signEquiv g).continuous.tendsto _).comp
          (h2 v))).eventually_ne (sub_ne_zero.2 (h7 g hg))] with r hr e
        exact hr (by rw [Function.comp_apply, e, ← signEquiv_apply, map_smul, sub_self])
      obtain ⟨r, h9, h10, hr⟩ := (h8.and ((((hsmall s v).prodMk_nhds (hsmall s w)).eventually
        h1).and (eventually_gt_atTop 0))).exists
      obtain ⟨g, hg, h11⟩ := h10.1 ⟨rfl, by
        simp only [hQs s _ _ (inv_nonneg.2 hr.le), e]⟩
      exact h9 g hg (congrArg Prod.snd h11)
    · rintro ⟨g, hg, e⟩
      let T : SpaceTime ≃L[ℝ] SpaceTime := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (signEquiv g)
      have h7 : T (F (s, 0)) = F (s, 0) :=
        Prod.ext rfl (by
          rw [show (T (F (s, 0))).2 = signEquiv g (F (s, 0)).2 from rfl, h6.1, map_zero])
      have h8 := h5.2.1.differentiableAt (by simp) |>.hasFDerivAt
      rw [← h7] at h8
      have h9 := (h8.comp (s, (0 : Space)) (T.hasFDerivAt.comp (s, (0 : Space))
        (h5.1.differentiableAt (by simp)).hasFDerivAt)).lim_real (0, v)
      rw [h7] at h9
      have h10 : (fderiv ℝ k (F (s, 0)) (T (fderiv ℝ F (s, 0) (0, v)))).2 = w := by
        have h11 : T (fderiv ℝ F (s, 0) (0, v)) = fderiv ℝ F (s, 0) (0, w) +
            ((fderiv ℝ F (s, 0) (0, v)).1 - (fderiv ℝ F (s, 0) (0, w)).1) • (1, 0) := by
          refine Prod.ext (by simp [T]) ?_
          simpa [T, A] using e.symm
        rw [h11, map_add, map_smul, h5.2.2.2]
        simp [h3.2.2.2]
      have h12 : Tendsto (fun r : ℝ => r • (γ g (s, r⁻¹ • v)).2) atTop (𝓝 w) := by
        have h13 := (continuous_snd.tendsto _).comp h9
        change Tendsto _ _ (𝓝 (fderiv ℝ k (F (s, 0)) (T (fderiv ℝ F (s, 0) (0, v)))).2) at h13
        rw [h10] at h13
        refine h13.congr fun r => ?_
        have h14 : k (T (F (s, 0))) = (s, 0) := by rw [h7, h5.2.2.1]
        simp [h14]
        rfl
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (((hQc s).tendsto w).comp h12)
      filter_upwards [(hsmall s v).eventually h4, eventually_gt_atTop 0] with r h13 hr
      rw [Function.comp_apply, hQs s r _ hr.le, show Q s _ = Q s (r⁻¹ • v) from (h13 g hg).2.2,
        ← hQs s r _ hr.le, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  -- the preimages of the axes are orthogonal
  have horth : ∀ᶠ s in 𝓝 0, ∀ i j, i ≠ j → ⟪a s i, a s j⟫ = 0 := by
    filter_upwards [hfib, ha] with s h1 h2 i j hij
    have h3 : Q s (a s i + a s j) = Q s (a s i - a s j) := by
      refine (h1 _ _).2 ⟨fun l => if l = i then 1 else -1,
        ⟨fun k hk => absurd (Finset.mem_univ k) hk, by clear hij; revert i; decide⟩, ?_⟩
      rw [map_sub, map_add, h2.2.1, h2.2.1]
      refine coord_ext fun l => ?_
      by_cases hl : l = i
      · simp [hl, hij]
      · by_cases hl' : l = j <;> simp [hl, hl', hij.symm]
    have h4 := congrArg norm h3
    rw [hQn, hQn, norm_add_sq_real, norm_sub_sq_real] at h4
    linarith
  refine ⟨fun s => ∑ i, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (‖a s i‖⁻¹ • a s i), ?_⟩
  filter_upwards [hfib, ha, horth, hlim, h0] with s h1 h2 h3 h4 h00
  have ha0 (i : Fin 3) : a s i ≠ 0 := fun h => by
    have h5 := h2.2.1 i
    rw [h, map_zero] at h5
    simpa using congrArg (fun x : Space => x i) h5
  have hAB (v : Space) (i : Fin 3) :
      A s ((∑ i, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (‖a s i‖⁻¹ • a s i)) v) i =
        ‖a s i‖⁻¹ * v i := by
    simp [map_sum, h2.2.1, Pi.single_apply, mul_comm]
  refine ⟨h00.1, ?_, fun v => ?_, fun v w => (h1 _ _).trans ?_, fun v hv => ?_⟩
  · refine .sum fun i _ => contDiffAt_const.smulRight ?_
    have h5 := contDiffAt_pi.1 h2.1 i
    exact ((h5.norm ℝ (ha0 i)).inv (norm_ne_zero_iff.2 (ha0 i))).smul h5
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h5 (i : Fin 3) := norm_ne_zero_iff.2 (ha0 i)
    have h6 : (∑ i, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (‖a s i‖⁻¹ • a s i)) v =
        (v 0 * ‖a s 0‖⁻¹) • a s 0 + (v 1 * ‖a s 1‖⁻¹) • a s 1 + (v 2 * ‖a s 2‖⁻¹) • a s 2 := by
      simp [Fin.sum_univ_three, smul_smul]
    rw [h6, ← real_inner_self_eq_norm_sq, norm_sq_eq v, sq3]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h3 0 1 (by decide), h3 0 2 (by decide), h3 1 0 (by decide), h3 1 2 (by decide),
      h3 2 0 (by decide), h3 2 1 (by decide)]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [h5 0, h5 1, h5 2]
    ring
  · refine exists_congr fun g => and_congr_right fun _ =>
      ⟨fun e => coord_ext fun k => ?_, fun e => coord_ext fun k => ?_⟩
    · have h5 := congrArg (fun v : Space => v k) e
      simp only [signAct_apply, hAB] at h5 ⊢
      rw [mul_left_comm] at h5
      exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.2 (ha0 k))) h5
    · rw [signAct_apply, hAB, hAB, e, signAct_apply, mul_left_comm]
  · have h5 : IsFree (Finset.univ : Finset (Fin 3))
        (A s ((∑ i, (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (‖a s i‖⁻¹ • a s i)) v)) :=
      have h5 (i) (h5 : A s _ i = 0) : v i = 0 := (mul_eq_zero.1 ((hAB v i).symm.trans
        h5)).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (ha0 i)))
      isFree_iff.2 fun i hi j hj h6 h7 => isFree_iff.1 hv i hi j hj (h5 i h6) (h5 j h7)
    filter_upwards [(h4 _).eventually ((GaugeAnalysis.isOpen_setOf_isFree _).mem_nhds h5),
      eventually_gt_atTop 0] with r h6 hr
    have h7 : IsFree (Finset.univ : Finset (Fin 3)) (r • (F (s, r⁻¹ • (∑ i,
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (‖a s i‖⁻¹ • a s i)) v)).2) := h6
    simpa [isFree_iff, hr.ne'] using h7

end FoamBifolds
