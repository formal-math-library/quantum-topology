import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StraightHeights
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.LINK.SpannedPotentials
import Canon.Lemmas.Skein.SubBand

/-!
# The map to the circle of a periodic domain

The periodic domain of an index of a frame is the value of a periodic lift of cuts along the lower
circles and the cores.  The map to the circle of the cores' part has a logarithm on the lower
circles, so it may be divided to be one there.  It winds zero times along all cores, and once
round each dual circle across which the domain jumps by one.  As wound circles and translates are
homotopic to cores and dual circles, it winds zero times on every circle of every winding except
once on the translates of the dual circle of that index.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_dualMap`: the map.
-/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Link
  FurtherProofs.DInvariant.FloerAnalysis.Link

open FloerAnalysis.Isotopy (IsBand)

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- The circles of a winding by continuous periodic heights are continuous. -/
theorem continuous_family (A : Finset (Fin k)) (n : ℤ) {h : Fin d → ℝ → ℝ}
    (hh : ∀ l, Continuous (h l)) (hper : ∀ l, Periodic (h l) (2 * π)) (l : Fin d) :
    Continuous (F.family A n h l) := by
  obtain ⟨H, hH, -, hH1⟩ := F.exists_homotopy_family A n hh hper l
  exact (hH.comp (continuous_const.prodMk continuous_id)).congr hH1

/-- A map to the circle winds along a translate of a winding as along the winding without turns
and translates. -/
theorem degree_family_eq (f : C(X, Circle)) (A : Finset (Fin k)) (n : ℤ) {h : Fin d → ℝ → ℝ}
    (hh : ∀ l, Continuous (h l)) (hper : ∀ l, Periodic (h l) (2 * π)) (l : Fin d)
    {γ γ₀ : C(Circle, X)} (hγ : ∀ u, γ u = F.family A n h l u)
    (hγ₀ : ∀ u, γ₀ u = F.family A 0 0 l u) :
    Circle.degree (f.comp γ) = Circle.degree (f.comp γ₀) := by
  obtain ⟨H, hH, hH0, hH1⟩ := F.exists_homotopy_family A n hh hper l
  have hG : ContinuousMap.Homotopy γ₀ γ :=
    { toFun := fun p => H ((p.1 : ℝ), p.2)
      continuous_toFun := hH.comp (by fun_prop)
      map_zero_left := fun u => by simpa [hγ₀] using hH0 u
      map_one_left := fun u => by simpa [hγ] using hH1 u }
  exact (Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl f).comp ⟨hG⟩)).symm

/-- **The map of an index**: it is one on all lower circles, and along the circles of all windings
it winds zero times, except once along a translate of the dual circle of the index. -/
theorem exists_dualMap (j : Fin k) : ∃ f : C(X, Circle),
    (∀ a u, f (F.lower a u) = 1) ∧
      ∀ (A : Finset (Fin k)) (n : ℤ) (h : Fin d → ℝ → ℝ), (∀ l, Continuous (h l)) →
        (∀ l, Periodic (h l) (2 * π)) → ∀ l H, IsCircleLift f (F.family A n h l) H →
        ∀ θ, H (θ + 2 * π) =
          H θ + ((if l = F.idx j ∧ j ∉ A then 1 else 0 : ℤ) : ℝ) * (2 * π) := by
  classical
  have := F.isOfType.t2Space
  have := F.isOfType.compactSpace
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  -- the diagram of the cores
  have hd : 0 < d := (F.idx j).pos
  have hs := F.isSmallTranslate_zero 0
  have hcore := F.family_univ_zero
  have hA : IsPreconnected (circleSet (F.family Finset.univ 0 0))ᶜ :=
    hcore.symm ▸ F.core_isPreconnected
  set D := hs.diagram hd Finset.univ hA F.z (hs.z_notMem _)
  obtain ⟨Fc, hF⟩ := Isotopy.exists_cutFamily_of_circles F.lower_isSmoothEmbedding F.lower_disjoint
  obtain ⟨Gc, hG⟩ := Isotopy.exists_cutFamily_of_circles
    (fun l => F.isSmoothEmbedding_family Finset.univ 0 (hs.contDiff l) (hs.periodic l)
      (hs.abs_lt l)) (F.disjoint_family Finset.univ 0 hs.abs_lt)
  have hFu : Fc.union = circleSet F.lower := BP.union_eq_circleSet hF
  have hGu : Gc.union = circleSet F.core := (BP.union_eq_circleSet hG).trans (by rw [hcore])
  have hz : F.z ∉ Fc.union ∪ Gc.union := by
    rw [hFu, hGu, ← hcore]
    exact hs.z_notMem _
  obtain ⟨p, m, L, hL, hv⟩ := Isotopy.exists_periodicLift_of_isPeriodicDomain (F := Fc) (G := Gc)
    (b := {F.z}) (singleton_subset_iff.2 hz) (φ := F.periodic j)
    (by rw [hFu, hGu]; exact F.isPeriodicDomain j)
    (BP.exists_crossingChart_of_union (D := D) (F := Fc) (G := Gc) (BP.union_eq_circleSet hF)
      (BP.union_eq_circleSet hG))
  -- the map and its two expressions
  have hexp : ∀ x, Cuts.circleMap Gc m x = Circle.exp (2 * π * (L x - Fc.combo p x)) := fun x => by
    rw [Cuts.circleMap_apply, Circle.exp_eq_exp]
    obtain ⟨i, hi⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
      ((AddCircle.coe_sub (1 : ℝ) (Fc.combo p x + Gc.combo m x) (L x)).trans
        (sub_eq_zero.2 (hL.1 x)))
    rw [zsmul_one] at hi
    exact ⟨i, by linear_combination (-2 * π) * hi⟩
  -- a logarithm on the lower circles, extended
  have hK : IsClosed (circleSet F.lower) := hFu ▸ Fc.isClosed_union
  have hcont : ContinuousOn (fun x => 2 * π * (L x - Fc.combo p x)) (circleSet F.lower) := by
    refine (locallyFinite_of_finite fun a => range (F.lower a)).continuousOn_iUnion
      (fun a => ?_) fun a => ?_
    · exact (isCompact_range (F.lower_isSmoothEmbedding a).contMDiff.continuous).isClosed
    · rw [← hF a]
      exact continuousOn_const.mul
        (L.continuous.continuousOn.sub (Cuts.continuousOn_combo_curve Fc p a))
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hcont.domRestrict⟩
  set u : C(X, Circle) :=
    ⟨fun x => Cuts.circleMap Gc m x * Circle.exp (-Φ x), by fun_prop⟩ with hu
  refine ⟨u, fun a z => ?_, fun A n h hh hper l H hH θ => ?_⟩
  · have e : Φ (F.lower a z) = 2 * π * (L (F.lower a z) - Fc.combo p (F.lower a z)) :=
      DFunLike.congr_fun hΦ ⟨_, mem_iUnion.2 ⟨a, z, rfl⟩⟩
    simp only [hu, ContinuousMap.coe_mk]
    rw [hexp, e, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
  let γ : C(Circle, X) := ⟨F.family A n h l, F.continuous_family A n hh hper l⟩
  suffices hdeg : Circle.degree ((Cuts.circleMap Gc m).comp γ) =
      if l = F.idx j ∧ j ∉ A then 1 else 0 by
    have hK : Continuous fun s => H s + Φ (γ (Circle.exp s)) := hH.1.add (by fun_prop)
    have hlift : ∀ s, Circle.exp (H s + Φ (γ (Circle.exp s))) =
        (Cuts.circleMap Gc m).comp γ (Circle.exp s) := fun s => by
      rw [Circle.exp_add, hH.2 s]
      simp [hu, γ, mul_assoc]
    have := Circle.lift_add_two_pi hK hlift θ
    rw [hdeg, Circle.exp_add_two_pi] at this
    linarith
  let γ₀ : C(Circle, X) :=
    ⟨F.family A 0 0 l, F.continuous_family A 0 (fun _ => continuous_const) (fun _ _ => rfl) l⟩
  rw [F.degree_family_eq _ A n hh hper l (γ := γ) (γ₀ := γ₀) (fun _ => rfl) fun _ => rfl]
  by_cases hl : ∀ i ∉ A, F.idx i ≠ l
  · -- a core
    have hband : F.windBand A 0 l = F.windBand Finset.univ 0 l := by
      by_cases hr : l ∈ range F.idx
      · obtain ⟨i, rfl⟩ := hr
        rw [F.windBand_of_mem 0 (by by_contra hi; exact hl i hi rfl),
          F.windBand_of_mem 0 (Finset.mem_univ i)]
      · rw [F.windBand_of_notMem_range A 0 hr, F.windBand_of_notMem_range _ 0 hr]
    rw [if_neg fun ⟨e, hj⟩ => hl j hj e.symm]
    refine Cuts.degree_circleMap_curve Gc m (i := l) ?_
    rw [hG l]
    exact (congrArg (fun B => range (graphCircle B ((0 : Fin d → ℝ → ℝ) l))) hband).le
  -- a dual circle, moved to the turning height
  push Not at hl
  obtain ⟨i, hi, rfl⟩ := hl
  rw [if_congr (show F.idx i = F.idx j ∧ j ∉ A ↔ i = j from
    ⟨fun h => F.idx.injective h.1, fun h => ⟨h ▸ rfl, h ▸ hi⟩⟩) rfl rfl]
  set c : Fin d → ℝ → ℝ := fun _ _ => -2 / 5 with hc
  let γ₁ : C(Circle, X) := ⟨F.family A 0 c (F.idx i),
    F.continuous_family A 0 (fun _ => continuous_const) (fun _ _ => rfl) _⟩
  rw [← F.degree_family_eq _ A 0 (h := c) (fun _ => continuous_const) (fun _ _ => rfl) (F.idx i)
    (γ := γ₁) (γ₀ := γ₀) (fun _ => rfl) fun _ => rfl]
  have hpt : ∀ s, γ₁ (Circle.exp s) = F.dual i (s, -17 / 20) := fun s => by
    refine (F.family_exp A 0 (h := c) (fun _ => rfl) s).trans ?_
    rw [F.windBand_of_notMem 0 hi, nearBand, subBand, hc]
    norm_num
  obtain ⟨K, hK⟩ := Circle.exists_lift ((Cuts.circleMap Gc m).comp γ₁)
  have hK' : ∀ s, Circle.exp (K s) = Cuts.circleMap Gc m (F.dual i (s, -17 / 20)) := fun s => by
    rw [hK, ContinuousMap.comp_apply, hpt]
  have hg₀ := F.gap_pos
  have hg₁ := F.gap_lt
  have hdual : Continuous fun s : ℝ => F.dual i (s, -17 / 20) :=
    (F.isBand_dual i).contMDiff.continuous.comp (by fun_prop)
  -- between the gaps no lower circle
  have hlow : ∀ s ∈ Icc (-F.gap) F.gap, F.dual i (s, -17 / 20) ∉ Fc.union := fun s hs' => by
    rw [hFu]
    refine F.dual_near_notMem_lower ⟨by norm_num, by norm_num⟩ fun a ha => ?_
    have := F.near_gap i a s ha 0
    simp only [Int.cast_zero, zero_mul, sub_zero] at this
    exact this.not_ge (abs_le.2 hs')
  -- outside them no core
  have hup : ∀ s ∈ Icc F.gap (2 * π - F.gap), F.dual i (s, -17 / 20) ∉ Gc.union := fun s hs' => by
    rw [hGu]
    intro hmem
    obtain ⟨e, u, hu⟩ := mem_iUnion.1 hmem
    obtain ⟨-, q, hq⟩ := F.band_dual i e (Complex.arg u, 0) (s, -17 / 20) (by simp) (by norm_num) hu
    rcases le_or_gt q 0 with h' | h'
    · have : (q : ℝ) ≤ 0 := by exact_mod_cast h'
      rw [abs_lt] at hq
      nlinarith [hq.2, hs'.1, Real.two_pi_pos]
    · have : (1 : ℝ) ≤ q := by exact_mod_cast h'
      rw [abs_lt] at hq
      nlinarith [hq.1, hs'.2, Real.two_pi_pos]
  have cF : ContinuousOn (fun s => 2 * π * (L (F.dual i (s, -17 / 20)) -
      Fc.combo p (F.dual i (s, -17 / 20)))) (Icc (-F.gap) F.gap) := fun s hs' =>
    (continuousAt_const.mul ((L.continuous.comp hdual).continuousAt.sub
      (ContinuousAt.comp (f := fun r => F.dual i (r, -17 / 20))
        (Fc.continuousAt_combo_of_notMem p (hlow s hs')) hdual.continuousAt))).continuousWithinAt
  have cG : ContinuousOn (fun s => 2 * π * Gc.combo m (F.dual i (s, -17 / 20)))
      (Icc F.gap (2 * π - F.gap)) := fun s hs' =>
    (continuousAt_const.mul (ContinuousAt.comp (f := fun r => F.dual i (r, -17 / 20))
      (Gc.continuousAt_combo_of_notMem m (hup s hs')) hdual.continuousAt)).continuousWithinAt
  have e₁ := sub_eq_sub_of_exp_eq isPreconnected_Icc K.continuous.continuousOn cF
    (fun s _ => (hK' s).trans (hexp _)) (a := -F.gap) (b := F.gap) ⟨le_rfl, by linarith⟩
    ⟨by linarith, le_rfl⟩
  have e₂ := sub_eq_sub_of_exp_eq isPreconnected_Icc K.continuous.continuousOn cG
    (fun s _ => (hK' s).trans (Cuts.circleMap_apply _ _ _)) (a := F.gap) (b := 2 * π - F.gap)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hper₁ : F.dual i (2 * π - F.gap, -17 / 20) = F.dual i (-F.gap, -17 / 20) := by
    rw [show 2 * π - F.gap = -F.gap + (1 : ℤ) * (2 * π) by push_cast; ring,
      (F.isBand_dual i).periodic_int]
  rw [hper₁] at e₂
  -- the two sides of the core differ by the jump
  have hP : ∀ s : ℝ, |s| = F.gap → (F.periodic j (F.dual i (s, -17 / 20)) : ℝ) =
      L (F.dual i (s, -17 / 20)) -
        (Fc.combo p (F.dual i (s, -17 / 20)) + Gc.combo m (F.dual i (s, -17 / 20))) :=
    fun s hs' => by
    refine (hv _ ?_).symm
    rintro (hmem | hmem)
    · exact hlow s (abs_le.1 hs'.le) hmem
    · rcases (abs_eq hg₀.le).1 hs' with rfl | rfl
      · exact hup _ ⟨le_rfl, by linarith⟩ hmem
      · exact hup (2 * π - F.gap) ⟨by linarith, le_rfl⟩ (hper₁ ▸ hmem)
  have hpl := hP F.gap (abs_of_pos hg₀)
  have hmi := hP (-F.gap) (by rw [abs_neg, abs_of_pos hg₀])
  have hjump : (F.periodic j (F.dual i (F.gap, -17 / 20)) : ℝ) -
      F.periodic j (F.dual i (-F.gap, -17 / 20)) = ((if i = j then 1 else 0 : ℤ) : ℝ) := by
    exact_mod_cast F.periodic_jump i j
  refine Circle.degree_eq_of_lift K.continuous hK (t := -F.gap) ?_
  rw [show -F.gap + 2 * π = 2 * π - F.gap by ring]
  linear_combination e₁ + e₂ + (2 * π) * hjump - (2 * π) * hpl + (2 * π) * hmi

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
