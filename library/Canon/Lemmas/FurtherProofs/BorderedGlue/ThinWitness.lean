/-
A witness of the cores of a slide is one of the thin family.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinTests
import Canon.Lemmas.FurtherProofs.BorderedGlue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Witness

/-!
# Witnesses of thin slides

For every thin circle a periodic lift of the cores and the thin family has a coefficient on that
circle alone and the value zero on the basepoints and the witness, which the frame avoids.  So a
periodic lift of the glued lower circles and the left β-circles with the thin family becomes, up to
a positive factor and with the same signs on the witness, one with the cores; a witness of the
cores is one of the thin family.

## Main results

* `FurtherProofs.BorderedGlue.isWitness_pairCuts_of_lifts`: for cuts.
* `FurtherProofs.BorderedGlue.isCircleWitness_thinFamily`: for thin slides.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy BorderedFloer
  BorderedFloer.Gluing
open FarFloer.Signs (SlideFrame thinFamily IsThinParam exists_thinLift thinFamily_spec
  thinDomain_eq_zero_of_mem)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

section Cuts

variable {X : Type*} [TopologicalSpace X] {ι κ ν μ : Type*}

/-- A family of cuts numbered by two kinds is the pair of its parts. -/
theorem exists_pairCuts_eq (G₀ : CutFamily X ν) (e : ν ≃ ι ⊕ κ) :
    ∃ (A : CutFamily X ι) (B : CutFamily X κ) (h : ∀ i j, Disjoint (A.curve i) (B.curve j)),
      pairCuts A B h e = G₀ ∧ (∀ i, A.curve i = G₀.curve (e.symm (.inl i))) ∧
        ∀ j, B.curve j = G₀.curve (e.symm (.inr j)) := by
  refine ⟨⟨fun i => G₀.curve (e.symm (.inl i)), fun i => G₀.cut (e.symm (.inl i)),
      fun i => G₀.isCut _, fun i j h => G₀.disjoint (by simpa using h), fun i => G₀.isConnected _⟩,
    ⟨fun j => G₀.curve (e.symm (.inr j)), fun j => G₀.cut (e.symm (.inr j)),
      fun j => G₀.isCut _, fun i j h => G₀.disjoint (by simpa using h), fun j => G₀.isConnected _⟩,
    fun i j => G₀.disjoint (by simp), ?_, fun i => rfl, fun j => rfl⟩
  obtain ⟨curve, cut, isCut, disjoint, isConnected⟩ := G₀
  unfold pairCuts
  congr 1 <;> funext k <;>
  · conv_rhs => rw [← e.symm_apply_apply k]
    generalize e k = x
    rcases x with i | j <;> rfl

variable [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] {A : CutFamily X ι}
  {G Hc : CutFamily X κ} {hG : ∀ i j, Disjoint (A.curve i) (G.curve j)}
  {hH : ∀ i j, Disjoint (A.curve i) (Hc.curve j)} {e : ν ≃ ι ⊕ κ} {F : CutFamily X μ}
  {b Q : Set X}

/-- **A witness follows lifts with one coefficient each.**  When each cut of the second moving part
has a periodic lift with the first that has a coefficient on it alone and vanishes on the witness,
and every point off the second moving part is joined to a base point off it, a witness with the
first moving part is one with the second. -/
theorem isWitness_pairCuts_of_lifts (hw : IsWitness F (pairCuts A G hG e) b Q)
    (hlift : ∀ l, ∃ k m L, IsPeriodicLift G Hc (b ∪ Q) k m L ∧ ∀ j, m j = 0 ↔ j ≠ l)
    (hjoin : ∀ x, x ∉ Hc.union → ∃ y ∈ b, JoinedIn Hc.unionᶜ y x) :
    IsWitness F (pairCuts A Hc hH e) b Q := by
  classical
  intro n m L hL hpos
  choose k ml L' hL' hml using hlift
  set a := m ∘ e.symm ∘ Sum.inl with ha
  set c := m ∘ e.symm ∘ Sum.inr with hc
  set d : κ → ℤ := fun l => ml l l
  set M : ℤ := ∏ l, d l * d l
  have hM : 0 < M := Finset.prod_pos fun l _ => mul_self_pos.2 fun h => (hml l l).1 h rfl
  set N : κ → ℤ := fun l => c l * d l * ∏ u ∈ Finset.univ.erase l, d u * d u
  have hN : ∀ l, N l * d l = M * c l := fun l => by
    simp only [N, M, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    ring
  set p : ν → ℤ := fun i => Sum.elim (fun i => M * a i) (fun j => -∑ l, N l * k l j) (e i) with hp
  have hpG : ∀ x, (pairCuts A G hG e).combo p x =
      M * A.combo a x - ∑ l, (N l : ℝ) * G.combo (k l) x := fun x => by
    rw [combo_pairCuts, show p ∘ e.symm ∘ Sum.inl = fun i => M * a i from funext fun i => by
      simp [hp], show p ∘ e.symm ∘ Sum.inr = fun j => -∑ l, N l * k l j from funext fun j => by
      simp [hp]]
    simp only [CutFamily.combo, Int.cast_mul, Int.cast_neg, Int.cast_sum, neg_mul,
      Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have hmH : ∀ x, ∑ l, (N l : ℝ) * Hc.combo (ml l) x = M * Hc.combo c x := fun x => by
    simp only [CutFamily.combo, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j (fun l _ hl => by rw [(hml l j).2 (Ne.symm hl)]; simp)
      fun h => absurd (Finset.mem_univ j) h, ← mul_assoc, ← mul_assoc, ← Int.cast_mul,
      ← Int.cast_mul, hN]
  let L'' : C(X, ℝ) := ⟨fun x => M * L x - ∑ l, (N l : ℝ) * L' l x,
    (continuous_const.mul L.continuous).sub
      (continuous_finsetSum _ fun l _ => continuous_const.mul (L' l).continuous)⟩
  have hval : ∀ x, liftValue F (pairCuts A G hG e) (fun i => M * n i) p L'' x =
      M * liftValue F (pairCuts A Hc hH e) n m L x -
        ∑ l, (N l : ℝ) * liftValue G Hc (k l) (ml l) (L' l) x := fun x => by
    have hF : F.combo (fun i => M * n i) x = M * F.combo n x := by
      simp only [CutFamily.combo, Int.cast_mul, Finset.mul_sum, mul_assoc]
    simp only [liftValue, L'', ContinuousMap.coe_mk, hF, hpG, combo_pairCuts, ← ha, ← hc, mul_sub,
      mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmH]
    ring
  have hzero : ∀ y ∈ b ∪ Q, liftValue F (pairCuts A G hG e) (fun i => M * n i) p L'' y =
      M * liftValue F (pairCuts A Hc hH e) n m L y := fun y hy => by
    rw [hval, Finset.sum_eq_zero (fun l _ => by rw [(hL' l).2 y hy, mul_zero]), sub_zero]
  have hcoe : ∀ x, ((F.combo (fun i => M * n i) x + (pairCuts A G hG e).combo p x : ℝ) :
      AddCircle (1 : ℝ)) = (L'' x : AddCircle (1 : ℝ)) := fun x => by
    obtain ⟨v, hv⟩ := hL.exists_int x
    choose w hw' using fun l => (hL' l).exists_int x
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨-(M * v - ∑ l, N l * w l), ?_⟩
    have h := hval x
    rw [hv, Finset.sum_congr rfl fun l _ => by rw [hw' l]] at h
    simp only [liftValue] at h
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_sum]
    linarith
  obtain ⟨hn, hp0⟩ := hw (fun i => M * n i) p L'' ⟨hcoe, fun y hy => by
      rw [hzero y (Or.inl hy), hL.2 y hy, mul_zero]⟩ fun q hq => by
      rw [hzero q (Or.inr hq)]
      exact mul_nonneg (Int.cast_nonneg hM.le) (hpos q hq)
  obtain rfl : n = 0 := funext fun i => (mul_eq_zero.1 (congrFun hn i)).resolve_left hM.ne'
  have ha0 : a = 0 := funext fun i => (mul_eq_zero.1
    (show M * a i = 0 by simpa [hp] using congrFun hp0 (e.symm (.inl i)))).resolve_left hM.ne'
  have hL₀ : IsPeriodicLift F Hc b 0 c L := by
    have hG' : ∀ x, (pairCuts A Hc hH e).combo m x = Hc.combo c x := fun x => by
      rw [combo_pairCuts, ← ha, ← hc, ha0]
      simp
    refine ⟨fun x => ?_, fun y hy => ?_⟩
    · rw [← hG']; exact hL.1 x
    · have := hL.2 y hy
      simp only [liftValue, hG'] at this ⊢
      exact this
  have hc0 : c = 0 := hL₀.eq_zero_of_joinedIn hjoin
  refine ⟨rfl, funext fun i => ?_⟩
  rw [← e.symm_apply_apply i]
  generalize e i = x
  rcases x with j | j
  exacts [congrFun ha0 j, congrFun hc0 j]

end Cuts

/-- Each thin circle has a periodic lift of the cores and the thin family with a coefficient on it
alone and the value zero on any part of the avoided set. -/
theorem exists_isPeriodicLift_thin {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K} {ν η : ℝ}
    (P : IsThinParam B ν η) (hb : CurveFamily.IsCurveFamily B.coreCurve)
    {G Hc : CutFamily S (Fin d)} (hG : G.curve = range ∘ B.coreCurve)
    (hH : ∀ i, Hc.curve i = range (thinFamily B ν η i)) {Q : Set S} (hQ : Q ⊆ K) (l : Fin d) :
    ∃ k m L, IsPeriodicLift G Hc Q k m L ∧ ∀ j, m j = 0 ↔ j ≠ l := by
  obtain ⟨k, m, L, hm, hL⟩ := exists_thinLift P hb (congrArg range hG) hH l
  have hGu : G.union = circleSet B.coreCurve := union_eq_circleSet (congrArg range hG)
  have hHu : Hc.union = circleSet (thinFamily B ν η) :=
    union_eq_circleSet (congrArg range (funext hH))
  refine ⟨k, m, L, ⟨fun x => ?_, fun y hy => ?_⟩, hm⟩
  · have he : EqOn (fun x => ((G.combo k x + Hc.combo m x : ℝ) : AddCircle (1 : ℝ)))
        (fun x => (L x : AddCircle (1 : ℝ))) (G.union ∪ Hc.union)ᶜ := fun z hz => by
      show _ = ((L z : ℝ) : AddCircle (1 : ℝ))
      rw [hL z (by rwa [← hGu, ← hHu]), AddCircle.coe_add _ _ (G.combo k z + Hc.combo m z),
        right_eq_add, AddCircle.coe_eq_zero_iff]
      exact ⟨_, zsmul_one _⟩
    refine congrFun (Continuous.ext_on dense_compl_unions ?_ ?_ he) x
    · simp only [AddCircle.coe_add]
      exact (G.continuous_coe_combo k).add (Hc.continuous_coe_combo m)
    · exact (AddCircle.continuous_mk' 1).comp L.continuous
  · have hy' := hQ hy
    have hoff : y ∉ circleSet B.coreCurve ∪ circleSet (thinFamily B ν η) := by
      rintro (h | h)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        obtain ⟨θ, rfl⟩ := (B.range_coreCurve j).subset hj
        exact B.isBandFamily_shell.notMem j (θ, 0) (by simp) hy'
      · exact disjoint_left.1 (thinFamily_spec P).2 hy' h
    show L y - _ = 0
    rw [hL y hoff, thinDomain_eq_zero_of_mem l hy']
    simp

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {H : AnalyticBorderedDiagram W}

/-- **A witness of the cores is one of the thin family**, when the frame avoids the fixed side and
the witness and the complement of the thin family is connected. -/
theorem isCircleWitness_thinFamily {Q K : Set (GluedSurface L H)}
    {B : SlideFrame (GluedSurface L H) H.genus K} (hK : fixedSide L H ∪ Q ⊆ K)
    (h₀ : IsRightNode L H Q B.coreCurve) {ν η : ℝ} (P : IsThinParam B ν η)
    (hcon : IsPreconnected (circleSet (thinFamily B ν η))ᶜ) :
    IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L H).lower
      (upperWith L H (thinFamily B ν η)) := by
  classical
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have : LocallyPathConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyPathConnectedSpace ℂ (GluedSurface L H)
  have hbK : range (gluedBased L H).w ∪ Q ⊆ K :=
    union_subset (range_w_subset_fixedSide.trans (subset_union_left.trans hK))
      (subset_union_right.trans hK)
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding h₀.system.isSmoothEmbedding
    h₀.system.disjoint
  obtain ⟨hc, hKc⟩ := thinFamily_spec P
  obtain ⟨hd, F, G₀, hF, hG₀, hw⟩ := h₀.witness
  -- the cuts of the cores as a pair
  have hdis : Pairwise fun i j => Disjoint (range (upperWith L H B.coreCurve i))
      (range (upperWith L H B.coreCurve j)) := by
    rw [← upper_gluedBased h₀.system h₀.crosses]
    exact (gluedBased L (rightDiagram h₀.system h₀.crosses)).upper_disjoint
  choose σ hσ using fun i => (hG₀.ge (mem_range_self i) :
    range (upperWith L H B.coreCurve i) ∈ range G₀.curve)
  have hσi : Injective σ := fun i j h => by
    by_contra hij
    have hd' : Disjoint (G₀.curve (σ i)) (G₀.curve (σ j)) := by rw [hσ, hσ]; exact hdis hij
    rw [h] at hd'
    exact (G₀.isConnected (σ j)).nonempty.ne_empty (disjoint_self.1 hd')
  set e := (Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi)).symm.trans (upperIndex L H)
  have hcur : ∀ x, G₀.curve (e.symm x) =
      range (Sum.elim (fun j => left L H ∘ L.beta j) B.coreCurve x) := fun x => by
    refine (hσ ((upperIndex L H).symm x)).trans ?_
    show range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm x))) = _
    rw [Equiv.apply_symm_apply]
  obtain ⟨A, G, hAG, hpair, hA, hG⟩ := exists_pairCuts_eq G₀ e
  have hA' : ∀ i, A.curve i = range (left L H ∘ L.beta i) := fun i => (hA i).trans (hcur _)
  have hG' : ∀ j, G.curve j = range (B.coreCurve j) := fun j => (hG j).trans (hcur _)
  obtain ⟨Hc, hHc⟩ := exists_cutFamily_of_circles
    (fun l => ((FarFloer.Signs.thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩).1 l).1)
    fun _ _ h => hc.disjoint h
  have hHu : Hc.union = circleSet (thinFamily B ν η) :=
    union_eq_circleSet (congrArg range (funext hHc))
  have hleft : ∀ i, range (left L H ∘ L.beta i) ⊆ K := fun i => by
    rintro _ ⟨s, rfl⟩
    exact hK (Or.inl (left_mem_fixedSide L H (beta_notMem L i s)))
  have hAH : ∀ i j, Disjoint (A.curve i) (Hc.curve j) := fun i j => by
    rw [hA', hHc]
    exact hKc.mono (hleft i) (subset_iUnion (fun j => range (thinFamily B ν η j)) j)
  have hlift : ∀ l, ∃ k m L', IsPeriodicLift G Hc (range (gluedBased L H).w ∪ Q) k m L' ∧
      ∀ j, m j = 0 ↔ j ≠ l :=
    exists_isPeriodicLift_thin P hfam (G := G) (funext hG') hHc hbK
  have hjoin : ∀ x, x ∉ Hc.union →
      ∃ y ∈ range (gluedBased L H).w, JoinedIn Hc.unionᶜ y x := fun x hx => by
    have hy : (gluedBased L H).w ⟨0, Nat.one_pos⟩ ∉ Hc.union := fun h =>
      disjoint_left.1 hKc (hbK (Or.inl (mem_range_self _))) (hHu ▸ h)
    exact ⟨_, mem_range_self _, (Hc.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨x, hx⟩, hHu ▸ hcon⟩).joinedIn _ hy x hx⟩
  refine ⟨disjoint_union_right.2 ⟨(disjoint_union_right.1 hd).1, ?_⟩, F,
    pairCuts A Hc hAH e, hF, ?_,
    isWitness_pairCuts_of_lifts (hpair.symm ▸ hw) hlift hjoin⟩
  · refine disjoint_left.2 fun x hx hxu => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxu
    change x ∈ range (Sum.elim _ _ (upperIndex L H i)) at hi
    revert hi
    generalize hz : upperIndex L H i = z
    rcases z with j | j <;> intro hi
    · refine disjoint_left.1 (disjoint_union_right.1 hd).2 hx (mem_iUnion.2 ⟨i, ?_⟩)
      show x ∈ range (Sum.elim _ _ (upperIndex L H i))
      rwa [hz]
    · exact disjoint_left.1 hKc (hbK hx) (mem_iUnion.2 ⟨j, hi⟩)
  · refine Eq.trans ((e.surjective.range_comp (Sum.elim A.curve Hc.curve)).trans ?_)
      (range_upperWith L H (thinFamily B ν η)).symm
    refine Eq.trans (Set.Sum.elim_range _ _) ?_
    exact congrArg₂ (· ∪ ·) (congrArg range (funext hA')) (congrArg range (funext hHc))

end FurtherProofs.BorderedGlue

end
