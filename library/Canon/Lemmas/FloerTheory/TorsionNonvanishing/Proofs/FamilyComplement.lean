/-
The circles of a winding form attaching families.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Windings
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.HeegaardFloer.TwoHandleTriple

/-!
# The complements of the wound families

For every set `A` and every number of turns the circles of `WindFrame.family` are attaching
circles at each point off them.  Without turns and for all indices they are the upper circles of
the frame; a wound circle and its dual circle cross once, so one may take the place of the other
by a diffeomorphism that fixes the remaining circles; and graphs in disjoint bands cut the surface
as the cores do.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.family_univ_zero`: the upper circles of the frame.
* `FloerTheory.TorsionNonvanishing.WindFrame.isPreconnected_family`: the complement is connected.
* `FloerTheory.TorsionNonvanishing.WindFrame.isAttachingFamily_family`: they are attaching circles.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)
  {A : Finset (Fin k)} {n : ℤ}

/-- The twist without turns moves nothing. -/
theorem bandShift_zero (i : Fin k) (x : X) : bandShift (F.dual i) 0 x = x := by
  by_cases hx : ∀ q : ℝ × ℝ, |q.2| < 1 → F.dual i q ≠ x
  · exact bandShift_of_notMem _ hx
  push Not at hx
  obtain ⟨q, hq, rfl⟩ := hx
  rw [(F.isBand_dual i).bandShift_apply 0 hq]
  simp

/-- The wound circle runs through its dual band as the graph of the turns. -/
theorem twist_core_exp (n : ℤ) (i : Fin k) {θ : ℝ} (hθ : |θ| < 1) :
    F.twist n i (F.band (F.idx i) (θ, 0)) = F.dual i (turnShift n θ, θ) := by
  have h := (F.isRadius i).apply_exp θ hθ
  rw [graphCircle, Manifold.circleDescent_exp
    ((F.isBand_band _).periodic_graph (h := 0) fun _ => rfl)] at h
  rw [show F.band (F.idx i) (θ, 0) = _ from h, twist,
    (F.isBand_dual i).bandShift_apply _ (p := (0, θ)) hθ]
  simp

/-- Without turns and for all indices they are the upper circles of the frame. -/
theorem family_univ_zero : F.family Finset.univ 0 0 = F.core := funext fun j => by
  show graphCircle _ _ = graphCircle _ _
  by_cases hl : ∃ l, F.idx l = j
  · obtain ⟨l, rfl⟩ := hl
    rw [F.windBand_of_mem 0 (Finset.mem_univ l),
      show F.twist 0 l ∘ F.band (F.idx l) = F.band (F.idx l) from funext fun p => by
        rw [comp_apply, twist, show turnShift 0 = 0 from funext fun t => by simp [turnShift],
          bandShift_zero]]
    rfl
  · rw [F.windBand_of_notMem_range _ _ hl]
    rfl

variable [RiemannSurface X]

/-- **A wound circle crosses its dual circle once, transversally.** -/
theorem wound_meets_nearBand {i : Fin k} (hi : i ∉ A) :
    range (F.family (insert i A) n 0 (F.idx i)) ∩ range (F.family A n 0 (F.idx i)) =
        {F.dual i (0, -3 / 4)} ∧
      ∀ u v, F.family (insert i A) n 0 (F.idx i) u = F.family A n 0 (F.idx i) v →
        (conj (velocity (F.family (insert i A) n 0 (F.idx i)) u) *
          velocity (F.family A n 0 (F.idx i)) v).im ≠ 0 := by
  have := F.isOfType.t2Space
  have hd := F.isBand_dual i
  set c := F.family (insert i A) n 0 (F.idx i)
  set c' := F.family A n 0 (F.idx i)
  have hper : ∀ j : Fin d, Periodic ((0 : Fin d → ℝ → ℝ) j) (2 * π) := fun _ _ => rfl
  have hc : ∀ s, c (Circle.exp s) = F.twist n i (F.band (F.idx i) (s, 0)) := fun s => by
    refine (F.family_exp _ _ (hper _) s).trans ?_
    rw [F.windBand_of_mem n (Finset.mem_insert_self i A)]
    rfl
  have hc' : ∀ s, c' (Circle.exp s) = F.dual i (s, -3 / 4) := fun s => by
    refine (F.family_exp _ _ (hper _) s).trans ?_
    rw [F.windBand_of_notMem n hi]
    simp [nearBand, subBand]
  have hs : |(-3 / 4 : ℝ)| < 1 := by norm_num
  have hturn : turnShift n (-3 / 4) = 0 := by simp [turnShift, turns_half]
  have h0 : c (Circle.exp (-3 / 4)) = F.dual i (0, -3 / 4) := by
    rw [hc, F.twist_core_exp n i hs, hturn]
  -- the only crossing
  have key : ∀ u v, c u = c' v → u = Circle.exp (-3 / 4) ∧ v = Circle.exp 0 := by
    intro u v he
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    rw [hc, hc'] at he
    have hx : F.band (F.idx i) (r, 0) = F.dual i (s, -3 / 4) := by
      refine (hd.shiftDiffeomorph (isShift_turnShift n)).injective (he.trans ?_)
      exact ((hd.bandShift_apply _ (p := (s, -3 / 4)) hs).trans (by simp [hturn])).symm
    have hg : graphCircle (F.band (F.idx i)) 0 (Circle.exp r) = F.band (F.idx i) (r, 0) :=
      Manifold.circleDescent_exp ((F.isBand_band _).periodic_graph (h := 0) fun _ => rfl) r
    obtain ⟨θ, hθ, hr⟩ := (F.isRadius i).eq_exp _ (s, -3 / 4) hs (hg.trans hx)
    rw [hr, (F.isRadius i).apply_exp θ hθ] at hg
    obtain ⟨h2, m, hm⟩ := hd.injective (0, θ) (s, -3 / 4) hθ hs (hg.trans hx)
    obtain rfl : θ = -3 / 4 := h2
    exact ⟨hr, Circle.exp_eq_exp.2 ⟨-m, by push_cast; simp only at hm; linarith⟩⟩
  constructor
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, h0⟩, Circle.exp 0, hc' 0⟩)
    rintro x ⟨⟨u, rfl⟩, v, hv⟩
    obtain ⟨rfl, -⟩ := key u v hv.symm
    exact h0
  intro u v he
  obtain ⟨rfl, rfl⟩ := key u v he
  have hsm : ∀ B j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => F.family B n 0 j (Circle.exp φ) :=
    fun B j => ((F.isSmoothEmbedding_family B n (h := 0) contDiff_const (hper j)
      (fun _ => abs_zero.trans_lt one_pos)).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  rw [hd.velocity_eq (hsm _ _)
      ((((isShift_turnShift n).contDiff.differentiable (by simp)) (-3 / 4)).hasDerivAt.prodMk
        (hasDerivAt_id (-3 / 4 : ℝ)))
      (eventually_of_mem
        (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < -3 / 4) (by norm_num : _ < (1 : ℝ)))
        fun φ hφ => (hc φ).trans (F.twist_core_exp n i (abs_lt.2 hφ))),
    hd.velocity_eq (hsm _ _) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _))
      (Eventually.of_forall hc')]
  simp only [id, hturn]
  exact hd.im_conj_mul_ne_zero hs (by simp)

/-- The family of `insert i A` is a diffeomorphic image of that of `A`. -/
theorem isPreconnected_family_insert {i : Fin k} (hi : i ∉ A) :
    IsPreconnected (circleSet (F.family (insert i A) n 0))ᶜ ↔
      IsPreconnected (circleSet (F.family A n 0))ᶜ := by
  have := F.isOfType.compactSpace
  have := F.isOfType.connectedSpace
  have := F.isOfType.t2Space
  set c := F.family (insert i A) n 0
  set c' := F.family A n 0
  have hh : ∀ j : Fin d, ContDiff ℝ ∞ ((0 : Fin d → ℝ → ℝ) j) := fun _ => contDiff_const
  have hper : ∀ j : Fin d, Periodic ((0 : Fin d → ℝ → ℝ) j) (2 * π) := fun _ _ => rfl
  have hsmall : ∀ (j : Fin d) (s : ℝ), |(0 : Fin d → ℝ → ℝ) j s| < 1 := fun _ _ => by simp
  have hsame : ∀ j, j ≠ F.idx i → c j = c' j := fun j hj => by
    show graphCircle _ _ = graphCircle _ _
    by_cases hl : ∃ l, F.idx l = j
    · obtain ⟨l, rfl⟩ := hl
      have hli : l ≠ i := fun h => hj (congrArg _ h)
      simp [windBand_idx, hli]
    · rw [F.windBand_of_notMem_range _ _ hl, F.windBand_of_notMem_range _ _ hl]
  obtain ⟨hbc, htr⟩ := F.wound_meets_nearBand (n := n) hi
  set W : Set X := {F.z} ∪ ⋃ j ∈ {j | j ≠ F.idx i}, range (c j)
  have hWc : IsClosed W := isClosed_singleton.union ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range
      (F.isSmoothEmbedding_family _ n (hh j) (hper j) (hsmall j)).isEmbedding.continuous).isClosed)
  have hdis : ∀ B : Finset (Fin k), (∀ j, j ≠ F.idx i → c j = F.family B n 0 j) →
      Disjoint (range (F.family B n 0 (F.idx i))) W := fun B hB => by
    simp only [W, disjoint_union_right, disjoint_singleton_right, disjoint_iUnion_right]
    refine ⟨fun h => F.z_notMem_family (A := B) (n := n) hsmall (mem_iUnion_of_mem _ h),
      fun j hj => ?_⟩
    rw [hB j hj]
    exact F.disjoint_family B n hsmall (Ne.symm hj)
  obtain ⟨e, -, heW, -, -, heb⟩ := AbsoluteGrading.exists_onceSwap
    (F.isSmoothEmbedding_family _ n (hh _) (hper _) (hsmall _))
    (F.isSmoothEmbedding_family _ n (hh _) (hper _) (hsmall _)) hbc htr hWc ⟨F.z, .inl rfl⟩
    (hdis _ fun _ _ => rfl) (hdis A hsame)
  have hr : ∀ j, range (c j) = e '' range (c' j) := fun j => by
    rcases eq_or_ne j (F.idx i) with rfl | hj
    · exact heb.symm
    · rw [← hsame j hj, EqOn.image_eq_self fun y hy => heW y (.inr (mem_biUnion hj hy))]
  rw [show (circleSet c)ᶜ = e '' (circleSet c')ᶜ by
    rw [image_compl_eq (f := ⇑e) e.bijective]
    simp only [circleSet, image_iUnion, hr]]
  exact e.toHomeomorph.isPreconnected_image

/-- The complement of the cores of a winding is connected. -/
theorem isPreconnected_family_zero (A : Finset (Fin k)) (n : ℤ) :
    IsPreconnected (circleSet (F.family A n 0))ᶜ := by
  have key : ∀ (n : ℤ) (A : Finset (Fin k)), IsPreconnected (circleSet (F.family A n 0))ᶜ ↔
      IsPreconnected (circleSet (F.family ∅ n 0))ᶜ := fun n A => by
    induction A using Finset.induction with
    | empty => rfl
    | @insert i A hi ih => exact (F.isPreconnected_family_insert hi).trans ih
  have hempty : F.family ∅ n 0 = F.family ∅ 0 0 := funext fun j => by
    show graphCircle _ _ = graphCircle _ _
    by_cases hl : ∃ l, F.idx l = j
    · obtain ⟨l, rfl⟩ := hl
      simp [windBand_idx]
    · rw [F.windBand_of_notMem_range _ _ hl, F.windBand_of_notMem_range _ _ hl]
  rw [key n A, hempty, ← key 0 Finset.univ, F.family_univ_zero]
  exact F.core_isPreconnected

/-- **The complement of the circles of a winding is connected.** -/
theorem isPreconnected_family (A : Finset (Fin k)) (n : ℤ) {h : Fin d → ℝ → ℝ}
    (hh : ∀ j, Continuous (h j)) (hper : ∀ j, Periodic (h j) (2 * π))
    (hsmall : ∀ j s, |h j s| < 1) : IsPreconnected (circleSet (F.family A n h))ᶜ := by
  have := F.isOfType.t2Space
  obtain ⟨m, ⟨hm0, hm⟩, hlt⟩ : ∃ m : ℝ, m ∈ Ioo 0 1 ∧ ∀ j s, |h j s| < m := by
    have hev : ∀ j, ∀ᶠ m in 𝓝[<] (1 : ℝ), ∀ s, |h j s| < m := fun j => by
      obtain ⟨_, ⟨s₀, rfl⟩, hmax⟩ := (((hper j).comp abs).compact_of_continuous
        Real.two_pi_pos.ne' (hh j).abs).exists_isGreatest (range_nonempty _)
      filter_upwards [Ioo_mem_nhdsLT (hsmall j s₀)] with m hm s
      exact (hmax ⟨s, rfl⟩).trans_lt hm.1
    obtain ⟨m, hlt, hm⟩ := ((eventually_all.2 hev).and (Ioo_mem_nhdsLT one_pos)).exists
    exact ⟨m, hm, hlt⟩
  have hG := fun j => F.isBand_windBand A n j
  have hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 →
      F.windBand A n i p = F.windBand A n j q → i = j := fun _ _ _ _ => F.windBand_disjoint A n
  have key := isPreconnected_diff_graphs hG hd (D := ∅) (fun _ _ _ => notMem_empty _) hm hper hlt
    (isPreconnected_diff_strips hG hd (fun _ _ _ => notMem_empty _) hm0 hm ?_)
  · convert key using 1
    simp only [circleSet, union_empty, family,
      range_graphCircle ((hG _).periodic_graph (hper _))]
  · convert F.isPreconnected_family_zero A n using 1
    simp only [circleSet, union_empty, family,
      range_graphCircle ((hG _).periodic_graph (h := 0) fun _ => rfl), Pi.zero_apply]

/-- **The circles of a winding are attaching circles** at every point off them. -/
theorem isAttachingFamily_family (A : Finset (Fin k)) (n : ℤ) {h : Fin d → ℝ → ℝ}
    (hh : ∀ j, ContDiff ℝ ∞ (h j)) (hper : ∀ j, Periodic (h j) (2 * π))
    (hsmall : ∀ j s, |h j s| < 1) {p : X} (hp : p ∉ circleSet (F.family A n h)) :
    IsAttachingFamily (F.family A n h) p :=
  ⟨fun j => F.isSmoothEmbedding_family A n (hh j) (hper j) (hsmall j),
    F.disjoint_family A n hsmall,
    F.isPreconnected_family A n (fun j => (hh j).continuous) hper hsmall, hp⟩

end WindFrame

end FloerTheory.TorsionNonvanishing

end
