/-
Pairs between two ends on surfaces: saddles only, all at one level.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Cancel
import Canon.Bridge.Proofs.Sutured.EndFlow.Levels
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Manifold.InteriorNearBoundary
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.EndFlow.Connectedness
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.EndFlow.LowGraph
import Canon.Lemmas.FurtherProofs.RationalSurgery.DecompositionSpace.Cellular

/-!
# Pairs between two ends on a surface

On a surface the points that come backwards from a sink are the sinks alone, so the branches of
one pair only have to be pushed before a source is cancelled.  Once sources and sinks are gone,
a push of the incoming branches leaves no orbit between two saddles, and then all saddles can be
moved to the middle level by a change of the height alone.

## Main results

* `Sutured.EndFlow.IsEndPair.exists_saddles_at_zero`: saddles only, at height zero.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Sutured.EndFlow

open _root_.Sutured.EndFlow
open FurtherProofs.RationalSurgery
open Canon Canon.FlowAttractor

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) P] [IsManifold (𝓡 2) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 2)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

omit [IsManifold (𝓡 2) ∞ P] in
/-- Around a point of an open set of a surface there is a disc whose punctured disc is connected,
non-empty and inside the set. -/
theorem exists_punctured_disc {U : Set P} (hU : IsOpen U) {z : P} (hz : z ∈ U) :
    ∃ N ∈ 𝓝 z, N ⊆ U ∧ IsPreconnected N ∧ IsPreconnected (N \ {z}) ∧ (N \ {z}).Nonempty := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) z
  have hzs : z ∈ e.source := mem_chart_source _ z
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source hzs))
    ((e.continuousAt_symm (e.map_source hzs)).preimage_mem_nhds
      (hU.mem_nhds (by rwa [e.left_inv hzs]))))
  have hbt : ball (e z) r ⊆ e.target := fun w hw => (hball hw).1
  have hcont : ContinuousOn e.symm (ball (e z) r) := e.continuousOn_symm.mono hbt
  have hpun : e.symm '' (ball (e z) r \ {e z}) = e.symm '' ball (e z) r \ {z} := by
    ext w
    constructor
    · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ha, fun hw => hne ?_⟩
      rw [mem_singleton_iff] at hw
      rw [mem_singleton_iff, ← e.right_inv (hbt ha), hw]
    · rintro ⟨⟨a, ha, rfl⟩, hne⟩
      refine mem_image_of_mem _ ⟨ha, fun hw => hne ?_⟩
      rw [mem_singleton_iff] at hw
      rw [mem_singleton_iff, hw, e.left_inv hzs]
  refine ⟨e.symm '' ball (e z) r, ?_, ?_, (convex_ball _ r).isPreconnected.image _ hcont, ?_, ?_⟩
  · rw [e.symm.image_eq_target_inter_inv_preimage hbt]
    exact Filter.inter_mem (e.open_source.mem_nhds hzs)
      ((e.continuousAt hzs).preimage_mem_nhds (ball_mem_nhds _ hr))
  · rintro _ ⟨w, hw, rfl⟩
    exact (hball hw).2
  · rw [← hpun]
    exact (DecompositionSpace.isPreconnected_ball_diff (by simp) (e z) r).image _
      (hcont.mono sdiff_subset)
  · rw [← hpun]
    refine Nonempty.image _ ⟨e z + EuclideanSpace.single 0 (r / 2), ?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
    · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) (mem_singleton_iff.1 h)
      simp at this
      linarith

omit [IsManifold (𝓡 2) ∞ P] in
/-- A connected open set of a surface stays connected and dense in itself when finitely many
points are removed. -/
theorem isPreconnected_sdiff_of_finite [T2Space P] {U F : Set P} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hF : F.Finite) : IsPreconnected (U \ F) ∧ U ⊆ closure (U \ F) := by
  have hd : U ⊆ closure (U \ F) := fun y hy => mem_closure_iff.2 fun O hO hyO => by
    obtain ⟨N, -, hNO, -, -, w, hwN, hwy⟩ := exists_punctured_disc
      ((hO.inter hU).inter (hF.subset (sdiff_subset : F \ {y} ⊆ F)).isClosed.isOpen_compl)
      (show y ∈ O ∩ U ∩ (F \ {y})ᶜ from ⟨⟨hyO, hy⟩, fun h => h.2 rfl⟩)
    exact ⟨w, (hNO hwN).1.1, (hNO hwN).1.2, fun hwF => (hNO hwN).2 ⟨hwF, hwy⟩⟩
  refine ⟨isPreconnected_of_dense_of_locally hUc sdiff_subset hd fun z hz => ?_, hd⟩
  obtain ⟨N, hN, hNU, hNc, hNp, -⟩ := exists_punctured_disc
    (hU.inter (hF.subset (sdiff_subset : F \ {z} ⊆ F)).isClosed.isOpen_compl)
    (show z ∈ U ∩ (F \ {z})ᶜ from ⟨hz, fun h => h.2 rfl⟩)
  refine ⟨N, hN, ?_⟩
  by_cases hzF : z ∈ F
  · rwa [show N ∩ (U \ F) = N \ {z} from Subset.antisymm
      (fun w hw => ⟨hw.1, fun e => hw.2.2 (mem_singleton_iff.1 e ▸ hzF)⟩) fun w hw =>
      ⟨hw.1, (hNU hw.1).1, fun hwF => (hNU hw.1).2 ⟨hwF, hw.2⟩⟩]
  · rwa [show N ∩ (U \ F) = N from inter_eq_left.2 fun w hw => ⟨(hNU hw).1, fun hwF =>
      (hNU hw).2 ⟨hwF, fun e => hzF (mem_singleton_iff.1 e ▸ hwF)⟩⟩]

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)

include h hF

/-- When every component reaches the bottom end, the points off the sinks and the top end have a
connected image in the collapsed space, and their orbits come from the bottom end, from sources
and from saddles. -/
theorem exists_preconnected_offSinks (hb : ∀ z : M, ∃ b ∈ connectedComponent z, f b = -1) :
    ∃ D : Set (Ends f), IsPreconnected D ∧ {d | Ends.height d = -1} ⊆ D ∧
      (fun y => Ends.mk f (ι y)) '' {y | ¬IsLinearZero (pullField ι v) y 2} ⊆ D ∧
      ∀ d ∈ D, ∃ d' ∈ lowEnds ι v f ∪
          (fun y => Ends.mk f (ι y)) '' {q | IsLinearZero (pullField ι v) q 1},
        Tendsto (fun t => (hF.endsFlow h).reverse t d) atTop (𝓝 d') := by
  have hι := h.isInteriorModel
  have := Ends.t2Space h.contMDiff_height.continuous
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) M
  set F : Set P := {y | IsLinearZero (pullField ι v) y 2}
  have hFfin : F.Finite :=
    h.finite_zero.subset fun y hy => pullField_eq_zero_of_isLinearZero hy
  set D₀ : M → Set M := fun z => {x ∈ connectedComponent z | f x ≠ 1 ∧ x ∉ ι '' F}
  have hD₀ : ∀ z, IsPreconnected (D₀ z) := by
    intro z
    set C := connectedComponent z
    have hCo : IsOpen C := isOpen_connectedComponent
    have hin : IsPreconnected (C ∩ (𝓡∂ 2).interior M) := by
      refine isPreconnected_of_dense_of_locally isPreconnected_connectedComponent inter_subset_left
        (fun x hx => ?_) fun x hx => ?_
      · exact mem_closure_iff.2 fun U hU hxU => by
          obtain ⟨w, hw, hwi⟩ := ((𝓡∂ 2).dense_interior (M := M)).inter_open_nonempty _
            (hU.inter hCo) ⟨x, hxU, hx⟩
          exact ⟨w, hw.1, hw.2, hwi⟩
      · obtain ⟨W, hW, s, hs, hsC, hWs⟩ := Manifold.exists_nhds_isPreconnected_interior
          (I := 𝓡∂ 2) (hCo.mem_nhds hx)
        rw [ModelWithCorners.compl_boundary] at hsC hWs
        refine ⟨s ∪ W ∩ C, Filter.mem_of_superset (Filter.inter_mem hW (hCo.mem_nhds hx))
          subset_union_right, ?_⟩
        rwa [show (s ∪ W ∩ C) ∩ (C ∩ (𝓡∂ 2).interior M) = s from
          Subset.antisymm (fun y hy => hy.1.elim id fun h => hWs ⟨hy.2.2, h.1⟩)
            fun y hy => ⟨Or.inl hy, hsC hy⟩]
    have hU : IsPreconnected (ι ⁻¹' C) := by
      refine hι.isOpenEmbedding.isInducing.isPreconnected_image.1 ?_
      rwa [image_preimage_eq_inter_range, hι.range_eq]
    have hUo : IsOpen (ι ⁻¹' C) := hCo.preimage hι.isOpenEmbedding.continuous
    obtain ⟨hG, hd⟩ := isPreconnected_sdiff_of_finite hUo hU hFfin
    refine (hG.image _ hι.isOpenEmbedding.continuous.continuousOn).subset_closure ?_ fun x hx => ?_
    · rintro _ ⟨y, ⟨hy, hyF⟩, rfl⟩
      exact ⟨hy, (_root_.abs_lt.1 (h.abs_lt y)).2.ne,
        fun ⟨y', hy', e⟩ => hyF (hι.isOpenEmbedding.injective e ▸ hy')⟩
    · refine mem_closure_iff.2 fun U hUopen hxU => ?_
      obtain ⟨w, hw, hwi⟩ := ((𝓡∂ 2).dense_interior (M := M)).inter_open_nonempty _
        (hUopen.inter hCo) ⟨x, hxU, hx.1⟩
      obtain ⟨y, rfl⟩ := hι.range_eq.ge hwi
      obtain ⟨y', hy', hyF⟩ := mem_closure_iff.1 (hd hw.2) _
        (hUopen.preimage hι.isOpenEmbedding.continuous) hw.1
      exact ⟨ι y', hy', mem_image_of_mem ι hyF⟩
  have hbD : ∀ b, f b = -1 → b ∈ D₀ b := fun b hb =>
    ⟨mem_connectedComponent, by rw [hb]; norm_num,
      fun ⟨y, _, hy⟩ => (h.abs_lt y).ne (by rw [hy, hb]; norm_num)⟩
  rcases isEmpty_or_nonempty M with hM | ⟨⟨z₀⟩⟩
  · refine ⟨∅, isPreconnected_empty, fun d _ => ?_, fun d hd => ?_, fun d hd => hd.elim⟩
    · obtain ⟨x, -⟩ := Ends.mk_surjective d
      exact hM.elim x
    · obtain ⟨y, -⟩ := hd
      exact hM.elim (ι y)
  obtain ⟨b₀, -, hb₀⟩ := hb z₀
  refine ⟨⋃₀ (range fun z => Ends.mk f '' D₀ z),
    isPreconnected_sUnion (Ends.mk f b₀) _ ?_ ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨b, hb, hfb⟩ := hb z
    exact ⟨b, ⟨hb, by rw [hfb]; norm_num, (hbD b hfb).2.2⟩,
      Ends.mk_eq_of_abs (by rw [hfb]; norm_num) (by rw [hfb, hb₀])⟩
  · rintro _ ⟨z, rfl⟩
    exact (hD₀ z).image _ Ends.continuous_mk.continuousOn
  · intro d hd
    obtain ⟨x, rfl⟩ := Ends.mk_surjective d
    exact mem_sUnion.2 ⟨_, ⟨x, rfl⟩, x, hbD x hd, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact mem_sUnion.2 ⟨_, ⟨ι y, rfl⟩, ι y, ⟨mem_connectedComponent,
      (_root_.abs_lt.1 (h.abs_lt y)).2.ne,
      fun ⟨y', hy', e⟩ => hy (hι.isOpenEmbedding.injective e ▸ hy')⟩, rfl⟩
  · rintro _ ⟨_, ⟨z, rfl⟩, x, ⟨-, hx1, hxF⟩, rfl⟩
    obtain ⟨c, hc, hlim⟩ := (hF.isStrictlyDecreasing h).exists_tendsto
      (Ends.continuous_height h.contMDiff_height.continuous) (hF.finite_restPoints h)
      (Ends.mk f x)
    obtain ⟨x', rfl⟩ := Ends.mk_surjective c
    have hle : f x' ≤ f x := by
      refine le_of_tendsto (((Ends.continuous_height h.contMDiff_height.continuous).tendsto
        _).comp hlim) ((eventually_ge_atTop 0).mono fun t ht => ?_)
      simpa using (hF.isStrictlyDecreasing h).antitone (Ends.mk f x) ht
    have hlt : f x < 1 := lt_of_le_of_ne (_root_.abs_le.1 (h.abs_le x)).2 hx1
    have hx' : v x' = 0 := by
      by_contra hne
      have h1 := congrArg Ends.height (hc (-1 : ℝ))
      have h2 := hF.strictMono_height h hne (show (0 : ℝ) < 1 from one_pos)
      simp at h1 h2
      linarith
    refine ⟨_, ?_, hlim⟩
    by_cases ha : |f x'| = 1
    · rcases (abs_eq (zero_le_one (α := ℝ))).1 ha with e | e
      · linarith
      · exact Or.inl (Or.inl e)
    obtain ⟨w, rfl, hw⟩ := h.exists_of_eq_zero hx' ha
    obtain ⟨i, hi⟩ := h.linear w hw
    have hi2 := hi.1
    interval_cases i
    · exact Or.inl (Or.inr ⟨w, hi, rfl⟩)
    · exact Or.inr ⟨w, hi, rfl⟩
    -- nothing but the sink itself comes from a sink
    exfalso
    obtain ⟨y, hy⟩ := hF.mem_range_of_tendsto h hlim
    obtain rfl : ι y = x := Ends.eq_of_mk_eq (h.abs_lt y).ne hy
    have hneg : IsLinearZero (pullField ι fun q => -v q) w 0 := by
      rw [show pullField ι (fun q => -v q) = fun y => -pullField ι v y from
        funext fun y => hι.pullField_neg v y]
      simpa using hi.neg
    have : y = w := IsLinearZero.eq_of_tendsto_atTop hneg (hF.neg h).isFlowOf h.neg.contMDiff_pull
      ((hF.tendsto_mk_iff h).1 hlim)
    exact hxF ⟨y, this ▸ hi, rfl⟩

end IsPairFlow

namespace IsEndPair

variable (h : IsEndPair ι v f)

include h

/-- A source of a surface is removed with a saddle. -/
theorem exists_cancel_source_surface (hb : ∀ z : M, ∃ b ∈ connectedComponent z, f b = -1) {p₀ : P}
    (hp₀ : IsLinearZero (pullField ι v) p₀ 0) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      {y | pullField ι v' y = 0}.ncard < {y | pullField ι v y = 0}.ncard := by
  obtain ⟨v₁, h₁, hc₁, -, hg, hlo⟩ := h.exists_branches_push isClosed_empty (by simp)
  have hp₁ : IsLinearZero (pullField ι v₁) p₀ 0 :=
    hp₀.congr (hg p₀ (pullField_eq_zero_of_isLinearZero hp₀))
  obtain ⟨Θ, φ, hF⟩ := h₁.exists_isPairFlow
  have hu : {x | f x < 2} = univ :=
    eq_univ_of_forall fun x => (_root_.abs_le.1 (h.abs_le x)).2.trans_lt one_lt_two
  obtain ⟨D, hD, hDb, hDj, hDlim⟩ := hF.exists_preconnected_offSinks h₁ hb
  have hoff : ∀ y, ((IsLinearZero (pullField ι v₁) y 0 ∧ f (ι y) < 2) ∨
      ∃ q, (IsLinearZero (pullField ι v₁) q 1 ∧ f (ι q) < 2) ∧
        Tendsto (fun t => φ t y) atTop (𝓝 q)) → ¬IsLinearZero (pullField ι v₁) y 2 := by
    rintro y (⟨h0, -⟩ | ⟨q, ⟨hq, -⟩, hlim⟩) h2
    · exact absurd (IsLinearZero.unique h0 h2) (by omega)
    · have : y = q := tendsto_nhds_unique
        (by simp [hF.flow_eq_self h₁ (pullField_eq_zero_of_isLinearZero h2)]) hlim
      exact absurd (h2.unique (this ▸ hq)) (by omega)
  have hlim2 : ∀ d ∈ D, ∃ d' ∈ lowEnds ι v₁ f ∪
      (fun y => Ends.mk f (ι y)) '' {q | IsLinearZero (pullField ι v₁) q 1},
      Ends.height d' < 2 ∧ Tendsto (fun t => (hF.endsFlow h₁).reverse t d) atTop (𝓝 d') :=
    fun d hd => by
      obtain ⟨d', hd', hlim⟩ := hDlim d hd
      refine ⟨d', hd', ?_, hlim⟩
      obtain ⟨x, rfl⟩ := Ends.mk_surjective d'
      exact (_root_.abs_le.1 (h.abs_le x)).2.trans_lt one_lt_two
  obtain ⟨p, q, x, x', hp, hq, -, hne, hxp, hxq, hx'q, hx'b⟩ :=
    hF.exists_saddle_to_bottom_of_preconnected h₁ hlo (c := 2)
      (fun z _ => by rw [hu, connectedComponentIn_univ]; exact hb z) hD hDb
      ((image_mono hoff).trans hDj) hlim2 hp₁ (hu.superset (mem_univ (ι p₀)))
  obtain ⟨T, hT⟩ :=
    (hx'b.eventually (eventually_lt_nhds (_root_.abs_lt.1 (h₁.abs_lt p)).1)).exists
  obtain ⟨v', f', h', hc', hiff⟩ := h₁.exists_cancel hF hp hq hxp hxq hx'q hne hT
  refine ⟨v', f', h', hc₁.trans hc', Set.ncard_lt_ncard ⟨fun y hy =>
    (hc₁.of_zero y ((hiff y).1 hy).1).1, fun hsub => ?_⟩ h.finite_zero⟩
  exact ((hiff p).1 (hsub
    (hc₁.of_zero p (pullField_eq_zero_of_isLinearZero hp)).1)).2.1 rfl

/-- When every component reaches both ends the pair can be changed on a compact part of the
interior so that all zeros are saddles whose branches go to the ends. -/
theorem exists_only_saddles (hb : ∀ z : M, ∃ b ∈ connectedComponent z, f b = -1)
    (ht : ∀ z : M, ∃ b ∈ connectedComponent z, f b = 1) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      (∀ y, pullField ι v' y = 0 → IsLinearZero (pullField ι v') y 1) ∧
      HasLowBranches ι v' f' ∧ HasLowBranches ι (fun q => -v' q) fun q => -f' q := by
  have hι := h.isInteriorModel
  have hn : ∀ w : M → EuclideanSpace ℝ (Fin 2),
      pullField ι (fun q => -w q) = fun y => -pullField ι w y :=
    fun w => funext fun y => hι.pullField_neg w y
  induction hm : {y | pullField ι v y = 0}.ncard using Nat.strong_induction_on
    generalizing v f with
  | _ m ih =>
  have hrec : ∀ v₂ f₂, IsEndPair ι v₂ f₂ → IsChange ι v f v₂ f₂ →
      {y | pullField ι v₂ y = 0}.ncard < {y | pullField ι v y = 0}.ncard →
      ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
        (∀ y, pullField ι v' y = 0 → IsLinearZero (pullField ι v') y 1) ∧
        HasLowBranches ι v' f' ∧ HasLowBranches ι (fun q => -v' q) fun q => -f' q := by
    intro v₂ f₂ h₂ hc₂ hlt
    obtain ⟨K, -, hKe⟩ := hc₂.exists_compact
    have hsame : ∀ r, |r| = 1 → ∀ z, (∃ b ∈ connectedComponent z, f b = r) →
        ∃ b ∈ connectedComponent z, f₂ b = r := fun r hr z ⟨b, hbz, hfb⟩ =>
      ⟨b, hbz, (hKe b fun ⟨y, _, hy⟩ => (h.abs_lt y).ne (by rw [hy, hfb, hr])).2.trans hfb⟩
    obtain ⟨v', f', h', hc', hrest⟩ := ih _ (hm ▸ hlt) h₂
      (fun z => hsame (-1) (by norm_num) z (hb z)) (fun z => hsame 1 (by norm_num) z (ht z)) rfl
    exact ⟨v', f', h', hc₂.trans hc', hrest⟩
  by_cases h0 : ∃ p₀, IsLinearZero (pullField ι v) p₀ 0
  · obtain ⟨p₀, hp₀⟩ := h0
    obtain ⟨v₂, f₂, h₂, hc₂, hlt⟩ := h.exists_cancel_source_surface hb hp₀
    exact hrec v₂ f₂ h₂ hc₂ hlt
  by_cases h2 : ∃ p₀, IsLinearZero (pullField ι v) p₀ 2
  · obtain ⟨p₀, hp₀⟩ := h2
    obtain ⟨v₂, f₂, h₂, hc₂, hlt⟩ := h.neg.exists_cancel_source_surface
      (fun z => (ht z).imp fun b hb => ⟨hb.1, by simp [hb.2]⟩)
      (p₀ := p₀) (by rw [hn]; simpa using hp₀.neg)
    exact hrec _ _ h₂.neg (by simpa using hc₂.neg hι) (by simpa [hn] using hlt)
  obtain ⟨v₁, h₁, hc₁, -, -, hlo⟩ := h.exists_branches_push isClosed_empty (by simp)
  have hsad : ∀ y, pullField ι v₁ y = 0 → IsLinearZero (pullField ι v₁) y 1 := fun y hy => by
    obtain ⟨hy0, he⟩ := hc₁.of_zero y hy
    obtain ⟨i, hi⟩ := h.linear y hy0
    have hi2 := hi.1
    interval_cases i
    · exact absurd ⟨y, hi⟩ h0
    · exact hi.congr he
    · exact absurd ⟨y, hi⟩ h2
  refine ⟨v₁, f, h₁, hc₁, hsad, hlo, fun Θ φ hF q y hq hne hlim => ?_⟩
  -- no orbit runs from a saddle to a saddle
  rcases hF.exists_tendsto_atBot h₁.neg y with hbot | ⟨z, hz, hzlim⟩
  · exact Or.inl hbot
  exfalso
  rw [hn, neg_eq_zero] at hz
  have hF' : IsPairFlow ι v₁ Θ.reverse fun t => φ (-t) := by simpa using hF.neg h₁.neg
  have hyq : Tendsto (fun t => φ (-t) y) atBot (𝓝 q) := hlim.comp tendsto_neg_atBot_atTop
  have hyz : Tendsto (fun t => φ (-t) y) atTop (𝓝 z) := hzlim.comp tendsto_neg_atTop_atBot
  by_cases hyz' : y = z
  · subst hyz'
    refine hne (tendsto_nhds_unique (tendsto_const_nhds (f := (atBot : Filter ℝ))) ?_)
    exact hyq.congr fun t => hF'.flow_eq_self h₁ hz t
  rcases hlo _ _ hF' z y (hsad z hz) hyz' hyz with hb' | ⟨p, hp, -⟩
  · have := tendsto_nhds_unique ((h₁.contMDiff_comp.continuous.tendsto q).comp hyq) hb'
    exact (_root_.abs_lt.1 (h₁.abs_lt q)).1.ne' this
  · exact absurd (hp.unique (hsad p (pullField_eq_zero_of_isLinearZero hp))) (by omega)

/-- When every component reaches both ends the pair can be changed on a compact part of the
interior so that all zeros are saddles at height zero. -/
theorem exists_saddles_at_zero (hb : ∀ z : M, ∃ b ∈ connectedComponent z, f b = -1)
    (ht : ∀ z : M, ∃ b ∈ connectedComponent z, f b = 1) :
    ∃ v' f', IsEndPair ι v' f' ∧ IsChange ι v f v' f' ∧
      ∀ y, pullField ι v' y = 0 → IsLinearZero (pullField ι v') y 1 ∧ f' (ι y) = 0 := by
  obtain ⟨v₁, f₁, h₁, hc₁, hsad, hlo, hhi⟩ := h.exists_only_saddles hb ht
  have hι := h.isInteriorModel
  have hn : pullField ι (fun q => -v₁ q) = fun y => -pullField ι v₁ y :=
    funext fun y => hι.pullField_neg v₁ y
  obtain ⟨α, hα, hmin⟩ := Set.exists_min_image _ id
    ((h₁.finite_zero.image fun y => f₁ (ι y)).insert 0) (Set.insert_nonempty _ _)
  have hα0 : α ≤ 0 := hmin 0 (mem_insert _ _)
  have hα1 : -1 < α := by
    rcases hα with rfl | ⟨y, -, rfl⟩
    · norm_num
    · exact (_root_.abs_lt.1 (h₁.abs_lt y)).1
  obtain ⟨f₂, h₂, hc₂, hf₂, -⟩ := h₁.exists_levelled_saddles (fun z hz => Or.inl (hsad z hz)) hlo
    hα1 fun p hp => hmin _ (Or.inr ⟨p, pullField_eq_zero_of_isLinearZero hp, rfl⟩)
  have hsad' : ∀ z, pullField ι (fun q => -v₁ q) z = 0 →
      IsLinearZero (pullField ι fun q => -v₁ q) z 1 := fun z hz => by
    rw [hn] at hz ⊢
    simpa using (hsad z (neg_eq_zero.1 hz)).neg
  obtain ⟨f₃, h₃, hc₃, hf₃, -⟩ := h₂.neg.exists_levelled_saddles (fun z hz => Or.inl (hsad' z hz))
    (HasLowBranches.of_isChange h₁.neg (hc₂.neg hι) hhi) (by norm_num : (-1 : ℝ) < 0)
    fun p hp => by
      have hp0 : pullField ι v₁ p = 0 := by
        have := pullField_eq_zero_of_isLinearZero hp
        rwa [hn, neg_eq_zero] at this
      show (0 : ℝ) ≤ -f₂ (ι p)
      rw [hf₂ p (hsad p hp0)]
      linarith
  refine ⟨v₁, fun q => -f₃ q, by simpa using h₃.neg,
    (hc₁.trans hc₂).trans (by simpa using hc₃.neg hι), fun y hy => ⟨hsad y hy, ?_⟩⟩
  show -f₃ (ι y) = 0
  rw [hf₃ y (hsad' y (by rw [hn]; exact neg_eq_zero.2 hy)), neg_zero]

end IsEndPair

end FurtherProofs.RationalSurgery.Sutured.EndFlow
