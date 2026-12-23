/-
Values on the regions cut out by curves that do not jump across one family.
-/
import Canon.Lemmas.Topology.SuperlevelComponent
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Values on regions

A value on each region off curves `T` has one value near a point of `T` in a set `X` when the two
sides there agree.  The points where they differ form a closed and open part of the curves without
crossings.  A region beside one of them that is a disc with a corner has a connected frontier
that reaches a crossing, so there are none, and the value is constant on a connected `X`.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.eq_zero_of_hasOneValue`: the values vanish.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Set Filter Topology Metric

variable {Y : Type*} [TopologicalSpace Y]

/-- Near `x` the function takes one value off `T`, and `x` is near such points. -/
def HasOneValue (T : Set Y) (F : Y → ℤ) (x : Y) : Prop :=
  x ∈ closure Tᶜ ∧ ∃ v, ∀ᶠ y in 𝓝 x, y ∉ T → F y = v

/-- **The frontier of a component that is a disc is connected.** -/
theorem isPreconnected_frontier_of_disc [CompactSpace Y] [T2Space Y] {T : Set Y} {y₀ : Y}
    (φ : connectedComponentIn Tᶜ y₀ ≃ₜ ball (0 : ℂ) 1) :
    ∃ J ⊆ T, IsPreconnected J ∧
      ∀ x ∈ T, x ∈ closure (connectedComponentIn Tᶜ y₀) → x ∈ J := by
  set R := connectedComponentIn Tᶜ y₀
  set g : ball (0 : ℂ) 1 → Y := fun z => (φ.symm z : Y)
  have hg : Continuous g := continuous_subtype_val.comp φ.symm.continuous
  -- the ends of the disc
  set E : Ioo (0 : ℝ) 1 → Set Y := fun r => closure (g '' {z | r.1 < ‖(z : ℂ)‖})
  have hring : ∀ r : Ioo (0 : ℝ) 1,
      IsPreconnected {z : ball (0 : ℂ) 1 | r.1 < ‖(z : ℂ)‖} := by
    intro r
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have e : Subtype.val '' {z : ball (0 : ℂ) 1 | r.1 < ‖(z : ℂ)‖} =
        (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (Ioo r.1 1 ×ˢ univ) := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(‖(z : ℂ)‖, Complex.arg z), ⟨⟨hz, mem_ball_zero_iff.1 z.2⟩, trivial⟩,
          Complex.norm_mul_exp_arg_mul_I _⟩
      · rintro ⟨⟨s, θ⟩, ⟨hs, -⟩, rfl⟩
        have hn : ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ = s := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (r.2.1.trans hs.1).le]
        exact ⟨⟨_, mem_ball_zero_iff.2 (hn.trans_lt hs.2)⟩, (show r.1 < ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ by rw [hn]; exact hs.1), rfl⟩
    rw [e]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  refine ⟨⋂ r, E r, fun x hx => ?_, ?_, fun x hxT hx => mem_iInter.2 fun r => ?_⟩
  · have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    by_contra hxT
    have hR : x ∈ R := by
      have hcl : x ∈ closure R := closure_mono (image_subset_iff.2 fun z _ => (φ.symm z).2)
        (mem_iInter.1 hx ⟨1 / 2, by norm_num, by norm_num⟩)
      have hins : IsPreconnected (insert x R) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hcl subset_closure)
      by_cases hy : y₀ ∈ Tᶜ
      · exact hins.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hy))
          (insert_subset hxT (connectedComponentIn_subset _ _)) (mem_insert _ _)
      · rw [show R = ∅ from connectedComponentIn_eq_empty hy, closure_empty] at hcl
        exact hcl.elim
    -- a point of the disc is away from its ends
    have hz : ‖(φ ⟨x, hR⟩ : ℂ)‖ < 1 := mem_ball_zero_iff.1 (φ ⟨x, hR⟩).2
    obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hz (zero_lt_one' ℝ))
    obtain ⟨hzr, hr0⟩ := max_lt_iff.1 hr
    have hopen : IsOpen (φ ⁻¹' {z | ‖(z : ℂ)‖ < r}) :=
      (isOpen_lt (by fun_prop) continuous_const).preimage φ.continuous
    obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 hopen
    have hxW : x ∈ W := by
      have : (⟨x, hR⟩ : R) ∈ Subtype.val ⁻¹' W := by
        rw [hWe]
        exact hzr
      exact this
    obtain ⟨_, huW, z, hz', rfl⟩ := mem_closure_iff.1 (mem_iInter.1 hx ⟨r, hr0, hr1⟩) W hW hxW
    have : φ.symm z ∈ φ ⁻¹' {z | ‖(z : ℂ)‖ < r} := by
      rw [← hWe]
      exact huW
    simp only [mem_preimage, Homeomorph.apply_symm_apply] at this
    exact lt_asymm (show ‖(z : ℂ)‖ < r from this) (show r < ‖(z : ℂ)‖ from hz')
  · have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    refine isPreconnected_iInter_of_directed ?_ (fun r => isClosed_closure)
      fun r => ((hring r).image g hg.continuousOn).closure
    intro r s
    rcases le_total r.1 s.1 with h | h
    · exact ⟨s, closure_mono (image_mono fun z hz => lt_of_le_of_lt h hz), subset_rfl⟩
    · exact ⟨r, subset_rfl, closure_mono (image_mono fun z hz => lt_of_le_of_lt h hz)⟩
  · have hK : IsCompact (g '' {z | ‖(z : ℂ)‖ ≤ r.1}) := by
      refine IsCompact.image ?_ hg
      rw [Topology.IsInducing.subtypeVal.isCompact_iff]
      have e : Subtype.val '' {z : ball (0 : ℂ) 1 | ‖(z : ℂ)‖ ≤ r.1} = closedBall 0 r.1 := by
        ext u
        refine ⟨by rintro ⟨z, hz, rfl⟩; exact mem_closedBall_zero_iff.2 hz, fun hu => ?_⟩
        exact ⟨⟨u, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hu).trans_lt r.2.2)⟩,
          mem_closedBall_zero_iff.1 hu, rfl⟩
      rw [e]
      exact isCompact_closedBall _ _
    have hsub : R ⊆ g '' {z | ‖(z : ℂ)‖ ≤ r.1} ∪ g '' {z | r.1 < ‖(z : ℂ)‖} := by
      intro u hu
      rcases le_or_gt ‖(φ ⟨u, hu⟩ : ℂ)‖ r.1 with h | h
      · exact Or.inl ⟨φ ⟨u, hu⟩, h, congrArg Subtype.val (φ.symm_apply_apply _)⟩
      · exact Or.inr ⟨φ ⟨u, hu⟩, h, congrArg Subtype.val (φ.symm_apply_apply _)⟩
    have := closure_mono hsub hx
    rw [closure_union, hK.isClosed.closure_eq] at this
    refine this.resolve_left ?_
    rintro ⟨z, -, rfl⟩
    exact connectedComponentIn_subset _ _ (φ.symm z).2 hxT

/-- Beside a chart in which `T` is the real axis all points of the axis are alike. -/
theorem hasOneValue_iff_of_axis {T : Set Y} {F : Y → ℤ}
    (hF : ∀ y z, z ∈ connectedComponentIn Tᶜ y → F z = F y) (e : OpenPartialHomeomorph Y ℂ)
    (ht : e.target = ball 0 1) (haxis : ∀ y ∈ e.source, y ∈ T ↔ (e y).im = 0) {x x' : Y}
    (hx : x ∈ e.source) (hx' : x' ∈ e.source) (hxT : x ∈ T) (hxT' : x' ∈ T) :
    HasOneValue T F x → HasOneValue T F x' := by
  rintro ⟨-, v, hv⟩
  have hside : ∀ σ : ℝ, σ ≠ 0 → ∀ y ∈ e.source, ∀ y' ∈ e.source, 0 < σ * (e y).im →
      0 < σ * (e y').im → F y' = F y := by
    intro σ _ y hy y' hy' h h'
    set H : Set ℂ := ball 0 1 ∩ {z | 0 < σ * z.im}
    have hH : IsPreconnected (e.symm '' H) := by
      refine ((convex_ball (0 : ℂ) 1).inter ?_).isPreconnected.image _
        (e.continuousOn_symm.mono (ht ▸ inter_subset_left))
      exact convex_halfSpace_gt (IsLinearMap.mk (fun a b => by simp [mul_add])
        fun a b => by simp [mul_left_comm]) 0
    refine hF y y' (hH.subset_connectedComponentIn ⟨e y, ⟨ht ▸ e.map_source hy, h⟩, e.left_inv hy⟩
      ?_ ⟨e y', ⟨ht ▸ e.map_source hy', h'⟩, e.left_inv hy'⟩)
    rintro _ ⟨z, ⟨hzb, hzσ⟩, rfl⟩ hzT
    have hzt : z ∈ e.target := ht ▸ hzb
    have := (haxis _ (e.map_target hzt)).1 hzT
    rw [e.right_inv hzt] at this
    simp [this] at hzσ
  -- each side reaches each point of the axis
  have hreach : ∀ u ∈ e.source, u ∈ T → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ W ∈ 𝓝 u,
      ∃ y ∈ W, y ∈ e.source ∧ y ∉ T ∧ 0 < σ * (e y).im := by
    intro u hu huT σ hσ W hW
    have him := (haxis u hu).1 huT
    have ht' : e u ∈ e.target := e.map_source hu
    have hlim : Tendsto (fun s : ℝ => e.symm (e u + (σ * s : ℝ) * Complex.I)) (𝓝[>] 0) (𝓝 u) := by
      have h1 : Tendsto (fun s : ℝ => e u + (σ * s : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 (e u)) :=
        (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      have h2 := (e.continuousAt_symm ht').tendsto.comp h1
      rwa [e.left_inv hu] at h2
    obtain ⟨s, ⟨hsW, hs⟩, hst⟩ := ((hlim.eventually hW).and (self_mem_nhdsWithin (a := (0 : ℝ))
      (s := Ioi (0 : ℝ)))).and (((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ =>
        e u + (σ * s : ℝ) * Complex.I) 0 (e u) (by simp)).mono_left nhdsWithin_le_nhds).eventually
          (e.open_target.mem_nhds ht')) |>.exists
    have hpos : 0 < σ * (e (e.symm (e u + (σ * s : ℝ) * Complex.I))).im := by
      rw [e.right_inv hst]
      rcases hσ with rfl | rfl <;> simp [him, show (0 : ℝ) < s from hs]
    refine ⟨_, hsW, e.map_target hst, fun hT => ?_, hpos⟩
    rw [(haxis _ (e.map_target hst)).1 hT, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have hval : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ y ∈ e.source, 0 < σ * (e y).im → F y = v := by
    intro σ hσ y hy hpos
    obtain ⟨y', hy', hy's, hy'T, hy'pos⟩ := hreach x hx hxT σ hσ _ hv
    exact (hside σ (by rcases hσ with rfl | rfl <;> norm_num) y' hy's y hy hy'pos hpos).trans
      (hy' hy'T)
  refine ⟨mem_closure_iff_nhds.2 fun W hW => ?_, v, ?_⟩
  · obtain ⟨y, hy, -, hyT, -⟩ := hreach x' hx' hxT' 1 (Or.inl rfl) W hW
    exact ⟨y, hy, hyT⟩
  · filter_upwards [e.open_source.mem_nhds hx'] with y hy hyT
    rcases lt_or_gt_of_ne (fun h => hyT ((haxis y hy).2 h)) with h | h
    · exact hval (-1) (Or.inr rfl) y hy (by linarith)
    · exact hval 1 (Or.inl rfl) y hy (by linarith)

/-- **The values vanish.** -/
theorem eq_zero_of_hasOneValue [CompactSpace Y] [T2Space Y] [LocallyConnectedSpace Y]
    {T X Q : Set Y} {F : Y → ℤ} (hT : IsClosed T) (hX : IsPreconnected X) (hXo : IsOpen X)
    (hTX : Tᶜ ⊆ X) (hQ : Q ⊆ T) (hQc : IsClosed Q) {w : Y} (hw : w ∉ T) (hFw : F w = 0)
    (hcl : ∀ x ∈ closure (T ∩ X), x ∈ X ∨ x ∈ Q)
    (hF : ∀ y z, z ∈ connectedComponentIn Tᶜ y → F z = F y)
    (hflat : ∀ x ∈ T, x ∉ Q → ∃ e : OpenPartialHomeomorph Y ℂ, x ∈ e.source ∧
      e.target = ball 0 1 ∧ ∀ y ∈ e.source, y ∈ T ↔ (e y).im = 0)
    (hnear : ∀ q ∈ Q, ∀ᶠ x in 𝓝 q, x ∈ T ∩ X → HasOneValue T F x)
    (hdisc : ∀ y ∉ T, F y ≠ 0 → Nonempty (connectedComponentIn Tᶜ y ≃ₜ ball (0 : ℂ) 1) ∧
      (closure (connectedComponentIn Tᶜ y) ∩ Q).Nonempty)
    {y : Y} (hy : y ∉ T) : F y = 0 := by
  have hcomp : ∀ u ∉ T, connectedComponentIn Tᶜ u ∈ 𝓝 u := fun u hu =>
    hT.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hu)
  -- where the two sides differ
  set K : Set Y := {x | x ∈ T ∩ X ∧ x ∉ Q ∧ ¬HasOneValue T F x}
  have hlocal : ∀ x ∈ T, x ∈ X → x ∉ Q → ∀ᶠ x' in 𝓝 x, x' ∈ T →
      (HasOneValue T F x' ↔ HasOneValue T F x) := fun x hxT hxX hxQ => by
    obtain ⟨e, he, ht, haxis⟩ := hflat x hxT hxQ
    filter_upwards [e.open_source.mem_nhds he] with x' hx' hx'T
    exact ⟨hasOneValue_iff_of_axis hF e ht haxis hx' he hx'T hxT,
      hasOneValue_iff_of_axis hF e ht haxis he hx' hxT hx'T⟩
  have hKcl : IsClosed K := by
    refine isClosed_iff_frequently.2 fun x hx => ?_
    have hxc : x ∈ closure (T ∩ X) :=
      mem_closure_iff_frequently.2 (hx.mono fun u hu => hu.1)
    have hxT : x ∈ T := hT.closure_eq ▸ closure_mono inter_subset_left hxc
    have hxQ : x ∉ Q := fun hq =>
      (hx.and_eventually (hnear x hq)).exists.elim fun u hu => hu.1.2.2 (hu.2 hu.1.1)
    have hxX : x ∈ X := (hcl x hxc).resolve_right hxQ
    obtain ⟨u, hu, hu'⟩ := (hx.and_eventually (hlocal x hxT hxX hxQ)).exists
    exact ⟨⟨hxT, hxX⟩, hxQ, fun hg => hu.2.2 ((hu' hu.1.1).2 hg)⟩
  have hgood : ∀ x ∈ X, HasOneValue T F x := by
    intro x hxX
    by_cases hxT : x ∈ T
    swap
    · refine ⟨subset_closure hxT, F x, ?_⟩
      filter_upwards [hcomp x hxT] with u hu _ using hF x u hu
    by_cases hxQ : x ∈ Q
    · exact (hnear x hxQ).self_of_nhds ⟨hxT, hxX⟩
    by_contra hbad
    obtain ⟨e, he, ht, haxis⟩ := hflat x hxT hxQ
    -- one side has a value other than zero
    obtain ⟨u, hu, huT, hu0⟩ : ∃ u ∈ e.source, u ∉ T ∧ F u ≠ 0 := by
      by_contra hno
      push Not at hno
      refine hbad ⟨mem_closure_iff_nhds.2 fun W hW => ?_, 0, ?_⟩
      · have hlim : Tendsto (fun s : ℝ => e.symm (e x + (s : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 x) := by
          have h1 := (e.continuousAt_symm (e.map_source he)).tendsto.comp
            ((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ => e x + (s : ℂ) * Complex.I)
              0 (e x) (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
          rwa [e.left_inv he] at h1
        have htgt : ∀ᶠ s : ℝ in 𝓝[>] 0, e x + (s : ℂ) * Complex.I ∈ e.target :=
          ((Continuous.tendsto' (by fun_prop : Continuous fun s : ℝ => e x + (s : ℂ) * Complex.I)
            0 (e x) (by simp)).mono_left nhdsWithin_le_nhds).eventually
              (e.open_target.mem_nhds (e.map_source he))
        obtain ⟨s, hsW, hst, hs⟩ :=
          ((hlim.eventually hW).and (htgt.and self_mem_nhdsWithin)).exists
        refine ⟨_, hsW, fun hT' => ?_⟩
        have := (haxis _ (e.map_target hst)).1 hT'
        rw [e.right_inv hst] at this
        simp [(haxis x he).1 hxT] at this
        exact (show (0 : ℝ) < s from hs).ne' this
      · filter_upwards [e.open_source.mem_nhds he] with u hu huT using hno u hu huT
    obtain ⟨⟨φ⟩, q, hq, hqQ⟩ := hdisc u huT hu0
    obtain ⟨J, hJT, hJ, hJall⟩ := isPreconnected_frontier_of_disc φ
    have hxc : x ∈ closure (connectedComponentIn Tᶜ u) := by
      have him : (e u).im ≠ 0 := fun h => huT ((haxis u hu).2 h)
      set H : Set ℂ := ball 0 1 ∩ {z | 0 < (e u).im * z.im}
      have hH : e.symm '' H ⊆ connectedComponentIn Tᶜ u := by
        have hpre : IsPreconnected (e.symm '' H) :=
          ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_gt (IsLinearMap.mk
            (fun a b => by simp [mul_add]) fun a b => by simp [mul_left_comm]) 0)).isPreconnected.image
              _ (e.continuousOn_symm.mono (ht ▸ inter_subset_left))
        refine hpre.subset_connectedComponentIn ⟨e u, ⟨ht ▸ e.map_source hu, mul_self_pos.2 him⟩,
          e.left_inv hu⟩ ?_
        rintro _ ⟨z, ⟨hzb, hzσ⟩, rfl⟩ hzT
        have hzt : z ∈ e.target := ht ▸ hzb
        have := (haxis _ (e.map_target hzt)).1 hzT
        rw [e.right_inv hzt] at this
        simp [this] at hzσ
      refine closure_mono hH ?_
      have h1 : Tendsto (fun s : ℝ => e x + (((e u).im * s : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
          (𝓝 (e x)) := (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      have h2 := (e.continuousAt_symm (e.map_source he)).tendsto.comp h1
      rw [e.left_inv he] at h2
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [h1.eventually (e.open_target.mem_nhds (e.map_source he)),
        self_mem_nhdsWithin] with s hs hs0
      refine mem_image_of_mem _ ⟨ht ▸ hs, ?_⟩
      have h0 : (0 : ℝ) < s := hs0
      have h3 := mul_self_pos.2 him
      simp only [mem_ofPred_eq, Complex.add_im, (haxis x he).1 hxT, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero, zero_add]
      nlinarith [mul_pos h3 h0]
    -- the part where they differ is closed and open on the curves
    obtain ⟨W, hW, hWK⟩ : ∃ W, IsOpen W ∧ W ∩ T = K := by
      refine ⟨interior {z | z ∈ T → z ∈ K}, isOpen_interior, ?_⟩
      refine Subset.antisymm (fun z hz => interior_subset hz.1 hz.2) fun z hz =>
        ⟨mem_interior_iff_mem_nhds.2 ?_, hz.1.1⟩
      filter_upwards [hlocal z hz.1.1 hz.1.2 hz.2.1, hXo.mem_nhds hz.1.2,
        hQc.isOpen_compl.mem_nhds hz.2.1] with z' a b c hz'T
      exact ⟨⟨hz'T, b⟩, c, fun hg => hz.2.2 ((a hz'T).1 hg)⟩
    have hJK := isPreconnected_iff_subset_of_disjoint_closed.1 hJ K (T \ W) hKcl
      (hT.sdiff hW) (fun z hz => by
        by_cases h : z ∈ W
        · exact Or.inl (hWK.subset ⟨h, hJT hz⟩)
        · exact Or.inr ⟨hJT hz, h⟩)
      (eq_empty_of_forall_notMem fun z hz => hz.2.2.2 (hWK.symm.subset hz.2.1).1)
    rcases hJK with hsub | hsub
    · exact (hsub (hJall q (hQ hqQ) hq)).2.1 hqQ
    · exact (hsub (hJall x hxT hxc)).2 (hWK.symm.subset ⟨⟨hxT, hxX⟩, hxQ, hbad⟩).1
  -- one value on the connected set
  set X₀ : Set Y := {x | ∀ᶠ u in 𝓝 x, u ∉ T → F u = 0}
  set X₁ : Set Y := {x | ∀ᶠ u in 𝓝 x, u ∉ T → F u ≠ 0}
  have hcover : X ⊆ X₀ ∪ X₁ := fun x hx => by
    obtain ⟨-, v, hv⟩ := hgood x hx
    by_cases h : v = 0
    · subst h
      exact Or.inl hv
    · exact Or.inr (hv.mono fun u hu hu' => hu hu' ▸ h)
  have hw₀ : w ∈ X₀ := by
    filter_upwards [hcomp w hw] with u hu _ using (hF w u hu).trans hFw
  have hsub : X ⊆ X₀ := fun x hx => (hcover hx).resolve_right fun hx₁ => by
    obtain ⟨u, huX, hu₀, hu₁⟩ := hX X₀ X₁ isOpen_setOfPred_eventually_nhds
      isOpen_setOfPred_eventually_nhds hcover ⟨w, hTX hw, hw₀⟩ ⟨x, hx, hx₁⟩
    obtain ⟨v, hv, hvT⟩ := mem_closure_iff_nhds.1 (hgood u huX).1 _ (inter_mem hu₀ hu₁)
    exact hv.2 hvT (hv.1 hvT)
  exact (hsub (hTX hy)).self_of_nhds hy

end FloerTheory.BorderedUniqueness.CodeSquare
