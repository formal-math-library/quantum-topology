/-
Relative 2-handlebodies are 2-equivalent to ones that run singly over the cylinder below them.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Single
import Canon.Lemmas.FurtherNotions.KirbyFullness.StandingFans
import Canon.Lemmas.FurtherNotions.KirbySlide.OneHandle

/-!
# One 2-handle over each handle of the cylinder

Let the framed link of a relative 2-handlebody run in fans through the tubes of the handles of
`M_{s,t}`.  For one handle after the other a cancelling pair is added, whose 2-handle runs once over
this handle, and the other 2-handles slide off it.  At the end exactly one 2-handle runs over each
handle of `M_{s,t}`, and only once.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.RunsAlone`: one component runs over a handle of
  `M_{s,t}`.
* `FurtherNotions.RelativeHandlebody.Handlebody.RunsAloneOver`: this for some of the handles, and fans
  over the others.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.HasFans.exists_isSingle`
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t m n : ℕ} {h : ℝ}

/-- The places of the handles of `M_{s,t}`. -/
def baseStand : Fin s ⊕ Fin t → Stand s 0 t :=
  Sum.map id Sum.inr

/-- The feet of the handles of `M_{s,t}` are standard feet on the floor and on the ceiling. -/
theorem OneHandlebody.baseFoot_eq (V : OneHandlebody s t) (x : Fin s ⊕ Fin t) :
    V.baseFoot x = standardFoot (baseStand x).number ((baseStand x).level V.height) := by
  obtain x | x := x <;> rfl

/-- The feet of different handles of `M_{s,t}` are disjoint, also when they are larger. -/
theorem OneHandlebody.eq_of_baseFoot {V : OneHandlebody s t} (hh : 2 < V.height)
    {x y : Fin s ⊕ Fin t} {b c : Bool} {v w : Space} (hv : ‖v‖ < 4) (hw : ‖w‖ < 4)
    (e : V.baseFoot x b v = V.baseFoot y c w) : x = y := by
  rw [V.baseFoot_eq, V.baseFoot_eq] at e
  obtain ⟨h1, -⟩ := eq_of_standardFoot_apply_zero ((PiLp.norm_apply_le v 0).trans hv.le)
    ((PiLp.norm_apply_le w 0).trans_lt hw) (congrArg (fun p : Space => p 0) e)
  have h2 := congrArg (fun p : Space => p 2) e
  simp only [standardFoot_apply_two] at h2
  have h3 := abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt hv)
  have h4 := abs_lt.1 ((PiLp.norm_apply_le w 2).trans_lt hw)
  have h5 : baseStand x = baseStand y :=
    Stand.eq_of_number_eq hh h1 (abs_le.2 ⟨by linarith, by linarith⟩)
  exact Sum.map_injective.2 ⟨injective_id, Sum.inr_injective⟩ h5

namespace Handlebody

/-- The component `K` of the framed link runs once through the tube of the handle `x` of `M_{s,t}`,
it stays near the feet of this handle, and no other component runs through the tube. -/
structure RunsAlone (W : Handlebody s t) (x : Fin s ⊕ Fin t) (K : ℝ × ℝ → W.region.Front) :
    Prop where
  isBandFamily : IsBandFamily (𝓡 3) fun _ : Fin 1 => K
  runsOnce : RunsOnce W.region (W.baseFoot x) K
  near : ∀ p ∈ W.region.trace (bandSet fun _ : Fin 1 => K),
    p ∈ W.trace ∧ ∃ b v, ‖v‖ < 7 / 2 ∧ W.baseFoot x b v = p
  isolated : ∀ p ∈ W.region.trace (bandSet fun _ : Fin 1 => K),
    ∀ᶠ q in 𝓝 p, q ∈ W.trace → q ∈ W.region.trace (bandSet fun _ : Fin 1 => K)
  alone : ∀ p ∈ W.trace, p ∈ balls {W.baseFoot x} →
    p ∈ W.region.trace (bandSet fun _ : Fin 1 => K)

/-- Over each handle of `M_{s,t}` in the set `S` one component of the framed link runs alone, and
over the other handles of `M_{s,t}` the framed link runs in a fan. -/
structure RunsAloneOver (W : Handlebody s t) (S : Finset (Fin s ⊕ Fin t)) : Prop where
  two_lt : 2 < W.height
  exists_runsAlone : ∀ x ∈ S, ∃ K, W.RunsAlone x K
  isFreeOver : ∀ x ∉ S, W.region.IsFreeOver (baseStand x).number ((baseStand x).level W.height)
    (baseStand x).side
  exists_isFan : ∀ x ∉ S, ∃ D w, 0 < w ∧ W.region.IsFan (W.baseFoot x) W.link (baseStand x).side D w

/-- When all handles of `M_{s,t}` are treated, the relative 2-handlebody runs singly. -/
theorem RunsAloneOver.exists_isSingle {W : Handlebody s t} (hW : W.RunsAloneOver Finset.univ) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → W.region.Front) (i : Fin s ⊕ Fin t → Fin n),
      W.IsSingle b i := by
  choose K hK using fun x => hW.exists_runsAlone x (Finset.mem_univ x)
  refine Handlebody.exists_isSingle (K := K) (fun x => (hK x).isBandFamily)
    (fun x => Region.trace_subset_trace_iff.1 fun p hp => ((hK x).near p hp).1) (fun x => ?_)
    (fun x => (hK x).runsOnce) (fun x => ?_) fun x y hxy => ?_
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    by_cases hz' : z ∈ bandSet fun _ : Fin 1 => K x
    · obtain ⟨p, rfl⟩ := W.region.surjective_toFront z
      filter_upwards [Region.isOpenQuotientMap_toFront.isOpenMap.image_mem_nhds
        (continuous_subtype_val.continuousAt.eventually
          ((hK x).isolated p (Region.coe_mem_trace_iff.2 hz')))]
      rintro _ ⟨q, hq, rfl⟩ ⟨h1, h2⟩
      exact h2 (Region.coe_mem_trace_iff.1 (hq (Region.coe_mem_trace_iff.2 h1)))
    · filter_upwards [W.link.isClosed_coe.isOpen_compl.mem_nhds fun h => hz ⟨h, hz'⟩] with q h1 h2
      exact h1 h2.1
  · exact disjoint_left.2 fun p hp hp' => hp.2.2 ((hK x).alone p ⟨hp.1, hp.2.1⟩ hp').2
  · refine disjoint_left.2 fun p hp ⟨_, e, b, v, hv, e'⟩ => hxy ?_
    obtain ⟨-, c, w, hw, rfl⟩ := (hK x).near p hp
    obtain rfl := e
    exact OneHandlebody.eq_of_baseFoot hW.two_lt (hw.trans (by norm_num))
      ((mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num)) e'.symm

/-- **One more handle is treated**: a cancelling pair is added, and the framed link slides off the
handle. -/
theorem RunsAloneOver.exists_insert {W : Handlebody s t} {S : Finset (Fin s ⊕ Fin t)}
    (hW : W.RunsAloneOver S) {y : Fin s ⊕ Fin t} (hy : y ∉ S) :
    ∃ W' : Handlebody s t, W.TwoEquivalent W' ∧ W'.RunsAloneOver (insert y S) := by
  obtain ⟨D, w, hw, hfan⟩ := hW.exists_isFan y hy
  rw [W.baseFoot_eq] at hfan
  obtain ⟨φ, V₁, L₁, L₂, C, K, hφ, hh, hV, hpair, hE, hK, hK₁, hL₂, hCK, hC, e1, e2, e3⟩ :=
    W.exists_disjoint_balls (baseStand y).sq_side (hW.isFreeOver y hy) hw hfan
  obtain ⟨hφ', hfeet⟩ := notMem_feet hφ hh hV
  have hcar : V₁.region.carrier = W.region.carrier := congrArg slab hh
  have hfoot : V₁.baseFoot = W.baseFoot := by
    ext1 x
    rw [V₁.baseFoot_eq, W.baseFoot_eq, hh]
  rw [← W.baseFoot_eq] at hK₁ hC e1 e2 e3
  -- points near the other handles
  have hfar : ∀ x, x ≠ y → ∀ b v, ‖v‖ < 4 →
      W.baseFoot x b v ∉ {p | ∃ b v, ‖v‖ < 7 / 2 ∧ W.baseFoot y b v = p} := by
    rintro x hx b v hv ⟨c, u, hu, e⟩
    exact hx (OneHandlebody.eq_of_baseFoot hW.two_lt hv (hu.trans (by norm_num)) e.symm)
  have htr : ∀ p, p ∈ Handlebody.trace ⟨V₁, L₂⟩ ↔
      p ∈ V₁.region.trace C ∨ p ∈ V₁.region.trace (bandSet fun _ : Fin 1 => K) := fun p => by
    rw [← mem_union, ← Region.trace_union, ← hL₂]
    rfl
  have hoff : ∀ p ∉ {p | ∃ b v, ‖v‖ < 7 / 2 ∧ W.baseFoot y b v = p},
      (p ∈ Handlebody.trace ⟨V₁, L₂⟩ ↔ p ∈ W.trace) := fun p hp => by
    rw [← e3 p hp, htr]
    exact or_iff_left fun h => hp (e2 h)
  have h1 : W.TwoEquivalent ⟨V₁, L₁⟩ := .rel _ _ (Or.inr (Or.inl hpair))
  refine ⟨⟨V₁, L₂⟩, h1.trans _ _ _ (hE.twoEquivalent (W := ⟨V₁, L₁⟩)), hh ▸ hW.two_lt,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain rfl | hxy := eq_or_ne x y
    · -- the new component
      refine ⟨K, hK, hfoot ▸ hK₁, fun p hp => ⟨(htr p).2 (Or.inr hp), hfoot ▸ e2 hp⟩,
        fun p hp => ?_, fun p hp hp' => ((htr p).1 hp).resolve_left fun h =>
          disjoint_left.1 hC h (hfoot ▸ hp')⟩
      have h2 : IsOpen (V₁.region.trace (C : Set V₁.region.Front)ᶜ) := by
        have h3 : V₁.region.trace (C : Set V₁.region.Front)ᶜ =
            (↑) '' (V₁.region.toFront ⁻¹' (C : Set V₁.region.Front)ᶜ) := by
          ext q
          simp [Region.mem_trace_iff]
        rw [h3]
        exact V₁.region.outside.isOpen.isOpenMap_subtype_val _
          (C.isClosed_coe.isOpen_compl.preimage Region.isOpenQuotientMap_toFront.continuous)
      filter_upwards [h2.mem_nhds ⟨hp.1, fun h => disjoint_left.1 hCK h hp.2⟩] with q hq hq'
      exact ((htr q).1 hq').resolve_left fun h => hq.2 h.2
    · -- an old component
      obtain ⟨K₀, hK₀⟩ := hW.exists_runsAlone x ((Finset.mem_insert.1 hx).resolve_left hxy)
      obtain ⟨K', hK', h2⟩ := Region.exists_bands_trace_eq (R₁ := W.region) (R₂ := V₁.region) hφ'
        (hfeet ▸ V₁.isFeet) rfl subset_rfl (subset_insert _ _) hcar (hfeet ▸ subset_insert _ _)
        hfeet.le hK₀.isBandFamily (disjoint_left.2 fun p hp hp' => by
          obtain ⟨-, b, v, hv, rfl⟩ := hK₀.near p hp
          exact hfar x hxy b v (hv.trans (by norm_num)) (e1 hp'))
      have h3 : (fun _ : Fin 1 => K' 0) = K' := funext fun j => by rw [Subsingleton.elim j 0]
      have h4 : V₁.region.trace (bandSet fun _ : Fin 1 => K' 0) =
          W.region.trace (bandSet fun _ : Fin 1 => K₀) :=
        Region.trace_bandSet_congr fun _ => h2 0
      refine ⟨K' 0, h3 ▸ hK', ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hp' => ?_⟩
      · obtain ⟨γ, hγ, h5⟩ := hK₀.runsOnce
        refine ⟨γ, hγ, fun r u hr hu v hv => ?_⟩
        rw [← h5 r u hr hu v hv, ← h2 0 r u hu]
        exact hfoot ▸ Iff.rfl
      · rw [h4] at hp
        obtain ⟨h5, b, v, hv, rfl⟩ := hK₀.near p hp
        exact ⟨(hoff _ (hfar x hxy b v (hv.trans (by norm_num)))).2 h5, b, v, hv, hfoot ▸ rfl⟩
      · rw [h4] at hp ⊢
        obtain ⟨-, b, v, hv, rfl⟩ := hK₀.near p hp
        have h5 : IsClosed (⋃ c, W.baseFoot y c '' closedBall 0 (7 / 2)) :=
          isClosed_iUnion_of_finite fun c => by
            rw [W.baseFoot_eq]
            exact ((isCompact_closedBall 0 _).image
              (contDiff_standardFoot _ _ c).continuous).isClosed
        filter_upwards [hK₀.isolated _ hp, h5.isOpen_compl.mem_nhds fun h => by
          obtain ⟨c, u, hu, e⟩ := mem_iUnion.1 h
          exact hxy (OneHandlebody.eq_of_baseFoot hW.two_lt (hv.trans (by norm_num))
            ((mem_closedBall_zero_iff.1 hu).trans_lt (by norm_num)) e.symm)] with q h6 h7 h8
        refine h6 ((hoff q ?_).1 h8)
        rintro ⟨c, u, hu, rfl⟩
        exact h7 (mem_iUnion.2 ⟨c, u, mem_closedBall_zero_iff.2 hu.le, rfl⟩)
      · rw [h4]
        refine hK₀.alone p ((hoff p ?_).1 hp) (hfoot ▸ hp')
        obtain ⟨_, rfl, b, v, hv, rfl⟩ := hp'
        have := hfar x hxy b v ((mem_closedBall_zero_iff.1 hv).trans_lt (by norm_num))
        exact hfoot ▸ this
  · rw [Finset.mem_insert, not_or] at hx
    obtain ⟨f1, f2, f3⟩ := hW.isFreeOver x hx.2
    rw [← hh] at f1 f2 f3
    refine ⟨hfeet ▸ Or.inr f1, hcar ▸ f2, fun b v hv hv' ψ hψ c u hu e => ?_⟩
    obtain rfl | hψ := hfeet ▸ hψ
    · have h2 := hfar x hx.1 b v hv'
      rw [W.baseFoot_eq x, ← hh] at h2
      exact (h2 (e1 ⟨_, rfl, c, u, hu, e⟩)).elim
    · exact f3 b v hv hv' ψ hψ c u hu e
  · rw [Finset.mem_insert, not_or] at hx
    obtain ⟨D', w', hw', h2⟩ := hW.exists_isFan x hx.2
    refine ⟨D', w', hw', fun b v hv hv' hout => ?_⟩
    have hout' : W.baseFoot x b v ∈ W.region.outside :=
      Region.outside_le (K := {φ}) hcar (hfeet.trans (by rw [union_singleton])) (hfoot ▸ hout)
    exact hfoot ▸ (hoff _ (hfar x hx.1 b v (hv'.trans (by norm_num)))).trans (h2 b v hv hv' hout')

variable {hh : 2 < h} {L : FramedLink (𝓡 3) (standingBase s m t hh).region.Front}
  {b : Fin n → ℝ × ℝ → (standingBase s m t hh).region.Front} {w : ℝ} {k : AttachingMap → ℕ}

/-- At the beginning no handle of `M_{s,t}` is treated. -/
theorem HasFans.runsAloneOver (hf : HasFans ⟨standingBase s m t hh, L⟩ b w k) (hw : 0 < w)
    (hL : (L : Set (standingBase s m t hh).region.Front) = bandSet b) :
    RunsAloneOver ⟨standingBase s m t hh, L⟩ ∅ := by
  let e : Fin s ⊕ Fin t → Stand s m t := Sum.map id Sum.inr
  have he : ∀ x, (baseStand x).number = (e x).number ∧ (baseStand x).level h = (e x).level h ∧
      (baseStand x).side = (e x).side := fun x => by obtain x | x := x <;> exact ⟨rfl, rfl, rfl⟩
  have hx : ∀ x, standardFoot (e x).number ((e x).level h) ∈ (standingBase s m t hh).region.feet :=
    fun x => mem_feet_iff.2 ⟨e x, rfl⟩
  refine ⟨hh, fun x hx => (Finset.notMem_empty x hx).elim, fun x _ => ?_, fun x _ => ?_⟩
  · show (standingBase s m t hh).region.IsFreeOver (baseStand x).number ((baseStand x).level h) _
    rw [(he x).1, (he x).2.1, (he x).2.2]
    refine ⟨hx x, fun b v h1 h2 => ?_, fun b v h1 h2 ψ hψ c u hu h3 => ?_⟩
    · have h3 := abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt h2)
      show 0 < standardFoot _ _ b v 2 ∧ standardFoot _ _ b v 2 < h
      rw [standardFoot_apply_two]
      obtain x | x := x
      · simp only [e, Sum.map_inl, Stand.side, Stand.level] at h1 ⊢
        exact ⟨by linarith, by linarith⟩
      · simp only [e, Sum.map_inr, Stand.side, Stand.level] at h1 ⊢
        exact ⟨by linarith, by linarith⟩
    · obtain ⟨e', rfl⟩ := (mem_feet_iff (h := h)).1 hψ
      obtain ⟨h4, -⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hu 0).trans (by norm_num))
        ((PiLp.norm_apply_le v 0).trans_lt h2) (congrArg (fun p : Space => p 0) h3)
      have h5 := congrArg (fun p : Space => p 2) h3
      simp only [standardFoot_apply_two] at h5
      have h6 := abs_le.1 (abs_apply_le hu 2)
      have h7 := abs_lt.1 ((PiLp.norm_apply_le v 2).trans_lt h2)
      rw [Stand.eq_of_number_eq hh h4 (abs_le.2 ⟨by linarith, by linarith⟩)]
  · obtain x | x := x
    · have h1 := hf _ (hx (.inl x))
      rw [if_neg fun ⟨j, _, h3⟩ => by
        have h4 : (0 : ℝ) = h := (standardFoot_inj h3).2
        linarith] at h1
      exact ⟨_, w, hw, hL ▸ Region.isFan_of_runsStraight h1 hw⟩
    · have h1 := hf _ (hx (.inr x))
      rw [if_pos ⟨x, x.2, rfl⟩] at h1
      exact ⟨_, w, hw, hL ▸ Region.isFan_of_runsStraight h1 hw⟩

/-- **Every relative 2-handlebody whose framed link runs in fans is 2-equivalent to one that runs
singly over `M_{s,t}`.** -/
theorem HasFans.exists_isSingle (hf : HasFans ⟨standingBase s m t hh, L⟩ b w k) (hw : 0 < w)
    (hL : (L : Set (standingBase s m t hh).region.Front) = bandSet b) :
    ∃ (W : Handlebody s t) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → W.region.Front)
      (i : Fin s ⊕ Fin t → Fin n'),
      TwoEquivalent ⟨standingBase s m t hh, L⟩ W ∧ W.IsSingle b' i := by
  have key : ∀ S : Finset (Fin s ⊕ Fin t), ∃ W : Handlebody s t,
      TwoEquivalent ⟨standingBase s m t hh, L⟩ W ∧ W.RunsAloneOver S := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, .refl _, hf.runsAloneOver hw hL⟩
    | insert y S hy ih =>
      obtain ⟨W, h1, h2⟩ := ih
      obtain ⟨W', h3, h4⟩ := h2.exists_insert hy
      exact ⟨W', h1.trans _ _ _ h3, h4⟩
  obtain ⟨W, h1, h2⟩ := key Finset.univ
  obtain ⟨n', b', i, h3⟩ := h2.exists_isSingle
  exact ⟨W, n', b', i, h1, h3⟩

end Handlebody

end FurtherNotions.RelativeHandlebody

end
