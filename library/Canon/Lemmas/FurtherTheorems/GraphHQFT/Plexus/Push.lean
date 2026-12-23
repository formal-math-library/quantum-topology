/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Bend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Support
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Homotopies pushed off the coupons

A coupon without the ways from its middle to its arcs does not matter for homotopy classes of
paths: two paths off a ribbon graph that are homotopic off its arcs and these ways are homotopic off
the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.spine`: the arcs and the ways in the coupons.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_homotopy_of_spine`: the homotopy off the graph.
-/

open Set Filter Topology RibbonGraphB CategoryTheory
open scoped unitInterval
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FurtherTheorems.GraphHQFT (ThickChart nonempty_thickChart within_empty)
open FurtherTheorems.GraphHQFT.Slide

noncomputable section

/-- **Pushing homotopies off a set.**  A set `K` is pushed off from the outside of a smaller set
`K'`.  Then paths outside `K` which are homotopic outside `K'` are homotopic outside `K`. -/
theorem Path.exists_homotopy_of_push {X : Type*} [TopologicalSpace X] {K K' : Set X} (hK : K' ⊆ K)
    {F : I → X → X} (hF : ∀ t, ∀ x ∉ K', ContinuousAt (fun y : I × X => F y.1 y.2) (t, x))
    (h₀ : ∀ x, F 0 x = x) (h : ∀ t, ∀ x ∉ K, F t x ∉ K) (h₁ : ∀ x ∉ K', F 1 x ∉ K) {x y : X}
    {p q : Path x y} (hp : ∀ t, p t ∉ K) (hq : ∀ t, q t ∉ K)
    (hpq : ∃ H : p.Homotopy q, ∀ z, H z ∉ K') : ∃ H : p.Homotopy q, ∀ z, H z ∉ K := by
  let f : C(↥Kᶜ, ↥K'ᶜ) := ⟨_, continuous_inclusion (compl_subset_compl.2 hK)⟩
  have hg : Continuous fun x : ↥K'ᶜ => F 1 x.1 := continuous_iff_continuousAt.2 fun x =>
    (hF 1 x.1 x.2).comp (f := fun x : ↥K'ᶜ => ((1 : I), x.1)) (by fun_prop)
  have hH : Continuous fun y : I × ↥Kᶜ => F y.1 y.2.1 := continuous_iff_continuousAt.2 fun y =>
    (hF y.1 y.2.1 fun h => y.2.2 (hK h)).comp (f := fun y : I × ↥Kᶜ => (y.1, y.2.1))
      (by fun_prop)
  let g : C(↥K'ᶜ, ↥Kᶜ) := ⟨fun x => ⟨F 1 x.1, h₁ x.1 x.2⟩, hg.subtype_mk _⟩
  have G : ContinuousMap.Homotopy (ContinuousMap.id ↥Kᶜ) (g.comp f) :=
    { toFun := fun y => ⟨F y.1 y.2.1, h _ _ y.2.2⟩
      continuous_toFun := hH.subtype_mk _
      map_zero_left := fun x => Subtype.ext (h₀ x.1)
      map_one_left := fun x => rfl }
  have hiso : 𝟭 (FundamentalGroupoid ↥Kᶜ) ≅
      FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g := by
    simpa only [FundamentalGroupoid.map_id, FundamentalGroupoid.map_comp]
      using asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso G)
  have := Functor.Faithful.of_iso hiso
  have := Functor.Faithful.of_comp (FundamentalGroupoid.map f) (FundamentalGroupoid.map g)
  obtain ⟨H, hH⟩ := hpq
  have h' : (p.subtypeMk (s := Kᶜ) hp).Homotopic (q.subtypeMk (s := Kᶜ) hq) := by
    rw [← FundamentalGroupoid.fromPath_eq_iff_homotopic]
    refine (FundamentalGroupoid.map f).map_injective
      ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 ⟨?_⟩)
    exact { toFun := fun z => ⟨H z, hH z⟩
            continuous_toFun := H.continuous.subtype_mk _
            map_zero_left := fun t => Subtype.ext (H.apply_zero t)
            map_one_left := fun t => Subtype.ext (H.apply_one t)
            prop' := fun s t ht => Subtype.ext (H.eq_fst s ht) }
  obtain ⟨H'⟩ := h'
  exact ⟨(H'.map ⟨_, continuous_subtype_val⟩).cast rfl rfl, fun z => (H' z).2⟩

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The arcs, and a figure at height `0` in the box of every coupon. -/
def drawn (L : Fin Γ.coupons → Set (ℝ × ℝ)) : Set W.W :=
  (⋃ c, Γ.coupon' c '' (L c ×ˢ {0})) ∪ Γ.middles

variable {Γ}

theorem mem_box_of_size_le {q : ℝ × ℝ} (h : size q ≤ 1) :
    (q.1, q.2, (0 : ℝ)) ∈ box := by
  obtain ⟨h₁, h₂⟩ := size_le_iff.1 h
  rw [abs_le] at h₁ h₂
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩

/-- **Near a coupon** its figure and the lines are there. -/
theorem coupon'_mem_drawn_iff {L : Fin Γ.coupons → Set (ℝ × ℝ)} (hL : ∀ c, ∀ q ∈ L c, size q ≤ 1)
    {c : Fin Γ.coupons} {C : ThickChart ∅ (Γ.coupon c)} {x : (ℝ × ℝ) × ℝ}
    (hx : (x.1.1, x.1.2, x.2) ∈ C.dom) (hc : ∀ c' ≠ c, Γ.coupon' c x ∉ Γ.coupon c' '' box)
    (hm : Γ.coupon' c x ∈ Γ.middles ↔ x ∈ lines (Γ.ports c) ×ˢ {0}) :
    Γ.coupon' c x ∈ Γ.drawn L ↔ x ∈ (L c ∪ lines (Γ.ports c)) ×ˢ {0} := by
  have hinj : InjOn (Γ.coupon c) C.dom := by
    simpa [within_empty] using C.injOn
  rw [union_prod, drawn, mem_union, mem_union, hm]
  refine or_congr_left ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨c, mem_image_of_mem _ h⟩⟩
  obtain ⟨c', y, hy, e⟩ := mem_iUnion.1 h
  obtain ⟨⟨q, u⟩, z⟩ := y
  obtain ⟨hy, rfl : z = 0⟩ := hy
  have hb := mem_box_of_size_le (hL c' _ hy)
  by_cases h' : c' = c
  · subst h'
    have := hinj (C.box_subset hb) hx e
    rw [Prod.ext_iff, Prod.ext_iff] at this
    obtain ⟨⟨a, b⟩, w⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨hy, rfl⟩
  · exact (hc c' h' ⟨_, hb, e⟩).elim

/-- **The sectors of one coupon** do not matter for homotopies. -/
theorem exists_homotopy_of_update {L : Fin Γ.coupons → Set (ℝ × ℝ)}
    (hL : ∀ c, ∀ q ∈ L c, size q ≤ 1) {c : Fin Γ.coupons} (hc : L c = {q | size q ≤ 1}) {x y : W.W}
    {p q : Path x y} (hp : ∀ t, p t ∉ Γ.drawn L) (hq : ∀ t, q t ∉ Γ.drawn L)
    (h : ∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.drawn (Function.update L c (ways (Γ.ports c)))) :
    ∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.drawn L := by
  classical
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  obtain ⟨ε, hε, hcol⟩ := Γ.exists_collar c C
  have hr := Γ.ports_mem c
  have hε' := Ioc_subset_Icc_self hε
  have hL' : ∀ c', ∀ q ∈ Function.update L c (ways (Γ.ports c)) c', size q ≤ 1 := fun c' q hq => by
    by_cases h : c' = c
    · subst h
      rw [Function.update_self] at hq
      exact size_le_of_mem_ways hr hq
    · rw [Function.update_of_ne h] at hq
      exact hL c' q hq
  -- the coordinates
  let D : Set ((ℝ × ℝ) × ℝ) := {x | (x.1.1, x.1.2, x.2) ∈ C.dom}
  let i (x : W.W) : (ℝ × ℝ) × ℝ := (((C.inv x).1, (C.inv x).2.1), (C.inv x).2.2)
  have hD : IsOpen D := C.isOpen_dom.preimage (by fun_prop)
  have hi : ∀ x ∈ D, i (Γ.coupon' c x) = x := fun x hx => by
    simp only [i, coupon', C.inv_apply _ ⟨hx, by simp [within_empty]⟩]
  have hDi : Γ.coupon' c '' D = Γ.coupon c '' (C.dom ∩ FurtherTheory.GraphHQFT.within ∅) := by
    rw [within_empty, inter_univ]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨((y.1, y.2.1), y.2.2), hy, rfl⟩
  have hcont : ContinuousOn (Γ.coupon' c) D := by
    have := C.continuousOn
    rw [within_empty, inter_univ] at this
    exact this.comp (f := fun x : (ℝ × ℝ) × ℝ => (x.1.1, x.1.2, x.2)) (by fun_prop) fun x hx => hx
  have hcoll : collar ε ⊆ D := fun x hx => (hcol x hx).1
  have hclosed : IsClosed (Γ.coupon' c '' collar ε) :=
    ((isCompact_collar ε).image_of_continuousOn (hcont.mono hcoll)).isClosed
  have hfig : ∀ x ∈ collar ε, Γ.coupon' c x ∈ Γ.drawn L ↔ x ∈ figure (Γ.ports c) := fun x hx => by
    rw [coupon'_mem_drawn_iff hL (hcol x hx).1 (hcol x hx).2.1 (hcol x hx).2.2, hc, figure]
  have hfig' : ∀ x ∈ collar ε, Γ.coupon' c x ∈ Γ.drawn (Function.update L c (ways (Γ.ports c))) ↔
      x ∈ (ways (Γ.ports c) ∪ lines (Γ.ports c)) ×ˢ {0} := fun x hx => by
    rw [coupon'_mem_drawn_iff hL' (hcol x hx).1 (hcol x hx).2.1 (hcol x hx).2.2,
      Function.update_self]
  -- the push
  let F (t : I) (x : W.W) : W.W :=
    if x ∈ Γ.coupon' c '' collar ε then Γ.coupon' c (bentSlide (Γ.ports c) ε t (i x)) else x
  have hF : ∀ t, ∀ x ∈ D, F t (Γ.coupon' c x) = Γ.coupon' c (bentSlide (Γ.ports c) ε t x) :=
    fun t x hx => by
      by_cases h : Γ.coupon' c x ∈ Γ.coupon' c '' collar ε
      · rw [show F t (Γ.coupon' c x) = _ from if_pos h, hi x hx]
      · rw [show F t (Γ.coupon' c x) = _ from if_neg h,
          bentSlide_of_notMem hε' hr t.2 fun h' => h (mem_image_of_mem _ h')]
  have hF' : ∀ t, ∀ x ∉ Γ.coupon' c '' collar ε, F t x = x := fun t x hx => if_neg hx
  have hslide : ∀ (t : I), ∀ x ∈ D, bentSlide (Γ.ports c) ε t x ∈ D := fun t x hx => by
    by_cases h : x ∈ collar ε
    · exact hcoll (bentSlide_mem hε' hr t.2 h)
    · rwa [bentSlide_of_notMem hε' hr t.2 h]
  refine Path.exists_homotopy_of_push ?_ (F := F) ?_ ?_ ?_ ?_ hp hq h
  · refine union_subset_union_left _ (iUnion_mono fun c' => image_mono (prod_mono_left ?_))
    by_cases h : c' = c
    · subst h
      rw [Function.update_self, hc]
      exact fun q hq => size_le_of_mem_ways hr hq
    · rw [Function.update_of_ne h]
  · intro t x hx
    by_cases hxD : x ∈ Γ.coupon' c '' D
    · have hopen : IsOpen (Γ.coupon' c '' D) := hDi ▸ C.isOpen_image
      obtain ⟨y, hy, rfl⟩ := hxD
      have hy' : y ≠ (mid, 0) := by
        rintro rfl
        refine hx ((hfig' _ ⟨?_, by simp⟩).2 ⟨Or.inl mid_mem_ways, rfl⟩)
        simpa [size] using (by linarith [hε.1] : 0 ≤ 1 + ε)
      have hiy : ContinuousAt i (Γ.coupon' c y) := by
        have := (hDi ▸ C.continuousOn_inv).continuousAt (hopen.mem_nhds (mem_image_of_mem _ hy))
        fun_prop
      have h₁ : ContinuousAt (fun z : I × W.W => bentSlide (Γ.ports c) ε z.1 (i z.2))
          (t, Γ.coupon' c y) := by
        refine ContinuousAt.comp (g := fun y : ℝ × (ℝ × ℝ) × ℝ => bentSlide (Γ.ports c) ε y.1 y.2)
          (f := fun z : I × W.W => ((z.1 : ℝ), i z.2)) ?_ ?_
        · dsimp only
          rw [hi y hy]
          exact continuousAt_bentSlide hε.1.le hr t hy'
        · exact (by fun_prop : ContinuousAt (fun z : I × W.W => (z.1 : ℝ)) _).prodMk hiy.snd''
      have h₂ : ContinuousAt (Γ.coupon' c) (bentSlide (Γ.ports c) ε t (i (Γ.coupon' c y))) := by
        rw [hi y hy]
        exact hcont.continuousAt (hD.mem_nhds (hslide t y hy))
      refine (ContinuousAt.comp (f := fun z : I × W.W => bentSlide (Γ.ports c) ε z.1 (i z.2))
        (x := (t, Γ.coupon' c y)) (g := Γ.coupon' c) h₂ h₁).congr ?_
      filter_upwards [prod_mem_nhds univ_mem (hopen.mem_nhds (mem_image_of_mem _ hy))]
      rintro ⟨t', _⟩ ⟨-, y', hy', rfl⟩
      rw [hF t' y' hy', Function.comp_apply, hi y' hy']
    · refine continuousAt_snd.congr ?_
      filter_upwards [prod_mem_nhds univ_mem (hclosed.isOpen_compl.mem_nhds
        fun h => hxD (image_mono hcoll h))] with z hz
      exact (hF' z.1 z.2 hz.2).symm
  · intro x
    by_cases hx : x ∈ Γ.coupon' c '' collar ε
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [hF 0 y (hcoll hy)]
      exact congrArg _ bentSlide_zero
    · exact hF' 0 x hx
  · intro t x hx
    by_cases hx' : x ∈ Γ.coupon' c '' collar ε
    · obtain ⟨y, hy, rfl⟩ := hx'
      rw [hF t y (hcoll hy), hfig _ (bentSlide_mem hε' hr t.2 hy)]
      exact bentSlide_notMem hε' hr t.2 (mt (hfig y hy).2 hx)
    · rwa [hF' t x hx']
  · intro x hx
    by_cases hx' : x ∈ Γ.coupon' c '' collar ε
    · obtain ⟨y, hy, rfl⟩ := hx'
      rw [hF 1 y (hcoll hy), hfig _ (bentSlide_mem hε' hr (1 : I).2 hy)]
      exact bentSlide_one_notMem hε hr (mt (hfig' y hy).2 hx)
    · rw [hF' 1 x hx']
      rintro (hd | hd)
      · obtain ⟨c', hd⟩ := mem_iUnion.1 hd
        by_cases hcc : c' = c
        · subst hcc
          refine hx' (image_mono ?_ hd)
          rintro ⟨q, z⟩ ⟨hq, rfl : z = 0⟩
          exact ⟨(hL _ _ hq).trans (by linarith [hε.1]), by simp⟩
        · exact hx (Or.inl (mem_iUnion.2 ⟨c', by rwa [Function.update_of_ne hcc]⟩))
      · exact hx (Or.inr hd)

variable (Γ) in
/-- **The spine** of a ribbon graph: its arcs and the ways from the middles of the coupons to the
arcs. -/
def spine : Set W.W :=
  Γ.drawn fun c => ways (Γ.ports c)

variable (Γ) in
/-- The square of a coupon. -/
theorem image_square (c : Fin Γ.coupons) : Γ.coupon' c '' ({q | size q ≤ 1} ×ˢ {0}) =
    Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  ext w
  constructor
  · rintro ⟨⟨q, z⟩, ⟨hq, hz⟩, rfl⟩
    have := mem_box_of_size_le hq
    exact ⟨(q.1, q.2, z), ⟨this.1, this.2.1, hz⟩, rfl⟩
  · rintro ⟨⟨s, t, z⟩, ⟨hs, ht, hz⟩, rfl⟩
    refine ⟨((s, t), z), ⟨size_le_iff.2 ⟨abs_le.2 ?_, abs_le.2 ?_⟩, hz⟩, rfl⟩
    · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem support_eq_drawn : Γ.support = Γ.drawn fun _ => {q | size q ≤ 1} :=
  congrArg (· ∪ _) (iUnion_congr fun c => (Γ.image_square c).symm)

theorem spine_subset_support : Γ.spine ⊆ Γ.support := by
  rw [support_eq_drawn]
  exact union_subset_union_left _ (iUnion_mono fun c => image_mono (prod_mono_left fun q hq =>
    size_le_of_mem_ways (Γ.ports_mem c) hq))

/-- **Only the spine matters for homotopies**: paths off a ribbon graph that are homotopic off its
spine are homotopic off the graph. -/
theorem exists_homotopy_of_spine {x y : W.W} {p q : Path x y} (hp : ∀ t, p t ∉ Γ.support)
    (hq : ∀ t, q t ∉ Γ.support) (h : ∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.spine) :
    ∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.support := by
  classical
  rw [support_eq_drawn] at hp hq ⊢
  let L (A : Finset (Fin Γ.coupons)) (c : Fin Γ.coupons) : Set (ℝ × ℝ) :=
    if c ∈ A then ways (Γ.ports c) else {q | size q ≤ 1}
  have hL : ∀ A c, ∀ q ∈ L A c, size q ≤ 1 := fun A c q hq => by
    by_cases h : c ∈ A
    · rw [show L A c = _ from if_pos h] at hq
      exact size_le_of_mem_ways (Γ.ports_mem c) hq
    · rwa [show L A c = _ from if_neg h] at hq
  have hsub : ∀ A, Γ.drawn (L A) ⊆ Γ.drawn fun _ => {q | size q ≤ 1} := fun A =>
    union_subset_union_left _ (iUnion_mono fun c => image_mono (prod_mono_left (hL A c)))
  have key : ∀ A, (∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.drawn (L A)) →
      ∃ H : p.Homotopy q, ∀ z, H z ∉ Γ.drawn fun _ => {q | size q ≤ 1} := fun A => by
    induction A using Finset.induction_on with
    | empty => simp [L]
    | insert c A hc ih =>
      refine fun h => ih (exists_homotopy_of_update (hL A) (if_neg hc)
        (fun t ht => hp t (hsub A ht)) (fun t ht => hq t (hsub A ht)) ?_)
      convert h using 6
      ext c' : 1
      by_cases h : c' = c
      · subst h
        simp [L]
      · simp [L, h]
  refine key Finset.univ ?_
  rwa [show L Finset.univ = _ from funext fun c => if_pos (Finset.mem_univ c)]

end FurtherTheory.GraphHQFT.RibbonGraph
