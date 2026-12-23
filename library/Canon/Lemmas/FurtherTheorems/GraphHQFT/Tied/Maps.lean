/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Part

/-!
# Maps that extend over the coupons without arcs

A map off a coloured graph is homotopic, in a small neighbourhood of the coupons that carry no arcs,
to one that extends over them, since its target has no higher homotopy groups.  If the graph has two
parts, then such an extension restricts to extensions for both.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.IsPart.exists_extends`: extensions for two parts of a graph.
-/

open Set Topology
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The coupons without arcs have a neighbourhood whose closure misses a given closed set. -/
theorem RibbonGraph.exists_isOpen_lone {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) {Z : Set W.W}
    (hZ : IsClosed Z)
    (hd : ∀ c, Γ.IsLone c → Disjoint (Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) Z) :
    ∃ U, IsOpen U ∧ (∀ c, Γ.IsLone c → Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ U) ∧
      Disjoint (closure U) Z := by
  have hc : IsClosed (⋃ c ∈ {c | Γ.IsLone c}, Γ.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) :=
    ((toFinite _).isCompact_biUnion fun c _ =>
      Γ.isCompact_image (.inr c) isCompact_square square_subset).isClosed
  obtain ⟨U, hU, hcU, hUZ⟩ := normal_exists_closure_subset hc hZ.isOpen_compl
    (iUnion₂_subset fun c hc => (hd c hc).subset_compl_right)
  exact ⟨U, hU, fun c hc => (subset_biUnion_of_mem (show c ∈ {c | Γ.IsLone c} from hc)).trans hcU,
    disjoint_left.2 fun w hw => hUZ hw⟩

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace GGraph

section Extension

variable {G : Type w'} [Group G] (T : PointedEilenbergMacLaneOne G X x)

/-- The base points and the parallel copies of the strata are finite. -/
theorem finite_fixed (P : GGraph X x) : P.fixed.Finite :=
  (((finite_boundaryPoints _).union P.finite_points).preimage Subtype.val_injective.injOn).union
    (finite_range _)

/-- A map off the reduced graph that agrees with one off the graph up to a homotopy near the coupons
without arcs is in the class. -/
theorem exists_rep_eq {P : GGraph X x} (g : P.mapClass.Rep) {g' : C(↥P.graph.dropLone.supportᶜ, X)}
    (K : g.1.1.HomotopicRel (g'.comp P.graph.offTied) P.fixed) :
    ∃ f : (P.tied T).mapClass.Rep, f.1.1 = g' := by
  obtain ⟨K⟩ := K
  have hA : ∀ w : ↥P.graph.supportᶜ, (w : P.space.W) ∈ boundaryPoints P.space ∪ P.tiedPoints →
      w ∈ P.fixed := fun w hw => .inl (hw.imp_right And.left)
  refine ⟨⟨⟨g', fun w hw => ?_⟩, (P.bijective_comap_offTied T).1 ?_⟩, rfl⟩
  · let v : ↥P.graph.supportᶜ := ⟨w.1, P.notMem_of_tiedPoints hw⟩
    exact (K.fst_eq_snd (hA v hw)).symm.trans (g.1.2 v (hw.imp_right And.left))
  · refine Eq.trans ?_ ((congrArg (HQFT.BasedMap.HomotopyClass.comap (.id _) fun _ h =>
      h.imp_right And.left) g.2).trans (P.comap_tiedClass T).symm)
    exact Quotient.sound ⟨K.symm.toHomotopy, fun t w hw => K.symm.eq_fst t (hA w hw)⟩

end Extension

namespace IsPart

variable {P P' Q : GGraph X x} {g : P.mapClass.Rep} {g' : P'.mapClass.Rep} {h : Q.mapClass.Rep}
  {j : P.space.W → Q.space.W} {j' : P'.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {arc' : Fin P'.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {coupon' : Fin P'.graph.coupons → Fin Q.graph.coupons}

section Part

variable (F : IsPart g h j arc coupon)

include F

/-- Coupons without arcs are carried off the reduced graph. -/
theorem mem_of_notMem {w : P.space.W} (hw : w ∉ P.graph.dropLone.support)
    (hs : w ∈ P.graph.support) : ∃ c, Q.graph.IsLone c ∧
      j w ∈ Q.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) := by
  rw [P.graph.support_eq_dropLone] at hs
  obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 (hs.resolve_left hw)
  exact ⟨coupon c, F.isLone_iff.2 hc, p, hp, F.2.1 c ⟨hp.1, hp.2.1, by rw [hp.2.2]; norm_num⟩⟩

/-- **Extensions over the coupons without arcs restrict to parts.** -/
theorem exists_tied (hj : Continuous j)
    (hL : ∀ w ∉ P.graph.support, j w ∈ Q.graph.support → j w ∈ Q.graph.dropLone.support)
    {U : Set Q.space.W} (hU : Disjoint (closure U) Q.graph.dropLone.support)
    (hΓ : ∀ c, Q.graph.IsLone c → Q.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ U)
    {h' : C(↥Q.graph.dropLone.supportᶜ, X)}
    (H : h.1.1.HomotopyRel (h'.comp Q.graph.offTied) {w | ↑w ∉ U}) :
    ∃ g' : C(↥P.graph.dropLone.supportᶜ, X),
      g.1.1.HomotopicRel (g'.comp P.graph.offTied) {w | j w ∉ U} ∧
      ∀ (w : ↥P.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
        (w' : Q.space.W) = j w → h' w' = g' w := by
  have hP : ∀ w ∉ P.graph.dropLone.support, j w ∉ U → w ∉ P.graph.support := fun w hw hU hs => by
    obtain ⟨c, hc, h⟩ := F.mem_of_notMem hw hs
    exact hU (hΓ c hc h)
  have hQ : ∀ v ∉ Q.graph.dropLone.support, v ∉ U → v ∉ Q.graph.support := fun v hv hU hs => by
    rw [Q.graph.support_eq_dropLone] at hs
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 (hs.resolve_left hv)
    exact hU (hΓ c hc h)
  have hh : ∀ (v : ↥Q.graph.supportᶜ), (v : Q.space.W) ∉ U → h' (Q.graph.offTied v) = h.1.1 v :=
    fun v hv => (H.fst_eq_snd hv).symm
  let S : Bool → Set ↥P.graph.dropLone.supportᶜ
    | true => {w | j w ∉ Q.graph.dropLone.support}
    | false => {w | j w ∉ closure U}
  let f : ∀ b, C(S b, X)
    | true => h'.comp ⟨fun w => ⟨j w, w.2⟩, by fun_prop⟩
    | false => g.1.1.comp ⟨fun w => ⟨w, hP w w.1.2 fun h => w.2 (subset_closure h)⟩, by fun_prop⟩
  have key : ∀ w (h₁ : w ∈ S true) (h₀ : w ∈ S false), f true ⟨w, h₁⟩ = f false ⟨w, h₀⟩ :=
    fun w h₁ h₀ => by
      have hU' : j w ∉ U := fun h => h₀ (subset_closure h)
      exact (hh ⟨j w, hQ _ h₁ hU'⟩ hU').trans (F.2.2.2 ⟨w, _⟩ _ rfl)
  let g' : C(↥P.graph.dropLone.supportᶜ, X) := .liftCover S f (by
    rintro (_ | _) (_ | _) w hw hw'
    exacts [rfl, (key w hw' hw).symm, key w hw hw', rfl]) fun w => by
      by_cases hw : j w ∈ Q.graph.dropLone.support
      · exact ⟨false, (isClosed_closure.preimage
          (hj.comp continuous_subtype_val)).isOpen_compl.mem_nhds fun h => disjoint_left.1 hU h hw⟩
      · exact ⟨true, (Q.graph.dropLone.isClosed_support.preimage
          (hj.comp continuous_subtype_val)).isOpen_compl.mem_nhds hw⟩
  have hg' : ∀ b w (hw : w ∈ S b), g' w = f b ⟨w, hw⟩ := fun b w hw =>
    ContinuousMap.liftCover_coe ⟨w, hw⟩
  let S' : Bool → Set (I × ↥P.graph.supportᶜ)
    | true => {a | j a.2 ∉ Q.graph.support}
    | false => {a | j a.2 ∉ closure U}
  let f' : ∀ b, C(S' b, X)
    | true => ⟨fun a => H (a.1.1, ⟨j a.1.2, a.2⟩), by fun_prop⟩
    | false => ⟨fun a => g.1.1 a.1.2, by fun_prop⟩
  have key' : ∀ a (h₁ : a ∈ S' true) (h₀ : a ∈ S' false), f' true ⟨a, h₁⟩ = f' false ⟨a, h₀⟩ :=
    fun a h₁ h₀ => (H.eq_fst a.1 fun h => h₀ (subset_closure h)).trans (F.2.2.2 a.2 _ rfl)
  let K : C(I × ↥P.graph.supportᶜ, X) := .liftCover S' f' (by
    rintro (_ | _) (_ | _) a ha ha'
    exacts [rfl, (key' a ha' ha).symm, key' a ha ha', rfl]) fun a => by
      by_cases ha : j a.2 ∈ Q.graph.support
      · refine ⟨false, (isClosed_closure.preimage (hj.comp (continuous_subtype_val.comp
          continuous_snd))).isOpen_compl.mem_nhds fun h => disjoint_left.1 hU h (hL _ a.2.2 ha)⟩
      · exact ⟨true, (Q.graph.isClosed_support.preimage (hj.comp (continuous_subtype_val.comp
          continuous_snd))).isOpen_compl.mem_nhds ha⟩
  have hK : ∀ b a (ha : a ∈ S' b), K a = f' b ⟨a, ha⟩ := fun b a ha =>
    ContinuousMap.liftCover_coe ⟨a, ha⟩
  have hm : ∀ (w : ↥P.graph.supportᶜ), j w ∈ Q.graph.support → j w ∉ closure U := fun w hw h =>
    disjoint_left.1 hU h (hL _ w.2 hw)
  refine ⟨g', ⟨⟨K, fun w => ?_, fun w => ?_⟩, fun t w hw => ?_⟩, fun w w' hw => ?_⟩
  · by_cases hw : j w ∈ Q.graph.support
    · exact hK false (0, w) (hm w hw)
    · exact (hK true (0, w) hw).trans ((H.apply_zero _).trans (F.2.2.2 w _ rfl))
  · by_cases hw : j w ∈ Q.graph.support
    · exact (hK false (1, w) (hm w hw)).trans (hg' false (P.graph.offTied w) (hm w hw)).symm
    · exact (hK true (1, w) hw).trans ((H.apply_one _).trans (hg' true (P.graph.offTied w)
        fun h => hw (Q.graph.support_dropLone_subset h)).symm)
  · by_cases hw' : j w ∈ Q.graph.support
    · exact hK false (t, w) (hm w hw')
    · exact (hK true (t, w) hw').trans ((H.eq_fst t hw).trans (F.2.2.2 w _ rfl))
  · have h₁ : j w ∉ Q.graph.dropLone.support := hw ▸ w'.2
    exact (congrArg h' (Subtype.ext hw)).trans (hg' true w h₁).symm

end Part

/-- A point off one of two parts is on no coupon without arcs of the whole graph. -/
theorem mem_dropLone_of_mem (F : IsPart g h j arc coupon) (F' : IsPart g' h j' arc' coupon')
    (hj : Function.Injective j) (hd : Disjoint (j' '' (𝓡∂ (2 + 1)).interior P'.space.W) (range j))
    (hc : ∀ c, Q.graph.IsLone c → c ∈ range coupon ∨ c ∈ range coupon') (w : P.space.W)
    (hw : w ∉ P.graph.support) (hQ : j w ∈ Q.graph.support) : j w ∈ Q.graph.dropLone.support := by
  rw [Q.graph.support_eq_dropLone] at hQ
  refine hQ.resolve_right fun hQ => ?_
  obtain ⟨c, hl, p, hp, e⟩ := mem_iUnion₂.1 hQ
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c hl
  · exact hw (hj ((F.2.1 c (RibbonGraph.square_subset hp)).symm.trans e) ▸
      .inl (mem_iUnion.2 ⟨c, p, hp, rfl⟩))
  · refine disjoint_left.1 hd ⟨_, ?_, (F'.2.1 c (RibbonGraph.square_subset hp)).symm.trans e⟩
      ⟨w, rfl⟩
    rw [← ModelWithCorners.compl_boundary]
    exact disjoint_left.1 (P'.graph.disjoint_coupon_boundary c) ⟨p, hp, rfl⟩

/-- **Extensions over the coupons without arcs** for two parts of a graph. -/
theorem exists_extends {G : Type w'} [Group G] (T : PointedEilenbergMacLaneOne G X x)
    (F : IsPart g h j arc coupon) (F' : IsPart g' h j' arc' coupon') (hj : IsClosedEmbedding j)
    (hj' : IsClosedEmbedding j') (hd : Disjoint (j '' (𝓡∂ (2 + 1)).interior P.space.W) (range j'))
    (hd' : Disjoint (j' '' (𝓡∂ (2 + 1)).interior P'.space.W) (range j))
    (hc : ∀ c, Q.graph.IsLone c → c ∈ range coupon ∨ c ∈ range coupon') :
    ∃ (h₁ : (Q.tied T).mapClass.Rep) (g₁ : (P.tied T).mapClass.Rep)
      (g₁' : (P'.tied T).mapClass.Rep), Extends h h₁ ∧ Extends g g₁ ∧ Extends g' g₁' ∧
      (∀ (w : ↥P.graph.dropLone.supportᶜ) (v : ↥Q.graph.dropLone.supportᶜ),
        (v : Q.space.W) = j w → h₁.1.1 v = g₁.1.1 w) ∧
      (∀ (w : ↥P'.graph.dropLone.supportᶜ) (v : ↥Q.graph.dropLone.supportᶜ),
        (v : Q.space.W) = j' w → h₁.1.1 v = g₁'.1.1 w) ∧
      ∀ (w : ↥P.graph.supportᶜ) (w' : ↥P'.graph.supportᶜ), j w = j' w' →
        g.1.1 w = g'.1.1 w' → g₁.1.1 (P.graph.offTied w) = g₁'.1.1 (P'.graph.offTied w') := by
  have hL := F.mem_dropLone_of_mem F' hj.injective hd' hc
  have hL' := F'.mem_dropLone_of_mem F hj'.injective hd fun c h => (hc c h).symm
  let Z := Subtype.val '' Q.fixed ∪
    (j '' (Subtype.val '' P.fixed) ∪ j' '' (Subtype.val '' P'.fixed))
  have hZ : Z.Finite := (Q.finite_fixed.image _).union
    (((P.finite_fixed.image _).image _).union ((P'.finite_fixed.image _).image _))
  have hdZ : ∀ c, Q.graph.IsLone c →
      Disjoint (Q.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0})) Z := fun c hc => by
    have hs : Q.graph.coupon c '' (Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0}) ⊆ Q.graph.support := fun w h =>
      .inl (mem_iUnion.2 ⟨c, h⟩)
    have hl := disjoint_left.1 (Q.graph.disjoint_dropLone hc)
    refine disjoint_left.2 fun y hy => ?_
    rintro (⟨w, -, rfl⟩ | ⟨_, ⟨w, -, rfl⟩, rfl⟩ | ⟨_, ⟨w, -, rfl⟩, rfl⟩)
    exacts [w.2 (hs hy), hl hy (hL w w.2 (hs hy)), hl hy (hL' w w.2 (hs hy))]
  obtain ⟨U, hU, hΓ, hUZ⟩ := Q.graph.exists_isOpen_lone
    (Q.graph.dropLone.isClosed_support.union hZ.isClosed) fun c hc =>
      (Q.graph.disjoint_dropLone hc).union_right (hdZ c hc)
  obtain ⟨hUQ, hUZ⟩ := disjoint_union_right.1 hUZ
  obtain ⟨h₁, ⟨H⟩⟩ := Q.graph.exists_extension_dropLone
    (fun y => (T.isEilenbergMacLaneOne.2 y).2 2 le_rfl) hU.isClosed_compl
    (fun c hc => disjoint_compl_right_iff_subset.2 (hΓ c hc)) h.1.1
  obtain ⟨g₁, ⟨K⟩, hm⟩ := F.exists_tied hj.continuous hL hUQ hΓ H
  obtain ⟨g₁', ⟨K'⟩, hm'⟩ := F'.exists_tied hj'.continuous hL' hUQ hΓ H
  have hZU := fun y (hy : y ∈ Z) (hu : y ∈ U) => disjoint_left.1 hUZ (subset_closure hu) hy
  have H₁ : h.1.1.HomotopicRel (h₁.comp Q.graph.offTied) Q.fixed :=
    ⟨H.toHomotopy, fun t w hw => H.prop t w (hZU _ (.inl ⟨w, hw, rfl⟩))⟩
  have K₁ : g.1.1.HomotopicRel (g₁.comp P.graph.offTied) P.fixed :=
    ⟨K.toHomotopy, fun t w hw => K.prop t w (hZU _ (.inr (.inl ⟨_, ⟨w, hw, rfl⟩, rfl⟩)))⟩
  have K₁' : g'.1.1.HomotopicRel (g₁'.comp P'.graph.offTied) P'.fixed :=
    ⟨K'.toHomotopy, fun t w hw => K'.prop t w (hZU _ (.inr (.inr ⟨_, ⟨w, hw, rfl⟩, rfl⟩)))⟩
  obtain ⟨h₁, rfl⟩ := exists_rep_eq T h H₁
  obtain ⟨g₁, rfl⟩ := exists_rep_eq T g K₁
  obtain ⟨g₁', rfl⟩ := exists_rep_eq T g' K₁'
  refine ⟨h₁, g₁, g₁', H₁, K₁, K₁', hm, hm', fun w w' e hw => ?_⟩
  by_cases hu : j w ∈ U
  · have hn : j w ∉ Q.graph.dropLone.support := disjoint_left.1 hUQ (subset_closure hu)
    exact (hm _ ⟨_, hn⟩ rfl).symm.trans (hm' _ ⟨_, hn⟩ e)
  · exact (K.fst_eq_snd hu).symm.trans (hw.trans (K'.fst_eq_snd fun h => hu (e ▸ h)))

end IsPart

end GGraph

end FurtherTheory.GraphHQFT
