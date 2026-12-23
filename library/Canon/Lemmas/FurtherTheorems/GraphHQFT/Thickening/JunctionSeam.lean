/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.JunctionBox
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Passage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Graph

/-!
# Boxes of a composite that are cut straight

The ribbon graph of a composite of coloured cobordisms has boxes that the surface between both parts
cuts straight, in the middles of the inserted coupons.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.Trim`: these boxes.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Composite.nonempty_trim`: there are such boxes.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT (unitTile inward isPiece_left isPiece_right)
open FurtherTheorems.GraphHQFT.Thickening
open FieldTheoryResults.SurgeryHQFT (portPlace)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ}

/-- A thick arc meets an end of the boundary only where it ends in a marked point. -/
theorem ColouredSurface.EndIso.exists_tip_of_mem_range {P : ColouredXGraph S φ} {o : Bool}
    (s : M.EndIso P o) {r : Fin P.graph.arcs} {p : ℝ × ℝ × ℝ} (hp : p ∈ FieldTheoryResults.SurgeryHQFT.box)
    (h : P.graph.arc r p ∈ range s.toFun) : ∃ a, (s.tip a).1 = r ∧ p.2.1 = level (s.tip a).2 := by
  obtain ⟨e, he, hpe⟩ := RibbonGraph.level_of_mem_boundary hp
    (by obtain ⟨m, hm⟩ := h; exact hm ▸ s.mem_boundary m)
  let f : ℝ × ℝ → P.space.W := fun q => P.graph.arc r (q.1, level e, q.2)
  have hc : IsPreconnected (f '' unitTile) := (isPreconnected_Icc.prod isPreconnected_Icc).image _
    ((P.graph.continuousOn_thick (.inl r)).comp (by fun_prop) fun q hq =>
      ⟨hq.1, RibbonGraph.level_mem e, hq.2⟩)
  have hf : f '' unitTile ⊆ range P.space.incl₀ ∪ range P.space.incl₁ := by
    rw [P.space.range_union]
    rintro _ ⟨q, hq, rfl⟩
    exact P.graph.end_mem_boundary he hq.1 hq.2
  have hp' : P.graph.arc r p ∈ f '' unitTile :=
    ⟨(p.1, p.2.2), ⟨hp.1, hp.2.2⟩, by simp only [f, ← hpe]⟩
  have hs := isPreconnected_iff_subset_of_disjoint_closed.1 hc _ _
    P.space.isClosedEmbedding₀.isClosed_range P.space.isClosedEmbedding₁.isClosed_range hf
    (by rw [P.space.disjoint_range.inter_eq, inter_empty])
  have hm : f (1 / 2, 0) ∈ f '' unitTile := ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩
  have h' : f (1 / 2, 0) ∈ range s.toFun := by
    rw [s.range_toFun] at h ⊢
    cases o
    · exact hs.elim (fun hs => hs hm) fun hs =>
        (disjoint_left.1 P.space.disjoint_range h (hs hp')).elim
    · exact hs.elim (fun hs => (disjoint_left.1 P.space.disjoint_range (hs hp') h).elim)
        fun hs => hs hm
  obtain ⟨m, hm⟩ := h'
  obtain ⟨a, ha⟩ := s.exists_tip_eq (a := (r, e)) hm
  exact ⟨a, congrArg Prod.fst ha, hpe.trans (congrArg (fun b => level b.2) ha).symm⟩

namespace ColouredCobordism.Composite

variable {P : ColouredCobordism L M} {R : ColouredCobordism M N} {Q : ColouredCobordism L N}

/-- The passage through an inserted coupon in the coordinates of an arc that goes there: its end is
`e`, and it is at the base `top`. -/
def JunctionBox.tail {K : P.Composite R Q} {a : M.marks} (J : K.JunctionBox a) (top e : Bool) :
    ℝ × ℝ × ℝ → Q.space.W :=
  J.passage ∘ onward top e

/-- **Boxes of a composite that the surface between both parts cuts straight**, in the middles of
the inserted coupons, with the ends of the arcs off the base points. -/
structure Trim (K : P.Composite R Q) where
  /-- The narrower ends of the arcs. -/
  narrowing : Narrowing Q.graph
  /-- The boxes along the inserted coupons. -/
  box : ∀ a, K.JunctionBox a
  coupon_junction : ∀ a, narrowing.coupon (K.junction a).coupon = (box a).coupon
  isSeam_left : IsSeam (Γ := P.graph) (Δ := narrowing.rebox.graph) K.j₀ K.part₀.arc K.part₀.coupon
    P.target.tip (fun a => ((K.junction a).coupon, false))
      fun a => (box a).tail false (P.target.tip a).2
  isSeam_right : IsSeam (Γ := R.graph) (Δ := narrowing.rebox.graph) K.j₁ K.part₁.arc K.part₁.coupon
    R.source.tip (fun a => ((K.junction a).coupon, true))
      fun a => (box a).tail true (R.source.tip a).2
  source_notMem : ∀ m, ∀ q ∈ unitTile, narrowing.rebox.graph.arc (Q.source.tip m).1
    (q.1, level (Q.source.tip m).2, q.2) ∉ Q.source.toFun '' L.basepoints
  target_notMem : ∀ m, ∀ q ∈ unitTile, narrowing.rebox.graph.arc (Q.target.tip m).1
    (q.1, level (Q.target.tip m).2, q.2) ∉ Q.target.toFun '' N.basepoints
  passage_notMem : ∀ a, ∀ q ∈ unitTile,
    (box a).passage (q.1, 1 / 2, q.2) ∉ (K.j₀ ∘ P.target.toFun) '' M.basepoints

/-- Boxes along the inserted coupons, for the ribbon graph of the composite: all other coupons keep
theirs, and the ends on the boundary are narrower. -/
theorem exists_narrowing (K : P.Composite R Q) (J : ∀ a, K.JunctionBox a) :
    ∃ D : Narrowing Q.graph, (∀ a, D.coupon (K.junction a).coupon = (J a).coupon) ∧
      (∀ c, (∀ a, c ≠ (K.junction a).coupon) → D.coupon c = Q.graph.coupon c) ∧
      (∀ a top, ∀ b ∈ Q.graph.legs (K.junction a).coupon top, D.size b = (J a).size) ∧
      ∀ b, (∀ c top, b ∉ Q.graph.legs c top) → ∀ q ∈ unitTile,
        D.rebox.graph.arc b.1 (q.1, level b.2, q.2) ∉ boundaryPoints Q.space := by
  classical
  have hinj : Function.Injective fun a => (K.junction a).coupon :=
    K.bijective_coupon.1.comp Sum.inl_injective
  have huniq : ∀ {c c' : Fin Q.graph.coupons} {top top' : Bool} {b : Fin Q.graph.arcs × Bool},
      b ∈ Q.graph.legs c top → b ∈ Q.graph.legs c' top' → c = c' := fun h h' => by
    obtain ⟨i, hi⟩ := List.get_of_mem h
    obtain ⟨i', hi'⟩ := List.get_of_mem h'
    exact (Q.graph.leg_unique (hi.trans hi'.symm)).1
  have hsize : ∀ b : Fin Q.graph.arcs × Bool, ∃ w ∈ Ioc (0 : ℝ) 1,
      (∀ a top, b ∈ Q.graph.legs (K.junction a).coupon top → w = (J a).size) ∧
      (∀ c, (∀ a, c ≠ (K.junction a).coupon) → ∀ top, b ∈ Q.graph.legs c top → w = 1) ∧
      ((∀ c top, b ∉ Q.graph.legs c top) → ∀ q ∈ unitTile,
        Q.graph.arc b.1 (1 / 2 + w * (q.1 - 1 / 2), level b.2, w * q.2) ∉
          boundaryPoints Q.space) := by
    intro b
    by_cases hb : ∃ c top, b ∈ Q.graph.legs c top
    · obtain ⟨c, top, hb⟩ := hb
      by_cases hc : ∃ a, c = (K.junction a).coupon
      · obtain ⟨a, rfl⟩ := hc
        refine ⟨(J a).size, ⟨(J a).size_mem.1, (J a).size_mem.2.le⟩, fun a' top' h => ?_,
          fun c hc top' h => (hc a (huniq h hb)).elim, fun h => (h _ _ hb).elim⟩
        rw [hinj (huniq hb h)]
      · push Not at hc
        exact ⟨1, by norm_num, fun a top' h => (hc a (huniq hb h)).elim, fun _ _ _ _ => rfl,
          fun h => (h _ _ hb).elim⟩
    · push Not at hb
      have h₀ : ((1 / 2, level b.2, 0) : ℝ × ℝ × ℝ) ∈ FieldTheoryResults.SurgeryHQFT.box :=
        ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1
        ((Q.graph.continuousOn_thick (.inl b.1) _ h₀).eventually_mem
          ((finite_boundaryPoints Q.space).isClosed.isOpen_compl.mem_nhds
            (Q.graph.end_notMem b.1 b.2 hb)))
      have hw : (0 : ℝ) < min 1 (δ / 2) := by positivity
      have hw₁ := min_le_left 1 (δ / 2)
      have hw₂ := min_le_right 1 (δ / 2)
      set w := min 1 (δ / 2)
      refine ⟨w, ⟨hw, hw₁⟩, fun a top h => (hb _ _ h).elim, fun c _ top h => (hb _ _ h).elim,
        fun _ q hq => ?_⟩
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
      refine @h (1 / 2 + w * (q.1 - 1 / 2), level b.2, w * q.2) ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
        refine max_lt (abs_lt.2 ?_) (max_lt hδ (abs_lt.2 ?_)) <;> constructor <;> nlinarith
      · refine ⟨?_, RibbonGraph.level_mem _, ?_⟩ <;> constructor <;> dsimp only <;> nlinarith
  choose size hs₀ hs₁ hs₂ hs₃ using hsize
  let coupon : Fin Q.graph.coupons → ℝ × ℝ × ℝ → Q.space.W := fun c =>
    if h : ∃ a, c = (K.junction a).coupon then (J h.choose).coupon else Q.graph.coupon c
  let place : Fin Q.graph.coupons → ℝ → ℝ := fun c =>
    if h : ∃ a, c = (K.junction a).coupon then (J h.choose).place else id
  have hc₁ : ∀ a, coupon (K.junction a).coupon = (J a).coupon := fun a => by
    have h : ∃ a', (K.junction a).coupon = (K.junction a').coupon := ⟨a, rfl⟩
    refine (dif_pos h).trans ?_
    rw [← hinj h.choose_spec]
  have hp₁ : ∀ a, place (K.junction a).coupon = (J a).place := fun a => by
    have h : ∃ a', (K.junction a).coupon = (K.junction a').coupon := ⟨a, rfl⟩
    refine (dif_pos h).trans ?_
    rw [← hinj h.choose_spec]
  have hc₂ : ∀ c, (∀ a, c ≠ (K.junction a).coupon) → coupon c = Q.graph.coupon c := fun c hc =>
    dif_neg fun ⟨a, h⟩ => hc a h
  have hp₂ : ∀ c, (∀ a, c ≠ (K.junction a).coupon) → place c = id := fun c hc =>
    dif_neg fun ⟨a, h⟩ => hc a h
  have hcases : ∀ c, (∃ a, c = (K.junction a).coupon) ∨ ∀ a, c ≠ (K.junction a).coupon := fun c =>
    (em _).imp id not_exists.1
  clear_value coupon place
  have hD : ∃ D : Narrowing Q.graph, D.coupon = coupon ∧ D.size = size := ⟨{
    coupon := coupon
    isThick_coupon := fun c => ?_
    image_coupon_subset := fun c => ?_
    place := place
    bijOn_place := fun c => ?_
    coupon_square := fun c s hs t ht => ?_
    size := size
    size_mem := hs₀
    coupon_joint := fun c top i => ?_ }, rfl, rfl⟩
  · obtain ⟨D, rfl, rfl⟩ := hD
    refine ⟨D, hc₁, hc₂, fun a top b hb => hs₁ b a top hb, fun b hb q hq => ?_⟩
    have h := D.width_level b (t := 0) (by norm_num)
    rw [add_zero] at h
    refine (congrArg (· ∉ boundaryPoints Q.space) (congrArg (Q.graph.arc b.1) ?_)).mpr
      (hs₃ b hb q hq)
    rw [← h]
    rfl
  · rcases hcases c with ⟨a, rfl⟩ | hc
    · exact hc₁ a ▸ (J a).isThick_coupon
    · exact hc₂ c hc ▸ Q.graph.isThick_coupon c
  · rcases hcases c with ⟨a, rfl⟩ | hc
    · exact hc₁ a ▸ (J a).image_coupon_subset
    · rw [hc₂ c hc]
  · rcases hcases c with ⟨a, rfl⟩ | hc
    · exact hp₁ a ▸ (J a).bijOn_place
    · exact hp₂ c hc ▸ bijOn_id _
  · rcases hcases c with ⟨a, rfl⟩ | hc
    · rw [hc₁, hp₁]
      exact (J a).coupon_square s hs t ht
    · rw [hc₂ c hc, hp₂ c hc]
      exact ⟨rfl, SameRay.refl _⟩
  · rcases hcases c with ⟨a, rfl⟩ | hc
    · have hn : (Q.graph.legs (K.junction a).coupon top).length = 1 := by
        cases top
        exacts [by rw [(K.junction a).legs_bottom]; rfl, by rw [(K.junction a).legs_top]; rfl]
      have hi : (i : ℕ) = 0 := by
        have := i.2
        omega
      have hw := hs₁ _ a top (List.get_mem _ i)
      obtain ⟨δ, hδ, hJ⟩ := (J a).exists_base
      refine ⟨δ / 3, by positivity, fun s hs z hz t ht => ?_⟩
      have hz' : z ∈ Ioo (-1 - δ) (1 + δ) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have ht' : |3 * t| < δ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        linarith
      rw [hw, hc₁]
      by_cases he : ((Q.graph.legs (K.junction a).coupon top).get i).2 = top
      · obtain ⟨h₁, h₂⟩ := hJ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ z hz' top (-(3 * t))
          (by rwa [abs_neg])
        refine (congrArg (J a).coupon ?_).trans ((h₁.trans h₂).trans (congrArg _ ?_))
        · rw [joint, if_pos he]
          refine Prod.ext ?_ (Prod.ext (sub_eq_add_neg _ _) rfl)
          norm_num [portPlace, hi, hn]
        · rw [joint, if_pos he]
          refine Prod.ext ?_ (Prod.ext (sub_eq_add_neg _ _).symm rfl)
          norm_num [portPlace, hi, hn]
          ring
      · obtain ⟨h₁, h₂⟩ := hJ s ⟨by linarith [hs.1], by linarith [hs.2]⟩ z hz' top (3 * t) ht'
        refine (congrArg (J a).coupon ?_).trans ((h₁.trans h₂).trans (congrArg _ ?_))
        · rw [joint, if_neg he]
          refine Prod.ext ?_ rfl
          norm_num [portPlace, hi, hn]
        · rw [joint, if_neg he]
          refine Prod.ext ?_ rfl
          norm_num [portPlace, hi, hn]
          ring
    · have h := hs₂ _ c hc top (List.get_mem _ i)
      refine ⟨1, one_pos, fun s hs z hz t ht => ?_⟩
      rw [h, hc₂ c hc]
      simp

/-- An arc of the first cobordism leaves the interior of its image only at the surface. -/
theorem exists_tip_left (K : P.Composite R Q) {r : Fin P.graph.arcs} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ FieldTheoryResults.SurgeryHQFT.box)
    (h : K.j₀ (P.graph.arc r p) ∉ interior (range K.j₀)) :
    ∃ a, (P.target.tip a).1 = r ∧ p.2.1 = level (P.target.tip a).2 := by
  refine P.target.exists_tip_of_mem_range hp ?_
  have h₁ : K.j₀ (P.graph.arc r p) ∈ range K.j₁ := by_contra fun h₁ => h <|
    interior_maximal (fun w hw => (K.range_union.symm.subset (mem_univ w)).resolve_right hw)
      K.isClosedEmbedding₁.isClosed_range.isOpen_compl h₁
  obtain ⟨m, hm⟩ := K.range_inter.subset ⟨mem_range_self _, h₁⟩
  rw [P.target.range_toFun]
  exact ⟨m, K.isClosedEmbedding₀.injective hm⟩

/-- An arc of the second cobordism leaves the interior of its image only at the surface. -/
theorem exists_tip_right (K : P.Composite R Q) {r : Fin R.graph.arcs} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ FieldTheoryResults.SurgeryHQFT.box)
    (h : K.j₁ (R.graph.arc r p) ∉ interior (range K.j₁)) :
    ∃ a, (R.source.tip a).1 = r ∧ p.2.1 = level (R.source.tip a).2 := by
  refine R.source.exists_tip_of_mem_range hp ?_
  have h₁ : K.j₁ (R.graph.arc r p) ∈ range K.j₀ := by_contra fun h₁ => h <|
    interior_maximal (fun w hw => (K.range_union.symm.subset (mem_univ w)).resolve_left hw)
      K.isClosedEmbedding₀.isClosed_range.isOpen_compl h₁
  obtain ⟨m, hm⟩ := K.range_inter.subset ⟨h₁, mem_range_self _⟩
  rw [R.source.range_toFun]
  exact ⟨_, K.isClosedEmbedding₁.injective ((K.glue m).symm.trans hm)⟩

/-- The passage through an inserted coupon as the continuation of an arc. -/
theorem JunctionBox.isPassage {K : P.Composite R Q} {a : M.marks} (J : K.JunctionBox a)
    {D : Narrowing Q.graph} (hc : D.coupon (K.junction a).coupon = J.coupon)
    {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {j : V.W → Q.space.W} {r : Fin Γ.arcs}
    {b : Fin Q.graph.arcs × Bool} {top : Bool}
    (hl : Q.graph.legs (K.junction a).coupon top = [b]) (hs : D.size b = J.size)
    (hj : ∀ᶠ p in 𝓝ˢ FieldTheoryResults.SurgeryHQFT.box, J.passage p ∈ range j ↔ inward top p.2.1 ≤ 1 / 2)
    (hline : ∀ t, inward top t ∈ Icc (0 : ℝ) (1 / 2) → ∃ t' ∈ Icc (0 : ℝ) 1,
      Q.graph.coupon (K.junction a).coupon (1 / 2, t, 0) = j (Γ.arc r (1 / 2, t', 0)) ∧
        SameRay ℝ (velocity fun z => Q.graph.coupon (K.junction a).coupon (1 / 2, t, z))
          (velocity fun z => j (Γ.arc r (1 / 2, t', z)))) :
    IsPassage (Γ := Γ) j D r b (K.junction a).coupon top J.passage where
  legs_eq := hl
  size_lt := hs ▸ J.size_mem.2
  isThick := J.isThick_passage
  image_subset := J.image_passage_subset
  exists_base := by
    obtain ⟨δ, hδ, h⟩ := J.exists_base
    exact ⟨δ, hδ, fun s h₁ z hz t ht => by rw [hs]; exact (h s h₁ z hz top t ht).2⟩
  strip_eq t ht z hz := by
    rw [hc, J.coupon_strip t ht z hz]
  mem_range_iff := hj
  exists_line t ht := by
    obtain ⟨t', ht', h₁, h₂⟩ := hline t ht
    have ht₀ : t ∈ Icc (0 : ℝ) 1 := mem_Icc_of_inward (e := top)
      ⟨ht.1, ht.2.trans (by norm_num)⟩
    obtain ⟨h₃, h₄⟩ := J.coupon_square (1 / 2) (by norm_num) t ht₀
    rw [J.place_half] at h₃ h₄
    refine ⟨t', ht', ?_, ?_⟩
    · exact h₁.symm.trans (h₃.symm.trans (J.coupon_strip t ht₀ 0 (by norm_num)))
    · have h₅ : (fun z => J.passage (1 / 2, t, z)) =ᶠ[𝓝 0] fun z => J.coupon (1 / 2, t, z) := by
        filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
          with z hz using (J.coupon_strip t ht₀ z hz).symm
      have h₆ : speed (fun z => J.passage (1 / 2, t, z)) =
          velocity fun z => J.coupon (1 / 2, t, z) :=
        congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L 1) h₅.mfderiv_eq
      rw [h₆]
      exact h₂.symm.trans h₄ fun h₀ => ((Q.graph.isThick_coupon _).velocity_ne_zero
        (a := (1 / 2, t)) ⟨by norm_num, ht₀, by norm_num⟩ h₀).elim

/-- **Every composite has such boxes.** -/
theorem nonempty_trim (K : P.Composite R Q) : Nonempty K.Trim := by
  have hZ : IsClosed (K.j₀ '' (P.target.toFun '' M.basepoints)) :=
    (((finite_boundaryPoints _).subset (image_subset_iff.2 fun m hm =>
      P.target.toFun_mem_boundaryPoints hm)).image K.j₀).isClosed
  have hmark : ∀ a : M.marks,
      K.j₀ (P.target.toFun a) ∉ K.j₀ '' (P.target.toFun '' M.basepoints) := by
    rintro a ⟨_, ⟨m, hm, rfl⟩, h⟩
    refine P.graph.end_notMem _ _ (P.target.tip_notMem a) ?_
    have h₁ := (K.isClosedEmbedding₀.injective h).trans (P.target.apply_mark a)
    exact (congrArg (· ∈ boundaryPoints P.space) h₁).mp (P.target.toFun_mem_boundaryPoints hm)
  choose J hJ using fun a => K.exists_junctionBox a (hZ.isOpen_compl.mem_nhds (hmark a))
  obtain ⟨D, hc₁, hc₂, hs, hD⟩ := K.exists_narrowing J
  have hinj : Function.Injective fun a => (K.junction a).coupon :=
    K.bijective_coupon.1.comp Sum.inl_injective
  refine ⟨{
    narrowing := D
    box := J
    coupon_junction := hc₁
    isSeam_left := isSeam K.part₀.isPart (isPiece_left K.toManifoldGluing)
      (K.bijective_arc.1.comp Sum.inl_injective) P.target.injective_tip hinj P.target.tip_notMem
      (fun r p hp h => K.exists_tip_left hp h) (fun c => hc₂ _ fun a h => ?_) (fun a c h => ?_)
      (fun a r e h => ?_) fun a => (J a).isPassage (hc₁ a) (K.junction a).legs_bottom
        (hs a false _ ?_) ((J a).mem_range.mono fun p h => h.1) (K.junction a).bottom_eq
    isSeam_right := isSeam K.part₁.isPart (isPiece_right K.toManifoldGluing)
      (K.bijective_arc.1.comp Sum.inr_injective) R.source.injective_tip hinj R.source.tip_notMem
      (fun r p hp h => K.exists_tip_right hp h) (fun c => hc₂ _ fun a h => ?_) (fun a c h => ?_)
      (fun a r e h => ?_) fun a => (J a).isPassage (hc₁ a) (K.junction a).legs_top
        (hs a true _ ?_) ((J a).mem_range.mono fun p h => ?_) fun t ht => ?_
    source_notMem := fun m q hq h => hD _ (Q.source.tip_notMem m) q hq ?_
    target_notMem := fun m q hq h => hD _ (Q.target.tip_notMem m) q hq ?_
    passage_notMem := fun a q hq => ?_ }⟩
  · exact Sum.inr_ne_inl (K.bijective_coupon.1 (a₁ := .inr (.inl c)) (a₂ := .inl a) h)
  · exact Sum.inl_ne_inr (K.bijective_coupon.1 (a₁ := .inl a) (a₂ := .inr (.inl c)) h)
  · rw [show Q.graph.legs (K.junction a).coupon (!false) = _ from (K.junction a).legs_top,
      List.mem_singleton] at h
    exact Sum.inl_ne_inr (K.bijective_arc.1 (a₁ := .inl r) (a₂ := .inr _) (congrArg Prod.fst h))
  · rw [(K.junction a).legs_bottom]
    exact List.mem_singleton_self _
  · exact Sum.inr_ne_inl (K.bijective_coupon.1 (a₁ := .inr (.inr c)) (a₂ := .inl a) h)
  · exact Sum.inl_ne_inr (K.bijective_coupon.1 (a₁ := .inl a) (a₂ := .inr (.inr c)) h)
  · rw [show Q.graph.legs (K.junction a).coupon (!true) = _ from (K.junction a).legs_bottom,
      List.mem_singleton] at h
    exact Sum.inr_ne_inl (K.bijective_arc.1 (a₁ := .inr r) (a₂ := .inl _) (congrArg Prod.fst h))
  · rw [(K.junction a).legs_top]
    exact List.mem_singleton_self _
  · refine h.2.trans ?_
    rw [inward, cond_true]
    constructor <;> intro <;> linarith
  · have h₁ : 0 ≤ 1 - t := ht.1
    have h₂ : 1 - t ≤ 1 / 2 := ht.2
    exact (K.junction a).top_eq t ⟨by linarith, by linarith⟩
  · obtain ⟨l, hl, h⟩ := h
    exact h ▸ Q.source.toFun_mem_boundaryPoints hl
  · obtain ⟨l, hl, h⟩ := h
    exact h ▸ Q.target.toFun_mem_boundaryPoints hl
  · rintro ⟨m, hm, h⟩
    exact hJ a q.1 hq.1 q.2 hq.2 ⟨_, ⟨m, hm, rfl⟩, h⟩

end ColouredCobordism.Composite

end FurtherTheory.GraphHQFT

end
