/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.SlotCircle
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkSupport
import Canon.Lemmas.FurtherTheory.GraphHQFT.Mapped
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop
import Canon.Lemmas.FurtherNotions.GraphHQFT.DrawnPushoff

/-!
# The graph with the link of a surgery presentation

The link of a surgery presentation is given a coupon in each component.  It forms a `G`-graph in the
3-sphere with the graph that is presented.

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation.stabilised`: this `G`-graph.

## Main results

* `FurtherTheory.GraphHQFT.PlainPresentation.pagePoint_mem`: points in front of the drawing are off
  the graph.
* `FurtherTheory.GraphHQFT.PlainPresentation.sphereBack_mem`: the surgery map leads off the graph.
-/

open Set DefectTQFT DefectTQFT.RowLoop Braid ShortProofs.SurgeryHQFT
open scoped Manifold

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.PlainPresentation

open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnArc spaceSphere sphereBare)
open FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (Q : PlainPresentation φ P)

/-- The graph with the link and its coupons in the 3-sphere. -/
def sphereGraph : RibbonGraph sphereBare.toCobordism :=
  Q.isLaidOut.graph finSumFinEquiv finSumFinEquiv

/-- A drawn stratum of the graph or the link. -/
def drawn : (Fin P.graph.arcs ⊕ Fin Q.components) ⊕ (Fin P.graph.coupons ⊕ Fin Q.components) →
    ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Q.isLaidOut.drawn

theorem thick_sphereGraph (e) (q : ℝ × ℝ × ℝ) :
    Q.sphereGraph.thick (e.map finSumFinEquiv finSumFinEquiv) q = spaceSphere (Q.drawn e q) :=
  Q.isLaidOut.thick_graph _ _ e q

theorem drawn_inl (c : Fin P.graph.coupons) (q : ℝ × ℝ × ℝ) : Q.drawn (.inr (.inl c)) q =
    drawnCoupon Q.slots (firstSlot (fun c =>
      GGraph.plainLabels φ Q.tracks (l := Q.components) false (.inl c)) Q.page c)
      (P.graph.legs c false).length q := by
  simp only [drawn, IsLaidOut.drawn, Sum.elim_inr, firstSlot_inl]
  simp [legs]

theorem legs_sphereGraph (c) (top : Bool) : Q.sphereGraph.legs (finSumFinEquiv c) top =
    (Q.legs c top).map (Prod.map finSumFinEquiv id) :=
  congrArg (fun c => (Q.legs c top).map (Prod.map finSumFinEquiv id))
    (finSumFinEquiv.symm_apply_apply c)

/-- Points of the graph are drawn, at the height `0` of their stratum. -/
theorem exists_drawn_eq_of_mem {y : sphereBare.W} (hy : y ∈ Q.sphereGraph.support) :
    ∃ e, ∃ p ∈ Q.sphereGraph.face (e.map finSumFinEquiv finSumFinEquiv),
      y = spaceSphere (Q.drawn e (p.1, p.2, 0)) := by
  obtain ⟨e, p, hp, rfl⟩ := Q.sphereGraph.mem_support_iff.1 hy
  obtain ⟨e, rfl⟩ := (Equiv.sumCongr finSumFinEquiv finSumFinEquiv).surjective e
  exact ⟨e, p, hp, Q.thick_sphereGraph e _⟩

/-- The point of the 3-sphere over a point of a page at an angle. -/
def pagePoint (p : ℂ × ℝ) : sphereBare.W :=
  spaceSphere (spacePoint Q.slots p.1 p.2)

/-- **Points in front of the drawing** are off the graph. -/
theorem pagePoint_mem {p : ℂ × ℝ} (hp : p ∈ front Q.slots) :
    Q.pagePoint p ∈ Q.sphereGraph.supportᶜ := by
  have hpi := Real.pi_pos
  have hr : p.1.re < Q.slots := by rcases hp with hp | hp <;> exact hp.1.1
  have ht : 0 ≤ p.2 ∧ p.2 ≤ Real.pi / 2 := by
    rcases hp with hp | ⟨-, hp⟩
    exacts [hp.2, ⟨by rw [hp]; positivity, hp.le⟩]
  intro h
  obtain ⟨k, hk⟩ | ⟨h, h'⟩ : (∃ k : Fin Q.slots, p.1 = (k : ℕ)) ∨
      p.1.im = 0 ∧ p.2 < Real.pi / 2 := by
    obtain ⟨r | c, ⟨s, t⟩, ⟨hs, ht'⟩, h⟩ := Q.exists_drawn_eq_of_mem h
    · obtain rfl : s = 1 / 2 := hs
      obtain ⟨h, j, hj⟩ := eq_of_spacePoint_eq (by
        have := (Exact.drawnPoint_re_mem Q.word (Q.start r) (drawnAngle (Q.period r) (1 - t))).2
        simpa using by linarith) hr (spaceSphere_injective h).symm
      rw [hj, Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le _ _
        (by rw [abs_of_nonneg ht.1]; exact ht.2)] at h
      exact .inl ⟨_, by simpa using h.symm⟩
    · have hl : (firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage c : ℝ) +
          (Q.legs c false).length ≤ Q.slots := by exact_mod_cast Q.isLaidOut.first_add_le c
      have hl' : (1 : ℝ) ≤ (Q.legs c false).length := by exact_mod_cast Q.isLaidOut.length_pos c
      obtain ⟨h, j, hj⟩ := eq_of_spacePoint_eq hr.le (by
        simp
        nlinarith [hs.1, hs.2]) (spaceSphere_injective h)
      have hj' : (j : ℝ) < 1 := by nlinarith [ht'.1, ht'.2]
      have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast hj')
      exact .inr ⟨by simp [h], by nlinarith [ht'.1, ht'.2]⟩
  · rcases hp with ⟨⟨-, hp : p.1.im < 0⟩, -⟩ | hp
    exacts [hp.ne (by simp [hk]), hp.1.2 k hk]
  · rcases hp with ⟨⟨-, hp : p.1.im < 0⟩, -⟩ | ⟨-, hp⟩
    exacts [hp.ne h, h'.ne hp]

/-- The places in front of the drawing, off the graph. -/
def frontMap : C(front Q.slots, ↥Q.sphereGraph.supportᶜ) where
  toFun p := ⟨Q.pagePoint p, Q.pagePoint_mem p.2⟩
  continuous_toFun := by
    refine .subtype_mk (contMDiff_spaceSphere.continuous.comp ?_) _
    unfold spacePoint ClosedBraid.pagePos ClosedBraid.cyl
    fun_prop

/-- The middle of a coupon on the page. -/
def middle (c : Fin P.graph.coupons ⊕ Fin Q.components) : ℝ :=
  firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage c - 3 / 8 +
    1 / 2 * ((Q.legs c false).length - 1 / 4)

theorem middle_inr (i : Fin Q.components) : Q.middle (.inr i) = (Q.componentSlot i : ℕ) := by
  rw [middle, Q.firstSlot_inr, legs, List.length_singleton]
  norm_num

/-- The line straight down to the middle of a coupon. -/
theorem drawn_line (c : Fin P.graph.coupons ⊕ Fin Q.components) (z : ℝ) :
    Q.drawn (.inr c) (1 / 2, 1 / 2, z) =
      spacePoint Q.slots (Q.middle c - (z / 8 : ℝ) * Complex.I) 0 :=
  congrArg (spacePoint Q.slots _) (by norm_num)

theorem thick_coupon (c : Fin P.graph.coupons ⊕ Fin Q.components) (t z : ℝ) :
    Q.sphereGraph.thick (.inr (finSumFinEquiv c)) (1 / 2, t, z) =
      Q.pagePoint (Q.middle c - (z / 8 : ℝ) * Complex.I, Real.pi / 4 * (1 - 2 * t)) :=
  Q.thick_sphereGraph (.inr c) _

/-- The framing of a component of the link is that of its drawing. -/
theorem exists_parallel (i : Fin Q.components) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, K 0 = Q.link i ∧
      (∀ s, ∃ e : Q.sphereGraph.Stratum,
        (e = .inl (finSumFinEquiv (.inr i)) ∨ e = .inr (finSumFinEquiv (.inr i))) ∧
        ∃ t ∈ Icc (0 : ℝ) 1, ∀ j : Fin 2,
          Q.sphereGraph.thick e (1 / 2, t, (j : ℕ)) = spaceSphere (K j s)) ∧
      K.toSphere.sphereLinkingNumber 0 1 = (Q.tube.corePair i).sphereLinkingNumber 0 1 := by
  obtain ⟨K, hK, h⟩ := exists_drawnPair Q.word (Q.componentSlot i)
  refine ⟨K, funext fun s => ?_, fun s => ?_, h.trans (Q.framing_eq i).symm⟩
  · rw [hK, Q.link_eq]
    simp
  · obtain ⟨t, ht, h | h⟩ := exists_drawn_eq Q.word (Q.componentSlot i)
      (Function.minimalPeriod (strandPerm Q.word) (Q.componentSlot i) * s)
    · refine ⟨_, .inr rfl, t, ht, fun j => (Q.thick_coupon (.inr i) t _).trans
        (congrArg spaceSphere ?_)⟩
      rw [hK, h, Q.middle_inr, Complex.ofReal_natCast]
    · refine ⟨_, .inl rfl, t, ht, fun j => (Q.thick_sphereGraph (.inl (.inr i)) _).trans
        (congrArg spaceSphere ?_)⟩
      exact (h _).symm.trans (hK j s).symm

/-- The surgery map carries the strata of the graph to their places. -/
theorem thick_eq (e : P.graph.Stratum) (q : ℝ × ℝ × ℝ) (hq : q ∈ box) :
    P.graph.thick e q = Q.surgery (sphereBack (Q.sphereGraph.thick
      (e.map (finSumFinEquiv ∘ .inl) (finSumFinEquiv ∘ .inl)) q)) := by
  have h : P.graph.thick e q = Q.surgery (Knot.stereoInv (Q.drawn (e.map .inl .inl) q)) := by
    rcases e with r | c
    · exact Q.arc_eq r q hq
    · exact (Q.coupon_eq c q hq).trans
        (congrArg (fun p => Q.surgery (Knot.stereoInv p)) (Q.drawn_inl c q).symm)
  refine h.trans (congrArg Q.surgery ((sphereBack_spaceSphere _).symm.trans (congrArg sphereBack
    ((Q.thick_sphereGraph (e.map .inl .inl) q).symm.trans ?_))))
  cases e <;> rfl

/-- **The surgery map leads off the graph** from the complement of the graph in the 3-sphere. -/
theorem sphereBack_mem {y : sphereBare.W} (hy : y ∈ Q.sphereGraph.supportᶜ) :
    sphereBack y ∈ Q.link.toSphere.complement ∧ Q.surgery (sphereBack y) ∈ P.graph.supportᶜ := by
  refine (surgery_mem Q.isSurgeryMap.injOn
    (Function.LeftInverse.injective (g := sphereSurgery) sphereSurgery_sphereBack)
    finSumFinEquiv.injective finSumFinEquiv.injective (fun a c e top h => ?_) Q.thick_eq
      fun i s => ?_).2 y hy
  · rw [legs_sphereGraph] at h
    obtain ⟨b, hb, h⟩ := List.mem_map.1 h
    obtain rfl := finSumFinEquiv.injective (congrArg Prod.fst h)
    rcases c with c | i
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      rfl
    · rw [List.mem_singleton.1 hb]
      rfl
  · obtain ⟨K, hK, h, -⟩ := Q.exists_parallel i
    obtain ⟨e, he, t, ht, h⟩ := h s
    refine ⟨e, he, t, ht, ?_⟩
    rw [← hK, ← sphereBack_spaceSphere]
    simpa using congrArg sphereBack (h 0)

/-- The surgery map on the complement of the graph in the 3-sphere. -/
def place : C(↥Q.sphereGraph.supportᶜ, ↥P.graph.supportᶜ) where
  toFun y := ⟨Q.surgery (sphereBack y.1), (Q.sphereBack_mem y.2).2⟩
  continuous_toFun := by
    have h : Continuous fun y : sphereBare.W => sphereBack y := sphereBack.continuous
    exact (Q.isSurgeryMap.continuousOn.comp_continuous (h.comp continuous_subtype_val)
      fun y => (Q.sphereBack_mem y.2).1).subtype_mk _

/-- The viewer's point, high above the first slot. -/
def viewpoint : EuclideanSpace ℝ (Fin 3) :=
  spacePoint Q.slots (-Complex.I) 0

theorem viewpoint_apply_two : Q.viewpoint 2 = 1 := by
  simp [viewpoint, spacePoint_apply_two]

theorem viewpoint_notMem : Q.pagePoint (-Complex.I, 0) ∉ Q.sphereGraph.support := fun h => by
  obtain ⟨e, p, hp, h⟩ := Q.exists_drawn_eq_of_mem h
  have h' : Q.drawn e (p.1, p.2, 0) 2 < 1 :=
    Q.isLaidOut.drawn_apply_two_lt e (Q.sphereGraph.face_subset _ hp (by simp))
  rw [← spaceSphere_injective h] at h'
  exact h'.not_ge Q.viewpoint_apply_two.ge

/-- **The `G`-graph of the graph with the link and its coupons** in the 3-sphere. -/
def stabilised : MappedGraph X x where
  space := sphereBare.toCobordism
  graph := Q.sphereGraph
  points := {y | y = Q.pagePoint (-Complex.I, 0) ∧ Q.sphereGraph.support.Nonempty}
  point_mem := by
    rintro _ ⟨rfl, h⟩
    rw [roundLoop.boundary_eq_empty, roundLoop.connectedComponent_eq_univ, univ_inter]
    exact ⟨Q.viewpoint_notMem, disjoint_empty _, h⟩
  existsUnique_point w hw _ := by
    rw [roundLoop.connectedComponent_eq_univ]
    exact ⟨_, ⟨⟨rfl, w, hw⟩, mem_univ _⟩, fun _ h => h.1.1⟩
  map := Q.viewed.comp Q.place
  map_basepoint := by
    rintro ⟨y, hy'⟩ ((⟨m, -, -⟩ | ⟨m, -, -⟩) | ⟨rfl, -⟩)
    · exact m.elim
    · exact m.elim
    · have key : ∀ w h', w = Q.surgery (Knot.stereoInv Q.viewpoint) → Q.viewed ⟨w, h'⟩ = x := by
        rintro _ h' rfl
        exact Q.viewed_high _ Q.viewpoint_apply_two.ge h'
      exact key _ _ (congrArg Q.surgery (sphereBack_spaceSphere Q.viewpoint))
  mapClass := _
  mk_map := rfl

end FurtherTheory.GraphHQFT.PlainPresentation
