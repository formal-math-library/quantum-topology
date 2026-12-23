/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcCircle
import Canon.Lemmas.FurtherTheory.GraphHQFT.StabilisedSphere
import Canon.Lemmas.FurtherTheory.GraphHQFT.SurgeredSpace

/-!
# Tracks of the coupons in a drawing

Each coupon of the graph and of the link has a track that runs high above the drawing and then
straight down.  For a coupon of the graph this gives a path along which the base point moves to the
viewer.  For the coupon on a component of the link it gives the component the degree of its slot.

## Main definitions

* `FurtherTheory.GraphHQFT.PlainPresentation.linkTrack`: the track of a coupon on the link.

## Main results

* `FurtherTheory.GraphHQFT.PlainPresentation.exists_path`: the base point moves to the viewer.
* `FurtherTheory.GraphHQFT.PlainPresentation.degree_linkTrack`: the degree of a component.
-/

open Set DefectTQFT DefectTQFT.RowLoop Braid ShortProofs.SurgeryHQFT
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT.PlainPresentation

open FieldTheoryResults.SurgeryHQFT (box spacePoint drawnPoint drawnArc spaceSphere sphereBare)
open FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P : GGraph X x} (Q : PlainPresentation φ P)
  (c : Fin P.graph.coupons ⊕ Fin Q.components)

/-- The map of the graph in the 3-sphere at a place in front of the drawing. -/
theorem exists_map_frontMap (p : front Q.slots) : ∃ h, Q.stabilised.map (Q.frontMap p) =
    Q.viewed ⟨Q.surgery (Knot.stereoInv (spacePoint Q.slots p.1.1 p.1.2)), h⟩ := by
  have h : (Q.place (Q.frontMap p) : P.space.W) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots p.1.1 p.1.2)) :=
    congrArg Q.surgery (sphereBack_spaceSphere _)
  exact ⟨h ▸ (Q.place (Q.frontMap p)).2, congrArg Q.viewed (Subtype.ext h)⟩

theorem map_frontMap_of_im {p : front Q.slots} (h : p.1.1.im = -1) :
    Q.stabilised.map (Q.frontMap p) = x := by
  obtain ⟨h', e⟩ := Q.exists_map_frontMap p
  exact e.trans (Q.viewed_high _ (by simp [spacePoint_apply_two, h]) h')

/-- A place over the middle of a coupon, in front of the drawing. -/
theorem mem_frontNear {z : ℝ} (hz : 0 < z) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    ((Q.middle c - z * Complex.I, θ) : ℂ × ℝ) ∈ frontNear Q.slots := by
  have h : (firstSlot (GGraph.plainLabels φ Q.tracks false) Q.couponPage c : ℝ) +
      (Q.legs c false).length ≤ Q.slots := by exact_mod_cast Q.isLaidOut.first_add_le c
  have h' : (0 : ℝ) ≤ (Q.legs c false).length := Nat.cast_nonneg _
  refine ⟨⟨?_, by simpa⟩, hθ⟩
  simp [middle]
  linarith

/-- The path from the viewer that runs high above the drawing and then straight down to a coupon. -/
def descent : Path ((-Complex.I, 0) : ℂ × ℝ) (Q.middle c - (1 / 8 : ℝ) * Complex.I, 0) :=
  (Path.segment _ (Q.middle c - (1 : ℝ) * Complex.I, 0)).trans (Path.segment _ _)

theorem descent_mem (s : I) : Q.descent c s ∈ frontNear Q.slots := by
  have h₀ : (0 : ℝ) ∈ Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have h₁ := Q.mem_frontNear c one_pos h₀
  have h₂ : 0 < Q.slots := (Q.isLaidOut.length_pos c).trans_le
    (le_add_self.trans (Q.isLaidOut.first_add_le c))
  exact Path.trans_mem (Path.segment_mem_of_convex convex_frontNear ⟨neg_I_mem h₂, h₀⟩ h₁)
    (Path.segment_mem_of_convex convex_frontNear h₁ (Q.mem_frontNear c (by norm_num) h₀)) s

theorem descent_apply (s : I) : (s : ℝ) ≤ 1 / 2 ∧ (Q.descent c s).1.im = -1 ∨ 1 / 2 < (s : ℝ) ∧
    Q.descent c s = (Q.middle c - ((8 - 7 * (2 * s - 1)) / 8 : ℝ) * Complex.I, 0) := by
  rw [descent, Path.trans_apply]
  split_ifs with h
  · exact .inl ⟨h, by simp [AffineMap.lineMap_apply]⟩
  · refine .inr ⟨not_le.1 h, ?_⟩
    ext <;> simp [AffineMap.lineMap_apply]
    ring

/-- The path in the 3-sphere. -/
def couponPath : Path (⟨_, Q.viewpoint_notMem⟩ : ↥Q.sphereGraph.supportᶜ)
    (Q.sphereGraph.copy (.inr (finSumFinEquiv c))) where
  toFun s := Q.frontMap ⟨Q.descent c s, .inl (Q.descent_mem c s)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (congrArg Q.pagePoint (Q.descent c).source)
  target' := by
    have h : Q.descent c 1 = (Q.middle c - (1 / 8 : ℝ) * Complex.I,
        Real.pi / 4 * (1 - 2 * (1 / 2))) :=
      (Q.descent c).target.trans (Prod.ext rfl (by norm_num))
    exact Subtype.ext ((congrArg Q.pagePoint h).trans (Q.thick_coupon c (1 / 2) 1).symm)

/-- **The base point moves to the viewer**, along a path off the graph with trivial image. -/
theorem exists_path (p : P.Point) : ∃ h, ∃ β : Path p.1
    ⟨Q.surgery (Knot.stereoInv Q.viewpoint), h⟩,
    ((β.map Q.map.1.1.continuous).trans (Q.homotopy.evalAt _)).Homotopic
      ((Path.refl x).cast (Q.map.1.2 _ p.2) (Q.viewed_high _ Q.viewpoint_apply_two.ge h)) := by
  have := preconnectedSpace_of_isSurgeryMap Q.isSurgeryMap
  obtain ⟨hs, hu⟩ :=
    GGraph.eq_of_boundary_eq_empty (boundary_eq_empty_of_isSurgeryMap Q.isSurgeryMap) p
  obtain ⟨c⟩ : Nonempty (Fin P.graph.coupons) := by
    obtain ⟨w, hw | hw⟩ := hs
    · exact ⟨(mem_iUnion.1 hw).choose⟩
    · exact ⟨(Q.isUpright.1 (mem_iUnion.1 hw).choose true).choose⟩
  obtain ⟨l, hl, he⟩ := Q.track_eq c
  have h₀ : Q.surgery (Knot.stereoInv Q.viewpoint) = Q.place ⟨_, Q.viewpoint_notMem⟩ :=
    congrArg Q.surgery (sphereBack_spaceSphere _).symm
  have h : Q.surgery (Knot.stereoInv Q.viewpoint) ∈ P.graph.supportᶜ := by
    rw [h₀]
    exact (Q.place _).2
  let w : Path ⟨_, h⟩ (P.graph.copy (.inr c)) :=
    ((Q.couponPath (.inl c)).map Q.place.continuous).cast (Subtype.ext h₀)
      (Subtype.ext (Q.thick_eq (.inr c) _ ⟨by norm_num [RibbonGraph.centre],
        by norm_num [RibbonGraph.centre], by norm_num⟩))
  have key : ∀ (t : (q : P.Point) × P.Track q (.inr c)), (t.2.map Q.map.1.1).cast
      (Q.map.1.2 _ t.1.2).symm rfl = .mk (l.trans (Q.homotopy.evalAt _).symm) →
        ∃ γ : Path p.1 (P.graph.copy (.inr c)), ((Path.Homotopic.Quotient.mk γ).map Q.map.1.1).cast
          (Q.map.1.2 _ p.2).symm rfl = .mk (l.trans (Q.homotopy.evalAt _).symm) := by
    rintro ⟨q, τ⟩ h
    obtain rfl := hu q
    obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective τ
    exact ⟨γ, h⟩
  obtain ⟨γ, hγ⟩ := key _ he
  refine ⟨h, γ.trans w.symm, homotopic_of_line Q.homotopy γ w _ _ (l := l) ?_ hγ⟩
  have e : (w.map Q.viewed.continuous).cast (Q.viewed_high _ Q.viewpoint_apply_two.ge _).symm rfl =
      (Path.refl x).trans l := Path.ext (funext fun s => by
    change Q.stabilised.map (Q.frontMap _) = _
    rw [Path.trans_apply]
    split_ifs with hs
    · exact Q.map_frontMap_of_im
        ((Q.descent_apply (.inl c) s).resolve_right fun h => h.1.not_ge hs).2
    · obtain ⟨h, e⟩ := Q.exists_map_frontMap ⟨_, .inl (Q.descent_mem (.inl c) s)⟩
      refine e.trans (Eq.trans (congrArg Q.viewed (Subtype.ext (congrArg (fun p => Q.surgery
        (Knot.stereoInv p)) ?_))) (hl _).choose_spec.symm)
      exact (congrArg (fun p : ℂ × ℝ => spacePoint Q.slots p.1 p.2)
        ((Q.descent_apply (.inl c) s).resolve_left fun h => hs h.1).2).trans
          ((Q.drawn_line (.inl c) _).symm.trans (Q.drawn_inl c _)))
  rw [e]
  exact ⟨.reflTrans l⟩

variable (i : Fin Q.components)

/-- **The track of the coupon** on a component of the link. -/
def linkTrack : (p : Q.stabilised.Point) ×
    Q.stabilised.Track p (.inr (finSumFinEquiv (.inr i))) :=
  ⟨⟨⟨_, Q.viewpoint_notMem⟩, .inr ⟨rfl, _, Q.sphereGraph.mem_support_iff.2
    ⟨.inr (finSumFinEquiv (.inr i)), (0, 0), ⟨by simp, by simp⟩, rfl⟩⟩⟩,
    .mk (Q.couponPath (.inr i))⟩

/-- The arc along a component of the link ends over the slot of the component. -/
theorem thick_arc (s z : ℝ) {t : ℝ} (ht : t ∈ Icc (5 / 6 : ℝ) 1) :
    Q.sphereGraph.thick (.inl (finSumFinEquiv (.inr i))) (s, t, z) =
      Q.pagePoint (Q.middle (.inr i) + ((s - 1 / 2) / 4 : ℝ) - (z / 8 : ℝ) * Complex.I,
        Real.pi / 4 + 3 * Real.pi / 2 * (1 - t)) := by
  refine (Q.thick_sphereGraph (.inl (.inr i)) _).trans (congrArg spaceSphere ?_)
  change drawnArc Q.word (Q.componentSlot i) (Q.period (.inr i)) _ = _
  have h := (Exact.drawnAngle_near_ends (Q.period (.inr i))).1 (1 - t) (by linarith [ht.1])
  have hpi := Real.pi_pos
  rw [drawnArc, h, Exact.drawnPoint_of_abs_le, Q.middle_inr, Complex.ofReal_natCast]
  rw [abs_le]
  constructor <;> nlinarith [ht.1, ht.2]

/-- A path in the parallel copy of a stratum by way of a third point. -/
theorem mk_copyPath_cast {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (e : Γ.Stratum)
    {w : ↥Γ.supportᶜ} (a b c : RibbonGraphB.unitSquare) (h : w = Γ.copyPoint e a) :
    Path.Homotopic.Quotient.mk ((Γ.copyPath e a c).cast h rfl) =
      (Path.Homotopic.Quotient.mk ((Γ.copyPath e a b).cast h rfl)).trans
        (.mk (Γ.copyPath e b c)) := by
  subst h
  exact (Γ.copyPath_trans e a b c).symm

theorem mk_trans_of_mk_eq {Y : Type*} [TopologicalSpace Y] {a b c d e : Y} (p : Path a b)
    (q : Path b c) {r : Path c e} {r' : Path c d} {s : Path d e}
    (h : Path.Homotopic.Quotient.mk r = (Path.Homotopic.Quotient.mk r').trans (.mk s)) :
    (Path.Homotopic.Quotient.mk p).trans (.mk (q.trans r)) =
      (Path.Homotopic.Quotient.mk (p.trans (q.trans r'))).trans (.mk s) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc, h]

theorem coe_copyPath {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (e : Γ.Stratum)
    (a b : RibbonGraphB.unitSquare) (s : I) : (Γ.copyPath e a b s : W.W) =
      Γ.thick e ((AffineMap.lineMap a.1 b.1 (s : ℝ) : ℝ × ℝ).1,
        (AffineMap.lineMap a.1 b.1 (s : ℝ) : ℝ × ℝ).2, 1) :=
  rfl

/-- The path from the coupon on a component of the link to the arc runs straight. -/
theorem arcPath_apply {q : RibbonGraphB.unitSquare} (hq : q.1 = (1 / 2, 0))
    (ht : (5 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (he : Q.sphereGraph.copyPoint (.inr (finSumFinEquiv (.inr i))) q =
      Q.sphereGraph.copyPoint (.inl (finSumFinEquiv (.inr i))) (RibbonGraph.endPlace true))
    (s : I) :
    (((Q.sphereGraph.copyPath (.inr (finSumFinEquiv (.inr i))) RibbonGraph.centre q).trans
      ((Q.sphereGraph.copyPath (.inl (finSumFinEquiv (.inr i))) (RibbonGraph.endPlace true)
        (RibbonGraph.place ht)).cast he rfl)) s : sphereBare.W) =
      Q.pagePoint (Q.middle (.inr i) - (1 / 8 : ℝ) * Complex.I, Real.pi / 2 * s) := by
  rw [Path.trans_apply]
  split_ifs with hs
  · have e : (AffineMap.lineMap RibbonGraph.centre.1 q.1 (2 * (s : ℝ)) : ℝ × ℝ) =
        (1 / 2, 1 / 2 - (s : ℝ)) := by
      rw [hq]
      ext <;> simp [AffineMap.lineMap_apply, RibbonGraph.centre]
      ring
    refine (coe_copyPath Q.sphereGraph _ _ _ _).trans ?_
    rw [e]
    refine (Q.thick_coupon (.inr i) _ 1).trans (congrArg Q.pagePoint (Prod.ext rfl ?_))
    simp only
    ring
  · have e : (AffineMap.lineMap (RibbonGraph.endPlace true).1 (RibbonGraph.place ht).1
        (2 * (s : ℝ) - 1) : ℝ × ℝ) = (1 / 2, 1 - (2 * (s : ℝ) - 1) / 6) := by
      ext <;> simp [AffineMap.lineMap_apply, RibbonGraph.endPlace, RibbonGraph.place,
        RibbonGraphB.level]
      ring
    refine (coe_copyPath Q.sphereGraph (.inl _) _ _ _).trans ?_
    rw [e]
    refine (Q.thick_arc i _ 1 ⟨by linarith [s.2.2], by linarith⟩).trans
      (congrArg Q.pagePoint (Prod.ext (by simp) ?_))
    simp only
    ring

/-- **The coupon on a component of the link gives it the degree of its slot.** -/
theorem degree_linkTrack (h : 0 < (Q.sphereGraph.legs (finSumFinEquiv (.inr i)) false).length) :
    GGraph.degree φ (GGraph.leg (P := Q.stabilised.toGGraph) (Q.linkTrack i).2 false ⟨0, h⟩) =
      Q.degree (.inr i) := by
  have hpi := Real.pi_pos
  have ht : (5 / 6 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have key : ∀ (a) (_ : (finSumFinEquiv (.inr i), true) = a) (q : RibbonGraphB.unitSquare)
      (hq : q.1 = (1 / 2, 0)) (he : Q.sphereGraph.copyPoint (.inr (finSumFinEquiv (.inr i))) q =
        Q.sphereGraph.copyPoint (.inl a.1) (RibbonGraph.endPlace a.2)),
      GGraph.degree (P := Q.stabilised.toGGraph) φ (p := (Q.linkTrack i).1) (r := a.1)
        (Path.Homotopic.Quotient.trans (Q.linkTrack i).2 (.mk ((Q.sphereGraph.copyPath
          (.inr (finSumFinEquiv (.inr i))) RibbonGraph.centre q).trans
            ((Q.sphereGraph.copyPath (.inl a.1) (RibbonGraph.endPlace a.2)
              RibbonGraph.centre).cast he rfl)))) = Q.degree (.inr i) := by
    rintro _ rfl q hq he
    let γ := (Q.couponPath (.inr i)).trans ((Q.sphereGraph.copyPath
      (.inr (finSumFinEquiv (.inr i))) RibbonGraph.centre q).trans ((Q.sphereGraph.copyPath
        (.inl (finSumFinEquiv (.inr i))) (RibbonGraph.endPlace true)
          (RibbonGraph.place ht)).cast he rfl))
    refine (congrArg (GGraph.degree (P := Q.stabilised.toGGraph) φ (p := (Q.linkTrack i).1))
      (?_ : _ = (Path.Homotopic.Quotient.mk γ).trans (.mk (Q.sphereGraph.copyPath _
        (RibbonGraph.place ht) RibbonGraph.centre)))).trans
          ((MappedGraph.degree_eq_of_circle (P := Q.stabilised) φ ht _).trans ?_)
    · exact mk_trans_of_mk_eq (Q.couponPath (.inr i)) _ (mk_copyPath_cast ..)
    obtain ⟨p, hp, hφ⟩ := Q.meridian (Q.componentSlot i)
    rw [Q.label_componentSlot] at hφ
    refine Eq.trans (congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) ?_)
      (hφ.trans (by simp [strandDegree]))
    let l : Path ((-Complex.I, 0) : ℂ × ℝ) (circle (Q.componentSlot i) (1 / 8) 0, Real.pi / 2) :=
      (Q.descent (.inr i)).trans (Path.segment _ _)
    have hc : circle (Q.componentSlot i) (1 / 8) 0 =
        Q.middle (.inr i) - (1 / 8 : ℝ) * Complex.I := by
      simp [circle, Q.middle_inr]
    have hl : ∀ s, l s ∈ frontNear Q.slots := Path.trans_mem (Q.descent_mem (.inr i))
      (Path.segment_mem_of_convex convex_frontNear
        (Q.mem_frontNear (.inr i) (by norm_num) ⟨le_rfl, by positivity⟩)
        (hc ▸ Q.mem_frontNear (.inr i) (by norm_num) ⟨by positivity, le_rfl⟩))
    have hγ (s : I) : (γ s : sphereBare.W) = Q.pagePoint (l s) := by
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rfl
      · refine (Q.arcPath_apply i hq ht he _).trans (congrArg Q.pagePoint ?_)
        rw [hc]
        ext <;> simp [AffineMap.lineMap_apply]
        ring
    let α : Path x _ := (γ.map Q.stabilised.map.continuous).cast
      (Q.stabilised.map_basepoint _ (Q.linkTrack i).1.2).symm rfl
    refine (mk_eq_of_front (α := α) (l := l) (Q.stabilised.map.comp Q.frontMap) (Q.componentSlot i)
      (fun _ => Q.map_frontMap_of_im) (fun s => ?_) (by simp) hl
      (fun s => congrArg Q.stabilised.map (Subtype.ext (hγ s))) fun s => ?_).symm
    · obtain ⟨h, e⟩ := hp s
      obtain ⟨h', e'⟩ := Q.exists_map_frontMap ⟨(slotLoop (Q.componentSlot i) s, Real.pi / 2),
        .inr ⟨XBraidSurgery.slotLoop_mem (Q.componentSlot i) s, rfl⟩⟩
      exact e.trans e'.symm
    · refine congrArg Q.stabilised.map (Subtype.ext ((Q.thick_arc i _ _ (by norm_num)).trans
        (congrArg Q.pagePoint (Prod.ext ?_ ?_))))
      · simp [circle, Q.middle_inr]
        ring
      · simp only
        ring
  have hl : Q.sphereGraph.legs (finSumFinEquiv (.inr i)) false =
      [(finSumFinEquiv (.inr i), true)] := Q.legs_sphereGraph (.inr i) false
  have hp : ∀ {n : ℕ}, n = 1 → FieldTheoryResults.SurgeryHQFT.portPlace n 0 (1 / 2) = 1 / 2 := by
    rintro _ rfl
    norm_num [FieldTheoryResults.SurgeryHQFT.portPlace]
  exact key _ (List.get_of_eq hl ⟨0, h⟩).symm _ (Prod.ext (hp (congrArg List.length hl)) rfl) _

end FurtherTheory.GraphHQFT.PlainPresentation
