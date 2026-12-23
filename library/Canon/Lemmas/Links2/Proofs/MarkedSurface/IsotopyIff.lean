/-
The isotopy of curve diagrams of the proofs is the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CurveIsotopy
import Canon.Lemmas.Links2.Proofs.MarkedSurface.PushedMulticurve

/-!
# Isotopy of curve diagrams is the official isotopy

During an official isotopy of transverse multicurves the curves may touch the boundary of the
surface or run along it; during an isotopy of the diagrams of the proofs they may not.  Finitely
many pushes inside boxes move all curves off the boundary, and isotopies to isotopies.  So two
diagrams are isotopic in the sense of the proofs exactly if they are officially isotopic.

## Main results

* `Published2.Links.MarkedSurface.exists_isPush_boundary`: the push off the boundary.
* `Published2.Links.MarkedSurface.isIsotopic_iff_toTransverseMulticurve`: the two notions of isotopy
  agree.
-/

noncomputable section

open Set Filter Topology Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface (CurveDiagram BoundaryBox paramDomain innerDomain endParam endVelocity
  curveVelocityWithin)

variable {S : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The curve is an inner curve inside the set `W`: its inner points in `W` lie in the interior of
the surface, and at its ends in `W` it is not tangent to the boundary. -/
structure IsInnerOn (W : Set S.carrier)
    (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) : Prop where
  notMem_boundary : ∀ t ∈ innerDomain (!c.loop), c.toFun t ∈ W → c.toFun t ∉ S.boundary
  endVelocity_ne_zero : c.loop = false → ∀ β, c.toFun (endParam β) ∈ W →
    c.toFun (endParam β) ∈ S.boundary → endVelocity S c.toFun β 0 ≠ 0

/-- Inner curves are inner curves near the boundary. -/
theorem isInnerOn_boundary_iff {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} :
    IsInnerOn S.boundary c ↔ IsInnerCurve c := by
  have hI : ∀ x : S.carrier, (𝓡∂ 2).IsInteriorPoint x ↔ x ∉ S.boundary := fun x =>
    (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht => (hI _).2 fun h => h1 t (Export.mem_innerDomain_iff.2 ht) h h,
      fun hc β hb => ?_⟩
    rw [outward_endParam _ hc]
    exact h2 hc β hb hb
  · rintro ⟨h1, h2⟩
    refine ⟨fun t ht _ => (hI _).1 (h1 t (Export.mem_innerDomain_iff.1 ht)), fun hc β _ hb => ?_⟩
    rw [← outward_endParam _ hc]
    exact h2 hc β hb

/-- A curve pushed inside a box is an inner curve also in the region of the push. -/
theorem IsInnerOn.pushedCurve {W : Set S.carrier} {p : S.carrier} {B : BoundaryBox S p} {b : Bool}
    (hB : IsMarkedBox B b) {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (h : IsInnerOn W c) {u : ℝ} (hu : 0 < u) :
    IsInnerOn (W ∪ boxRegion B b) (pushedCurve c hB u) := by
  refine ⟨fun t ht hW hb => ?_, fun hc β hW hb => ?_⟩
  · have hm := toFun_notMem c t ht
    have hcb : c.toFun t ∈ S.boundary := by_contra fun h' => boxPush_notMem_boundary h' hb
    have hV : c.toFun t ∉ boxRegion B b := fun hV => by
      refine boxPush_notMem_boundary_of_mem hV (fun e => ?_) hu hb
      cases b
      · refine hV.2.ne' ?_
        rw [e, sub_self, norm_zero, pushCutoff_of_le (by norm_num), cond_false]
      · exact hB.coord_ne hm hV.1 rfl e
    have he : boxPush B b u (c.toFun t) = c.toFun t := boxPush_of_notMem hV
    rw [show (MarkedSurface.pushedCurve c hB u).toFun t = c.toFun t from he] at hW
    exact h.notMem_boundary t ht (hW.resolve_right hV) hcb
  · replace hc : c.loop = false := hc
    have hm := toFun_endParam_mem c (by simpa using hc) β
    have he : (MarkedSurface.pushedCurve c hB u).toFun (endParam β) = c.toFun (endParam β) :=
      hB.boxPush_eq hm u
    rw [he] at hW hb
    exact (endVelocity_pushed_ne_zero hB (contMDiffOn_toFun c) (toFun_notMem c)
      (fun t ht => curveVelocityWithin_ne_zero c ht) (by simpa using hc) hm u).2 hb
        (hW.imp (fun h' => h.endVelocity_ne_zero hc β h' hb) fun h' => ⟨hu, h'.1⟩)

/-- Inner curves in a set are inner curves in a smaller set. -/
theorem IsInnerOn.mono {V W : Set S.carrier}
    {c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} (h : IsInnerOn W c)
    (hVW : V ⊆ W) : IsInnerOn V c :=
  ⟨fun t ht hV => h.1 t ht (hVW hV), fun hc β hV => h.2 hc β (hVW hV)⟩

/-- An isotopy of numbered official curves. -/
def IsCurveIsotopy {n : ℕ} (G : Fin n → unitInterval →
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) : Prop :=
  (∀ i, MarkedCurve.IsRegularHomotopy (G i)) ∧
    ∀ s, Skein.IsTransverseMulticurve (Finset.univ.val.map fun i => G i s)

/-- Curves that do not move are an isotopy. -/
theorem isCurveIsotopy_const {n : ℕ}
    {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
    (h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) :
    IsCurveIsotopy fun i _ => c i :=
  ⟨fun i => ⟨fun _ => rfl, (c i).2.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => h⟩

/-- **A push off the boundary** in the set `V`: a way to move curves, by injective maps of the
surface that depend on the time, which moves nothing at time zero, moves isotopies to isotopies, and
at positive times makes every curve an inner curve in `V`, without spoiling this elsewhere. -/
structure IsPush (V : Set S.carrier)
    (P : ℝ → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) →
      MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) : Prop where
  time_zero : ∀ c, P 0 c = c
  toFun_eq_iff : ∀ {u c c' t t'}, (P u c).toFun t = (P u c').toFun t' ↔ c.toFun t = c'.toFun t'
  isCurveIsotopy : ∀ {n : ℕ} {G : Fin n → unitInterval → _} {u : ℝ → ℝ}, IsCurveIsotopy G →
    ContDiff ℝ ∞ u → IsCurveIsotopy fun i s => P (u s) (G i s)
  isInnerOn : ∀ {W c u}, IsInnerOn W c → 0 < u → IsInnerOn (W ∪ V) (P u c)

/-- The push inside a box. -/
theorem isPush_pushedCurve {p : S.carrier} {B : BoundaryBox S p} {b : Bool}
    (hB : IsMarkedBox B b) : IsPush (boxRegion B b) fun u c => pushedCurve c hB u where
  time_zero _ := Subtype.ext (Prod.ext rfl (funext fun _ => boxPush_time_zero))
  toFun_eq_iff := injective_boxPush.eq_iff
  isCurveIsotopy hG hu := ⟨fun i => isRegularHomotopy_pushedCurve hB (hG.1 i) hu,
    fun s => isTransverseMulticurve_pushedCurve hB _ (hG.2 s)⟩
  isInnerOn h hu := h.pushedCurve hB hu

/-- **The push off the boundary.** -/
theorem exists_isPush_boundary (S : Canon.MarkedSurface) : ∃ P, IsPush S.boundary P := by
  have hc : IsCompact S.boundary := ((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact
  refine hc.induction_on ⟨fun _ c => c, fun _ => rfl, .rfl, fun hG _ => hG, fun h _ => ?_⟩
    (fun V V' hV ⟨P, h⟩ => ⟨P, h.1, h.2, h.3, fun hW hu => ?_⟩)
    (fun V V' ⟨P, h⟩ ⟨P', h'⟩ => ⟨fun u c => P' u (P u c), fun c => ?_, h'.2.trans h.2,
      fun hG hu => h'.3 (h.3 hG hu) hu, fun hW hu => ?_⟩) fun p hp => ?_
  · rwa [union_empty]
  · exact (h.4 hW hu).mono (union_subset_union_right _ hV)
  · rw [h.1, h'.1]
  · rw [← union_assoc]
    exact h'.4 (h.4 hW hu) hu
  · obtain ⟨B, b, hB⟩ : ∃ (B : BoundaryBox S p) (b : Bool), IsMarkedBox B b := by
      by_cases hm : p ∈ S.marked
      · obtain ⟨B, hB⟩ := Canon.MarkedSurface.exists_boundaryBox hp
          (S.marked.finite_toSet.subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
            (by simp)
        refine ⟨B, true, fun x hx => ⟨fun h => ⟨rfl, by_contra fun hne => hB hx ⟨h, hne⟩⟩, ?_⟩⟩
        rintro ⟨-, rfl⟩
        exact hm
      · obtain ⟨B, hB⟩ := Canon.MarkedSurface.exists_boundaryBox hp
          S.marked.finite_toSet.isClosed.isOpen_compl hm
        exact ⟨B, false, fun x hx => ⟨fun h => absurd h (hB hx), by simp⟩⟩
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (isOpen_boxRegion.mem_nhds mem_boxRegion), _,
      isPush_pushedCurve hB⟩

namespace IsPush

variable {P : ℝ → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier) →
    MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)} (hP : IsPush S.boundary P)
  {n m : ℕ} {c : Fin n → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}
  {c' : Fin m → MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)}

include hP

/-- At positive times pushed curves are inner curves. -/
theorem isInnerCurve (c : MarkedCurve (𝓡∂ 2) S.carrier (S.marked : Set S.carrier)) {u : ℝ}
    (hu : 0 < u) : IsInnerCurve (P u c) := by
  have h : IsInnerOn ∅ c := ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩
  exact isInnerOn_boundary_iff.1 (empty_union S.boundary ▸ hP.isInnerOn h hu)

/-- Pushed curves are a transverse multicurve in the sense of the proofs. -/
theorem isTransverseMulticurve (h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) :
    Canon.MarkedSurface.IsTransverseMulticurve S (fun i => !(P 1 (c i)).loop)
      fun i => (P 1 (c i)).toFun :=
  (isTransverseMulticurve_iff fun i => P 1 (c i)).2
    ⟨(hP.isCurveIsotopy (isCurveIsotopy_const h) (u := fun _ => 1) contDiff_const).2 0,
      fun _ => hP.isInnerCurve _ one_pos⟩

/-- The diagram of the pushed curves. -/
def diagram (hP : IsPush S.boundary P)
    (h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) : CurveDiagram S :=
  ⟨n, _, _, hP.isTransverseMulticurve h⟩

/-- **Pushes respect isotopy.** -/
theorem isIsotopic_diagram {h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)}
    {h' : Skein.IsTransverseMulticurve (Finset.univ.val.map c')}
    (hi : TransverseMulticurve.IsIsotopic ⟨_, h⟩ ⟨_, h'⟩) :
    (hP.diagram h).IsIsotopic (hP.diagram h') := by
  obtain ⟨e, G, hG, hT⟩ := isIsotopic_map_iff.1 hi
  have h1 := hP.isCurveIsotopy ⟨fun i => (hG i).1, hT⟩ (u := fun _ => 1) contDiff_const
  refine isIsotopic_of_isInnerCurve e (fun i s => P 1 (G i s)) (fun i => ⟨h1.1 i, ?_, ?_⟩) h1.2
    fun i s => hP.isInnerCurve _ one_pos
  · rw [(hG i).2.1]
    exact (congrFun (toMarkedCurve_mk (hP.isTransverseMulticurve h)) i).symm
  · rw [show toMarkedCurve (hP.diagram h') = _ from toMarkedCurve_mk (hP.isTransverseMulticurve h')]
    exact (hG i).2.2.imp (fun e => funext fun t => hP.toFun_eq_iff.2 (congrFun e t))
      fun e => funext fun t => hP.toFun_eq_iff.2 (congrFun e t)

/-- A diagram of the proofs is isotopic to the diagram of its pushed curves. -/
theorem isIsotopic_diagram_toMarkedCurve (D : CurveDiagram S) :
    D.IsIsotopic (hP.diagram (toTransverseMulticurve D).transverse) := by
  have hD := isTransverseMulticurve_toMarkedCurve D
  have h1 := hP.isCurveIsotopy (isCurveIsotopy_const hD.1) (u := id) contDiff_id
  refine isIsotopic_of_isInnerCurve (Equiv.refl _) (fun i s => P s (toMarkedCurve D i))
    (fun i => ⟨h1.1 i, hP.time_zero _, .inl ?_⟩) h1.2 fun i s => ?_
  · exact congrArg MarkedCurve.toFun
      (congrFun (toMarkedCurve_mk (hP.isTransverseMulticurve hD.1)) i).symm
  · rcases s.2.1.eq_or_lt with hs | hs
    · rw [← hs, hP.time_zero]
      exact hD.2 i
    · exact hP.isInnerCurve _ hs

/-- An official multicurve is officially isotopic to the diagram of its pushed curves. -/
theorem isIsotopic_toTransverseMulticurve
    (h : Skein.IsTransverseMulticurve (Finset.univ.val.map c)) :
    TransverseMulticurve.IsIsotopic ⟨_, h⟩ (toTransverseMulticurve (hP.diagram h)) := by
  have h1 := hP.isCurveIsotopy (isCurveIsotopy_const h) (u := id) contDiff_id
  exact isIsotopic_map_iff.2 ⟨Equiv.refl _, fun i s => P s (c i), fun i => ⟨h1.1 i,
    hP.time_zero _, .inl (congrArg MarkedCurve.toFun
      (congrFun (toMarkedCurve_mk (hP.isTransverseMulticurve h)) i).symm)⟩, h1.2⟩

end IsPush

/-- **Isotopy of curve diagrams.**  Two curve diagrams of the proofs are isotopic exactly if their
official transverse multicurves are isotopic. -/
theorem isIsotopic_iff_toTransverseMulticurve {D D' : CurveDiagram S} :
    D.IsIsotopic D' ↔ (toTransverseMulticurve D).IsIsotopic (toTransverseMulticurve D') := by
  refine ⟨isIsotopic_toTransverseMulticurve, fun h => ?_⟩
  obtain ⟨P, hP⟩ := exists_isPush_boundary S
  exact ((hP.isIsotopic_diagram_toMarkedCurve D).trans _ _ _ (hP.isIsotopic_diagram h)).trans
    _ _ _ ((hP.isIsotopic_diagram_toMarkedCurve D').symm)

end Published2.Links.MarkedSurface
