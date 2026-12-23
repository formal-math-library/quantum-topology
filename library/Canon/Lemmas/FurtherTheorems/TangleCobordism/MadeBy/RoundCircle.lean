/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Static

/-!
# A circle in a region of the plane

Two marked links agree off a region of the plane.  One of them may miss the region, or it may have
one component there, without crossings and with one mark.  This file counts what is not matched.

## Main results

* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.hasInside_zero`: everything is matched.
* `FurtherTheorems.TangleCobordism.MarkedLinksAgreeOff.hasInside_circle`: one mark and the arc from it
  to itself are not matched.
-/

open Set Diagram KhovanovRozansky

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y} {ι ι' : Type*}

section Marking

variable {m : LinkMarking X} {m' : LinkMarking Y} {τ : m.MarkVar ≃. m'.MarkVar}

/-- The matching given by marks, read from the second diagram to the first. -/
theorem symm_ofMarks : (ofMarks τ).symm = ofMarks τ.symm := by
  have h : (matchEnds τ).symm = matchEnds τ.symm := by
    refine PEquiv.ext fun r => Option.ext fun s => ?_
    rw [← Option.mem_def, ← Option.mem_def, PEquiv.mem_iff_mem, mem_matchEnds, mem_matchEnds]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1.flip.imp fun _ _ => τ.mem_iff_mem.2, fun h3 => h2 ?_⟩
      rwa [← List.length_eq_zero_iff, h1.length_eq, List.length_eq_zero_iff]
    · rintro ⟨h1, h2⟩
      refine ⟨h1.flip.imp fun _ _ => τ.mem_iff_mem.1, fun h3 => h2 ?_⟩
      rwa [← List.length_eq_zero_iff, h1.length_eq, List.length_eq_zero_iff]
  show (⟨m', m, (matchEnds τ).symm, τ.symm⟩ : DiscMatching Y X) = ⟨m', m, matchEnds τ.symm, τ.symm⟩
  rw [h]

/-- If only marks inside are ends of tensor factors inside, the boundary marks are ends of one piece
inside at most. -/
theorem hasDistinctBoundary_ofMarks
    (h : ∀ r, matchEnds τ r = none → ∀ x ∈ m.ends r, τ x = none) :
    (ofMarks τ).HasDistinctBoundary := fun x hx r _ hr _ _ _ hi _ =>
  absurd (h r hr x (List.mem_of_getElem? hi)) hx

end Marking

section Disc

variable {c : EuclideanSpace ℝ (Fin 2)} {r h ρ : ℝ}

/-- Over the closed disc with centre `c` and radius `r` the link of the frame `F` is a circle at the
height `h`, with centre `c` and with `ρ` the square of its radius. -/
def IsCircleOver (F : Knot.Frame X) (c : EuclideanSpace ℝ (Fin 2)) (r h ρ : ℝ) : Prop :=
  ∀ x, vertProj x ∈ Metric.closedBall c r →
    (x ∈ F.link.carrier ↔ x 2 = h ∧ ‖vertProj x - c‖ ^ 2 = ρ)

namespace IsCircleOver

/-- The points of the link over the disc are points of the circle. -/
theorem linkPoint (hF : IsCircleOver F c r h ρ) {x : CirclePoint F.n}
    (hx : planePoint F x ∈ Metric.closedBall c r) :
    linkPoint F x 2 = h ∧ ‖planePoint F x - c‖ ^ 2 = ρ := by
  have h1 : TangleCobordism.linkPoint F x ∈ F.link.carrier := by
    obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
    exact mem_iUnion.2 ⟨i, s, (linkPoint_circlePoint F i s).symm⟩
  rw [← vertProj_linkPoint] at hx ⊢
  exact (hF _ hx).1 h1

/-- There is no crossing over the disc. -/
theorem dartPoint_notMem (hF : IsCircleOver F c r h ρ) (d : X.1.Dart) :
    F.dartPoint d ∉ Metric.closedBall c r := by
  intro hd
  have h1 := dartPoint_eq_of_fst_eq F (d := X.1.rot d) (e := d) rfl
  have h2 := hd
  rw [← h1, ← planePoint_dartPoint] at h2
  rw [← planePoint_dartPoint] at hd
  rw [← planePoint_dartPoint, ← planePoint_dartPoint, ← vertProj_linkPoint,
    ← vertProj_linkPoint] at h1
  have h3 := linkPoint_injective F (eq_of_vertProj_eq_of_apply_two_eq h1
    ((hF.linkPoint h2).1.trans (hF.linkPoint hd).1.symm))
  exact PD.marking_not_sameParam F.isMarking.1 F.isMarking.2.1 d.1 d.2
    (circlePoint_eq_iff.1 h3.symm)

/-- The circle is a component of the link. -/
theorem exists_component (hF : IsCircleOver F c r h ρ) (hρ : 0 < ρ) (hr : 0 < r)
    (hρr : ρ < r ^ 2) : ∃ i, (∀ x, planePoint F x ∈ Metric.closedBall c r → x.1 = i) ∧
      ∀ t, F.diagram i t ∈ Metric.ball c r := by
  have hR : √ρ < r := (Real.sqrt_lt' hr).2 hρr
  let lift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z 0, z 1, h]
  have hlift : Continuous lift := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k
    exacts [PiLp.continuous_apply 2 _ 0, PiLp.continuous_apply 2 _ 1, continuous_const])
  have hproj : ∀ z, vertProj (lift z) = z := fun z => by
    ext k
    fin_cases k <;> simp [lift, vertProj]
  have hball : ∀ z ∈ Metric.sphere c √ρ, z ∈ Metric.ball c r := fun z hz => by
    rw [Metric.mem_ball, Metric.mem_sphere.1 hz]
    exact hR
  have hne : (Metric.sphere c √ρ).Nonempty := NormedSpace.sphere_nonempty.2 (Real.sqrt_nonneg ρ)
  obtain ⟨i, hi⟩ := exists_subset_range_component F.link (A := lift '' Metric.sphere c √ρ)
    ((isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) c √ρ).image _ hlift.continuousOn)
    (hne.image _) (by
      rintro _ ⟨z, hz, rfl⟩
      refine (hF _ (by rw [hproj]; exact Metric.ball_subset_closedBall (hball z hz))).2 ⟨rfl, ?_⟩
      rw [hproj, ← dist_eq_norm, Metric.mem_sphere.1 hz, Real.sq_sqrt hρ.le])
  have hsphere : ∀ {z : EuclideanSpace ℝ (Fin 2)}, ‖z - c‖ ^ 2 = ρ → z ∈ Metric.sphere c √ρ :=
    fun {z} hz => by rw [Metric.mem_sphere, dist_eq_norm, ← hz, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨i, fun x hx => ?_, fun t => ?_⟩
  · obtain ⟨h1, h2⟩ := hF.linkPoint hx
    obtain ⟨t, ht⟩ := hi ⟨_, hsphere h2, rfl⟩
    have h3 : circlePoint i t = x := linkPoint_injective F ((linkPoint_circlePoint F i t).trans
      (ht.trans (eq_of_vertProj_eq_of_apply_two_eq
        ((hproj _).trans (vertProj_linkPoint F x).symm) h1.symm)))
    exact (congrArg Sigma.fst h3).symm
  · refine IsPreconnected.subset_left_of_subset_union Metric.isOpen_ball
      (Metric.isClosed_closedBall (x := c) (ε := r)).isOpen_compl
      (disjoint_compl_right.mono_left Metric.ball_subset_closedBall) ?_ ?_
      (isPreconnected_range (F.diagram.contDiff i).continuous) ⟨t, rfl⟩
    · rintro _ ⟨u, rfl⟩
      by_cases hu : F.diagram i u ∈ Metric.closedBall c r
      · rw [← planePoint_circlePoint] at hu ⊢
        exact Or.inl (hball _ (hsphere (hF.linkPoint hu).2))
      · exact Or.inr hu
    · obtain ⟨z, hz⟩ := hne
      obtain ⟨u, hu⟩ := hi ⟨z, hz, rfl⟩
      refine ⟨z, ⟨u, ?_⟩, hball z hz⟩
      rw [F.isProjectionOf.1, hu, hproj]

end IsCircleOver

end Disc

namespace MarkedLinksAgreeOff

variable [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement F) ι}
  {M' : PlacedMarks (framePlacement G) ι'} {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {U V : Set (EuclideanSpace ℝ (Fin 2))}

/-- An arc in the region has a point there. -/
theorem exists_planePoint_mem {S : Set (CirclePoint F.n)} {x y : CirclePoint F.n}
    (h : Runs (planePoint F ⁻¹' Vᶜ ∪ S) x y) : ∃ z, planePoint F z ∈ V := by
  obtain ⟨δ, hδ, -, h⟩ := h
  have h1 := h (δ / 2) ⟨by linarith, by linarith⟩
  rw [mem_union, not_or, mem_preimage, mem_compl_iff, not_not] at h1
  exact ⟨_, h1.1⟩

/-- If the first link misses the region, all its marks, arcs and crossings are matched. -/
theorem hasInside_zero (h : MarkedLinksAgreeOff M M' τ U V) (hF : ∀ x, planePoint F x ∉ V) :
    (ofMarks τ).HasInside 0 0 0 ∧ (ofMarks τ).HasDistinctBoundary := by
  have hc := h.matchEnds_inl_ne_none fun d => planePoint_dartPoint F d ▸ hF _
  have ha : ∀ a, matchEnds τ (Sum.inr (Sum.inl a)) ≠ none := fun a h1 =>
    (exists_planePoint_mem (h.runs_of_eq_none h1).1).elim hF
  have hm : ∀ x, τ x ≠ none := fun x => by
    obtain ⟨x', h1⟩ := h.exists_mem x (hF _)
    rw [Option.mem_def.1 h1]
    exact Option.some_ne_none _
  refine ⟨⟨?_, ?_, ?_⟩, hasDistinctBoundary_ofMarks ?_⟩
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun c => hc c.1 c.2⟩)
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun a => ha a.1 a.2⟩)
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun x => hm x.1 x.2⟩)
  · rintro (c | a | k) hr x hx
    · exact absurd hr (hc c)
    · exact absurd hr (ha a)
    · simp [LinkMarking.ends] at hx

/-- If the first link has one component in the region, without crossings and with one mark, this
mark and the arc from it to itself are not matched, but everything else is. -/
theorem hasInside_circle (h : MarkedLinksAgreeOff M M' τ U V) {i : Fin F.n}
    (hi : ∀ x, planePoint F x ∈ U → x.1 = i) (hV : ∀ t, F.diagram i t ∈ V)
    (hc : ∀ d, F.dartPoint d ∉ V)
    (h1 : ∃! x, planePoint F (M.mark (M.linkIndex x)) ∈ V) :
    (ofMarks τ).HasInside 0 1 1 ∧ (ofMarks τ).HasDistinctBoundary := by
  have hc' := h.matchEnds_inl_ne_none hc
  obtain ⟨x, hx, hx'⟩ := h1
  have hUV : ∀ y, planePoint F y ∈ U → planePoint F y ∈ V := fun y hy => by
    obtain ⟨j, t, rfl⟩ := exists_circlePoint_eq y
    obtain rfl : j = i := hi _ hy
    rw [planePoint_circlePoint]
    exact hV t
  have hm : ∀ y, τ y = none ↔ y = x := fun y => by
    constructor
    · intro hy
      by_contra hne
      obtain ⟨y', h1⟩ := h.exists_mem y fun h1 => hne (hx' y h1)
      rw [hy] at h1
      exact Option.not_mem_none _ h1
    · rintro rfl
      exact Option.eq_none_iff_forall_not_mem.2 fun y' hy' => ((h.mem_iff _ _).1 hy').2 hx
  have ha : ∀ a, matchEnds τ (Sum.inr (Sum.inl a)) = none ↔
      M.linkMarking.linkArcs.get a = (x, x) := fun a => by
    constructor
    · intro h1
      obtain ⟨-, h2, h3⟩ := h.runs_of_eq_none h1
      exact Prod.ext (hx' _ (hUV _ h2)) (hx' _ (hUV _ h3))
    · intro h1
      refine Option.eq_none_iff_forall_not_mem.2 fun r hr => ?_
      have h2 : List.Forall₂ (fun y y' => y' ∈ τ y) [_, _] _ := (mem_matchEnds.1 hr).1
      rw [h1] at h2
      obtain ⟨y, -, h3, -⟩ := List.forall₂_cons_left_iff.1 h2
      rw [(hm x).2 rfl] at h3
      exact Option.not_mem_none _ h3
  obtain ⟨j, t, ht⟩ := exists_circlePoint_eq (M.mark (M.linkIndex x))
  obtain rfl : j = i := hi (circlePoint j t) (ht ▸ h.subset hx)
  obtain ⟨a, ha'⟩ : ∃ a, M.linkMarking.linkArcs.get a = (x, x) := by
    refine List.mem_iff_get.1 (M.mem_linkArcs_iff_runs.2 ⟨2 * Real.pi, Real.two_pi_pos, ?_, ?_⟩)
    · rw [← ht, vadd_circlePoint, circlePoint_eq_iff]
      exact ⟨rfl, 1, by push_cast; ring⟩
    · intro θ hθ hS
      have h2 : planePoint F (θ +ᵥ M.mark (M.linkIndex x)) ∈ V := by
        rw [← ht, vadd_circlePoint, planePoint_circlePoint]
        exact hV _
      rcases hS with ⟨d | p, hd⟩ | ⟨k, hk⟩
      · rw [← hd] at h2
        exact hc d (planePoint_dartPoint F d ▸ h2)
      · exact isEmptyElim p
      · obtain ⟨y, rfl⟩ := M.linkIndex.surjective k
        rw [← hk] at h2
        rw [hx' y h2, ← ht, vadd_circlePoint, circlePoint_eq_iff] at hk
        obtain ⟨-, k, hk⟩ := hk
        have h3 : (-1 : ℝ) < k := by
          by_contra h3
          nlinarith [hθ.2, Real.two_pi_pos]
        have h4 : (k : ℝ) < 0 := by
          by_contra h4
          nlinarith [hθ.1, Real.two_pi_pos]
        have h5 : (-1 : ℤ) < k := by exact_mod_cast h3
        have h6 : k < 0 := by exact_mod_cast h4
        omega
  refine ⟨⟨?_, ?_, ?_⟩, hasDistinctBoundary_ofMarks ?_⟩
  · exact Nat.card_eq_zero.2 (Or.inl ⟨fun c => hc' c.1 c.2⟩)
  · refine Nat.card_eq_one_iff_exists.2 ⟨⟨a, (ha a).2 ha'⟩, fun b => Subtype.ext ?_⟩
    exact List.nodup_iff_injective_get.1
      (List.Nodup.of_map _ (nodup_map_fst_arcs M.linkMarking (linkOrientation X.1 X.2)))
      (((ha _).1 b.2).trans ha'.symm)
  · exact Nat.card_eq_one_iff_exists.2 ⟨⟨x, (hm x).2 rfl⟩, fun y => Subtype.ext ((hm _).1 y.2)⟩
  · rintro (c | a | k) hr y hy
    · exact absurd hr (hc' c)
    · have h2 : y ∈ [_, _] := hy
      rw [(ha a).1 hr] at h2
      simpa [hm] using h2
    · simp [LinkMarking.ends] at hy

end MarkedLinksAgreeOff

end FurtherTheorems.TangleCobordism
