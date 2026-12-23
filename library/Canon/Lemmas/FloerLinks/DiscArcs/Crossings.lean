/-
The crossings of a drawing in a disc are the double points of the arcs of its link there.
-/
import Canon.Lemmas.FloerLinks.DiscArcs.Basic
import Canon.Lemmas.FloerLinks.DiscArcs.Orientation

/-!
# Crossings of a drawing in a disc

The crossings that a drawing in a disc numbers from `m` on are over the double points of the arcs
of its link, one over each, the over segment placed on the arc of the higher point.  The order of
the branches along an arc is that of their parameters, and the determinant of the segments at a
crossing has the sign of that of the velocities of the shadows.

## Main definitions

* `FloerLinks.DiscArcs.arcDoubles`: the double points of the arcs, over first.
* `FloerLinks.DiscArcs.CrossesAt`: a crossing of the drawing is at such a double point.

## Main results

* `FloerLinks.DiscArcs.IsDrawnArcs.exists_crossesAt`, `exists_crossing_of_mem`: crossings in
  the disc and double points of the arcs correspond.
* `FloerLinks.DiscArcs.IsDrawnArcs.ncard_inside`: they are as many.
* `FloerLinks.DiscArcs.IsDrawnArcs.det_pos_iff`: the signs.
-/

noncomputable section

open Set Filter GlFoam FoamCat
open scoped Manifold ContDiff Topology

open Diagram.PlaneDiagram (onArc_of_mem)
open FoamCat.DrawingCode (IsTracing IsDouble)

namespace FloerLinks.DiscArcs

variable {n a : ℕ}

/-- The double points of the projection on the arcs, the higher parameter first. -/
def arcDoubles (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (I : Fin a → Fin n) (lo hi : Fin a → ℝ) : Set ((Fin a × ℝ) × Fin a × ℝ) :=
  {y | y.1.2 ∈ Icc (lo y.1.1) (hi y.1.1) ∧ y.2.2 ∈ Icc (lo y.2.1) (hi y.2.1) ∧
    planeProj (L (I y.1.1) y.1.2) = planeProj (L (I y.2.1) y.2.2) ∧
    L (I y.2.1) y.2.2 2 < L (I y.1.1) y.1.2 2}

/-- The velocity of the shadow of a component. -/
def shadowVelocity (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : ℝ × ℝ :=
  deriv (fun v => planeProj (L i v)) t

/-- The determinant of the shadows at a double point of the arcs. -/
def arcDet (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (I : Fin a → Fin n) (y : (Fin a × ℝ) × Fin a × ℝ) : ℝ :=
  det2 (shadowVelocity L (I y.1.1) y.1.2) (shadowVelocity L (I y.2.1) y.2.2)

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- The shadow of a component is smooth. -/
theorem contDiff_planeProj_apply (i : Fin n) : ContDiff ℝ ∞ fun v => planeProj (L i v) :=
  ((contDiff_piLp_apply 2 (i := (0 : Fin 3))).comp (L.contDiff i)).prodMk
    ((contDiff_piLp_apply 2 (i := (1 : Fin 3))).comp (L.contDiff i))

/-- The shadow has its velocity as derivative. -/
theorem hasStrictDerivAt_planeProj (i : Fin n) (t : ℝ) :
    HasStrictDerivAt (fun v => planeProj (L i v)) (shadowVelocity L i t) t :=
  (contDiff_planeProj_apply i).hasStrictDerivAt (by simp)

/-- A regular projection has transversal shadows at the double points of the arcs. -/
theorem arcDet_ne_zero (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L)
    {y : (Fin a × ℝ) × Fin a × ℝ} (hy : y ∈ arcDoubles L I lo hi) : arcDet L I y ≠ 0 := by
  obtain ⟨P, hP, -⟩ := hP
  have hcoord : ∀ i t, shadowVelocity L i t = (deriv (P i) t 0, deriv (P i) t 1) := fun i t => by
    have h : HasDerivAt (P i) (deriv (P i) t) t :=
      (((P.contDiff i).differentiable (by simp)) t).hasDerivAt
    have h' : ∀ k : Fin 2, HasDerivAt (fun v => P i v k) (deriv (P i) t k) t := fun k => by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h
    have e : (fun v => planeProj (L i v)) = fun v => (P i v 0, P i v 1) := funext fun v => by
      rw [hP]
      simp [planeProj, Diagram.vertProj]
    rw [shadowVelocity, e]
    exact ((h' 0).prodMk (h' 1)).deriv
  obtain ⟨-, -, he, hlt⟩ := hy
  have hne := Diagram.planeDet_ne_zero_of_linearIndependent (P.transversal (i := I y.1.1)
    (j := I y.2.1) (s := y.1.2) (t := y.2.2) ?_ ?_)
  · simpa [arcDet, hcoord, det2, Diagram.planeDet] using hne
  · rw [hP, hP]
    simp only [planeProj, Prod.mk.injEq] at he
    ext k
    fin_cases k <;> simp [Diagram.vertProj, he.1, he.2]
  · intro hs
    obtain ⟨he', k, hk⟩ := hs
    rw [he', show y.1.2 = y.2.2 + k * (2 * Real.pi) by linarith] at hlt
    rw [(L.periodic (I y.2.1)).int_mul k y.2.2] at hlt
    exact lt_irrefl _ hlt

variable {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {comp : Fin D.numEdges → Fin n}
  {u : Fin D.numEdges → ℝ → ℝ} {U : Set (ℝ × ℝ)} {m : ℕ}

/-- The crossing is at the double point of the arcs: its segments are placed on the two arcs and
meet at its parameters. -/
def CrossesAt (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (comp : Fin D.numEdges → Fin n) (u : Fin D.numEdges → ℝ → ℝ) (I : Fin a → Fin n)
    (lo hi : Fin a → ℝ) (c : Fin D.numCrossings) (y : (Fin a × ℝ) × Fin a × ℝ) : Prop :=
  ∃ x x' s s', StartsAt L comp u I lo hi y.1.1 x (D.overEdge c) ∧
    StartsAt L comp u I lo hi y.2.1 x' (D.underEdge c) ∧ s ∈ Ioo (0 : ℝ) 1 ∧ s' ∈ Ioo (0 : ℝ) 1 ∧
    AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s =
      AffineMap.lineMap (D.tail (D.underEdge c)) (D.head (D.underEdge c)) s' ∧
    y.1.2 = x + (u (D.overEdge c) s - u (D.overEdge c) 0) ∧
    y.2.2 = x' + (u (D.underEdge c) s' - u (D.underEdge c) 0)

namespace IsDrawnArcs

variable (H : IsDrawnArcs D L h comp u U m I lo hi)
include H

/-- Of a double point of the projection the arcs know one pair only. -/
theorem eq_of_planeProj_eq {y y' : (Fin a × ℝ) × Fin a × ℝ} (hy : y ∈ arcDoubles L I lo hi)
    (hy' : y' ∈ arcDoubles L I lo hi)
    (e : planeProj (L (I y.1.1) y.1.2) = planeProj (L (I y'.1.1) y'.1.2)) : y = y' := by
  obtain ⟨h1, h2, he, hlt⟩ := hy
  obtain ⟨h1', h2', he', hlt'⟩ := hy'
  have hne : L (I y.1.1) y.1.2 ≠ L (I y.2.1) y.2.2 := fun h => by
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have two : ∀ z ∈ L.carrier, planeProj (L (I y.1.1) y.1.2) = planeProj z →
      z = L (I y.1.1) y.1.2 ∨ z = L (I y.2.1) y.2.2 := fun z hz ez =>
    DrawingCode.eq_or_eq_of_double H.tracing.draws.2.1 (mem_iUnion.2 ⟨_, _, rfl⟩)
      (mem_iUnion.2 ⟨_, _, rfl⟩) hz hne he ez
  rcases two _ (mem_iUnion.2 ⟨_, _, rfl⟩) e with a₁ | a₁ <;>
    rcases two (L (I y'.2.1) y'.2.2) (mem_iUnion.2 ⟨_, _, rfl⟩) (e.trans he') with a₂ | a₂
  · rw [a₁, a₂] at hlt'
    exact absurd hlt' (lt_irrefl _)
  · obtain ⟨q, v⟩ := H.arcs.eq_of_apply_eq h1' h1 a₁
    obtain ⟨q', v'⟩ := H.arcs.eq_of_apply_eq h2' h2 a₂
    exact Prod.ext (Prod.ext q.symm v.symm) (Prod.ext q'.symm v'.symm)
  · rw [a₁, a₂] at hlt'
    exact absurd hlt (not_lt.2 hlt'.le)
  · rw [a₁, a₂] at hlt'
    exact absurd hlt' (lt_irrefl _)

/-- **A crossing of the disc is at a double point of the arcs.** -/
theorem exists_crossesAt {c : Fin D.numCrossings} (hc : m ≤ (c : ℕ)) :
    ∃ y ∈ arcDoubles L I lo hi, CrossesAt L comp u I lo hi c y := by
  obtain ⟨ho, hu⟩ := H.fits.2.2.2 c hc
  obtain ⟨q, x, hx⟩ := H.exists_startsAt ho
  obtain ⟨q', x', hx'⟩ := H.exists_startsAt hu
  obtain ⟨p, hp, hp'⟩ := (D.crosses c).2
  rw [openSegment_eq_image_lineMap] at hp hp'
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨s', hs', he⟩ := hp'
  refine ⟨((q, x + (u (D.overEdge c) s - u (D.overEdge c) 0)), q',
    x' + (u (D.underEdge c) s' - u (D.underEdge c) 0)), ⟨?_, ?_, ?_, ?_⟩,
    x, x', s, s', hx, hx', hs, hs', he.symm, rfl, rfl⟩
  · exact hx.mem_Icc (H.param_mem _ (Ioo_subset_Icc_self hs))
  · exact hx'.mem_Icc (H.param_mem _ (Ioo_subset_Icc_self hs'))
  · dsimp only
    rw [← hx.apply_eq, ← hx'.apply_eq, H.tracing.proj _ _ (Ioo_subset_Icc_self hs),
      H.tracing.proj _ _ (Ioo_subset_Icc_self hs'), he]
  · dsimp only
    rw [← hx.apply_eq, ← hx'.apply_eq]
    exact H.tracing.over c s (Ioo_subset_Icc_self hs) s' (Ioo_subset_Icc_self hs') he.symm

/-- A crossing whose point is in the disc is numbered from `m` on. -/
theorem le_of_crossPoint {c : Fin D.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) (hpU : p ∈ U) : m ≤ (c : ℕ) := by
  by_contra hlt
  have hemp := H.fits.2.2.1 c (not_le.1 hlt)
  obtain ⟨q, hq, hq1, hq2, -⟩ := Placement.exists_crossPoint c
  obtain rfl := Placement.crossPoint_unique hp hq
  by_cases hin : InDisc D U (D.overEdge c)
  · refine eq_empty_iff_forall_notMem.1 hemp p ⟨?_, ?_⟩
    · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (mem_insert _ _))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_insert _ _))) hp.1
    · exact H.convex.openSegment_subset hin.1 hin.2 (D.tail_ne_head _)
        (mem_openSegment_of_ne_left_right (Ne.symm hq1) (Ne.symm hq2) hp.1)
  · rcases H.isCleanRim _ hin p hp.1 hpU with ⟨e, -⟩ | ⟨e, -⟩
    exacts [hq1 e, hq2 e]

/-- **A double point of the arcs has a crossing of the disc.** -/
theorem exists_crossing_of_mem {y : (Fin a × ℝ) × Fin a × ℝ} (hy : y ∈ arcDoubles L I lo hi) :
    ∃ c : Fin D.numCrossings, m ≤ (c : ℕ) ∧ CrossesAt L comp u I lo hi c y := by
  obtain ⟨h1, -, he, hlt⟩ := id hy
  obtain ⟨⟨c, l⟩, hx⟩ := H.tracing.exists_eq_strandPoint (y := L (I y.1.1) y.1.2)
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, L (I y.2.1) y.2.2, mem_iUnion.2 ⟨_, _, rfl⟩,
      fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, he.symm⟩
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  have hproj : planeProj (L (I y.1.1) y.1.2) = h p :=
    hx ▸ H.tracing.planeProj_strandPoint (c, l) hp
  have hpU : p ∈ U := by
    rw [← h.injective.mem_set_image, ← hproj]
    exact (H.arcs.closed_iff _ _).2 ⟨y.1.1, onArc_of_mem h1⟩
  have hc := H.le_of_crossPoint hp hpU
  obtain ⟨y', hy', hcy⟩ := H.exists_crossesAt hc
  refine ⟨c, hc, ?_⟩
  obtain ⟨x, -, s, s', hxo, -, hs, hs', hline, e1, -⟩ := id hcy
  have hpt : AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s = p := by
    refine Placement.crossPoint_unique ⟨?_, ?_⟩ hp
    · rw [segment_eq_image_lineMap]; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    · rw [hline, segment_eq_image_lineMap]; exact ⟨s', Ioo_subset_Icc_self hs', rfl⟩
  rwa [H.eq_of_planeProj_eq hy hy' (by
    rw [hproj, e1, ← hxo.apply_eq, H.tracing.proj _ _ (Ioo_subset_Icc_self hs), hpt])]

/-- A crossing is at one double point at most. -/
theorem crossesAt_right_unique {c : Fin D.numCrossings} {y y' : (Fin a × ℝ) × Fin a × ℝ}
    (hy : y ∈ arcDoubles L I lo hi) (hy' : y' ∈ arcDoubles L I lo hi)
    (hc : CrossesAt L comp u I lo hi c y) (hc' : CrossesAt L comp u I lo hi c y') : y = y' := by
  obtain ⟨x, -, s, s', hx, -, hs, hs', hline, e, -⟩ := hc
  obtain ⟨z, -, t, t', hz, -, ht, ht', hline', e', -⟩ := hc'
  refine H.eq_of_planeProj_eq hy hy' ?_
  rw [e, e', ← hx.apply_eq, ← hz.apply_eq, H.tracing.proj _ _ (Ioo_subset_Icc_self hs),
    H.tracing.proj _ _ (Ioo_subset_Icc_self ht)]
  refine congrArg h (Placement.crossPoint_unique (c := c) ⟨?_, ?_⟩ ⟨?_, ?_⟩) <;>
    rw [segment_eq_image_lineMap]
  exacts [⟨s, Ioo_subset_Icc_self hs, rfl⟩, ⟨s', Ioo_subset_Icc_self hs', hline.symm⟩,
    ⟨t, Ioo_subset_Icc_self ht, rfl⟩, ⟨t', Ioo_subset_Icc_self ht', hline'.symm⟩]

/-- One crossing at most is at a double point. -/
theorem crossesAt_left_unique {c c' : Fin D.numCrossings} {y : (Fin a × ℝ) × Fin a × ℝ}
    (hc : CrossesAt L comp u I lo hi c y) (hc' : CrossesAt L comp u I lo hi c' y) : c = c' := by
  obtain ⟨x, -, s, s', hx, -, hs, hs', hline, e, -⟩ := hc
  obtain ⟨z, -, t, t', hz, -, ht, ht', hline', e', -⟩ := hc'
  have hp : h (AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s) =
      h (AffineMap.lineMap (D.tail (D.overEdge c')) (D.head (D.overEdge c')) t) := by
    rw [← H.tracing.proj _ _ (Ioo_subset_Icc_self hs), ← H.tracing.proj _ _
      (Ioo_subset_Icc_self ht), hx.apply_eq, hz.apply_eq, ← e, ← e']
  refine Placement.crossPoint_injective (p := AffineMap.lineMap (D.tail (D.overEdge c))
    (D.head (D.overEdge c)) s) ⟨?_, ?_⟩ (h.injective hp ▸ ⟨?_, ?_⟩) <;>
    rw [segment_eq_image_lineMap]
  exacts [⟨s, Ioo_subset_Icc_self hs, rfl⟩, ⟨s', Ioo_subset_Icc_self hs', hline.symm⟩,
    ⟨t, Ioo_subset_Icc_self ht, rfl⟩, ⟨t', Ioo_subset_Icc_self ht', hline'.symm⟩]

/-- **The crossings of the disc are as many as the double points of the arcs.** -/
theorem ncard_inside : D.numCrossings = m + (arcDoubles L I lo hi).ncard := by
  have hle := H.fits.1
  have h1 : ({j | m ≤ (j : ℕ)} : Set (Fin D.numCrossings)).ncard = D.numCrossings - m := by
    have hcomp : ({j | m ≤ (j : ℕ)} : Set (Fin D.numCrossings)) =
        range fun i : Fin (D.numCrossings - m) => ⟨m + i, by omega⟩ := by
      ext j
      refine ⟨fun hj => ⟨⟨(j : ℕ) - m, by simp only [mem_ofPred_eq] at hj; omega⟩,
        Fin.ext (by simp only [mem_ofPred_eq] at hj; simp; omega)⟩, ?_⟩
      rintro ⟨i, rfl⟩
      exact Nat.le_add_right m i
    rw [hcomp, ncard_range_of_injective fun i j e => by simpa [Fin.ext_iff] using e, Nat.card_fin]
  choose g hg hgc using fun c (hc : m ≤ ((c : Fin D.numCrossings) : ℕ)) => H.exists_crossesAt hc
  have h2 : ({j | m ≤ (j : ℕ)} : Set (Fin D.numCrossings)).ncard =
      (arcDoubles L I lo hi).ncard := by
    refine Set.ncard_congr (fun j hj => g j hj) (fun j hj => hg j hj)
      (fun j k hj hk e => crossesAt_left_unique H (hgc j hj) (e ▸ hgc k hk)) fun y hy => ?_
    obtain ⟨c, hc, hcy⟩ := H.exists_crossing_of_mem hy
    exact ⟨c, hc, H.crossesAt_right_unique (hg c hc) hy (hgc c hc) hcy⟩
  omega

/-- A later place is after the whole earlier segment. -/
theorem add_length_le {q : Fin a} {x x' : ℝ} {e f : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q x' f)
    (hlt : x < x') : x + (u e 1 - u e 0) ≤ x' := by
  rcases Relation.ReflTransGen.cases_head ((H.precedes_iff hx hx').2 ⟨rfl, hlt.le⟩) with
    rfl | ⟨g, hstep, hgf⟩
  · exact absurd (H.startsAt_unique hx hx').2 hlt.ne
  · obtain ⟨z, hz, hz'⟩ := H.exists_ge_of_precedes (H.startsAt_of_next hx hstep.2.1 hstep.2.2) hgf
    rwa [← (H.startsAt_unique hx' hz').2] at hz

/-- The order of two segments on one arc is that of parameters inside them. -/
theorem precedes_iff_lt {q : Fin a} {x x' v v' : ℝ} {e f : Fin D.numEdges} (hne : e ≠ f)
    (hx : StartsAt L comp u I lo hi q x e) (hx' : StartsAt L comp u I lo hi q x' f)
    (hv : v ∈ Ioo x (x + (u e 1 - u e 0))) (hv' : v' ∈ Ioo x' (x' + (u f 1 - u f 0))) :
    MovePlacement.Precedes D U e f ↔ v < v' := by
  rw [H.precedes_iff hx hx', and_iff_right rfl]
  rcases lt_trichotomy x x' with hlt | rfl | hlt
  · have := H.add_length_le hx hx' hlt
    exact iff_of_true hlt.le (by linarith [hv.2, hv'.1])
  · exact absurd (H.edge_unique hx hx') hne
  · have := H.add_length_le hx' hx hlt
    exact iff_of_false hlt.not_ge (by linarith [hv'.2, hv.1])

/-- A segment with a place follows its stretch of the arc. -/
theorem followsCurve {q : Fin a} {x s v : ℝ} {e : Fin D.numEdges}
    (hx : StartsAt L comp u I lo hi q x e) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hv : v = x + (u e s - u e 0)) :
    FollowsCurve h (AffineMap.lineMap (D.tail e) (D.head e) s) (D.head e - D.tail e)
      fun w => planeProj (L (I q) (v + w)) := by
  have line : ∀ b : ℝ, AffineMap.lineMap (D.tail e) (D.head e) s + b • (D.head e - D.tail e) =
      AffineMap.lineMap (D.tail e) (D.head e) (s + b) := fun b => by
    simp only [AffineMap.lineMap_apply_module', add_smul]
    abel
  have happ : ∀ w, L (I q) (v + w) = L (comp e) (u e s + w) := fun w => by
    rw [hx.apply_eq, hv]
    congr 1
    ring
  have hnear : ∀ᶠ b in 𝓝 (0 : ℝ), s + b ∈ Icc (0 : ℝ) 1 :=
    (continuous_const.add continuous_id).continuousAt.eventually_mem
      (by simpa using Icc_mem_nhds hs.1 hs.2)
  have hmono := H.tracing.strictMonoOn e
  constructor
  · refine ⟨fun b => u e (s + b) - u e s, ?_, hnear.mono fun b hb => ⟨?_, ?_⟩⟩
    · have h1 : ContinuousAt (u e) (s + 0) := by
        rw [add_zero]
        exact (H.tracing.continuousOn e).continuousAt (Icc_mem_nhds hs.1 hs.2)
      have := ((h1.comp (f := fun b => s + b) (continuousAt_const.add continuousAt_id)).sub
        (continuousAt_const (y := u e s))).tendsto
      simpa [Function.comp_def, Pi.sub_def] using this
    · beta_reduce
      rw [line, happ, add_sub_cancel, H.tracing.proj e _ hb]
    · rcases le_total 0 b with h0 | h0
      · exact mul_nonneg (sub_nonneg.2 ((hmono.le_iff_le (Ioo_subset_Icc_self hs) hb).2
          (by linarith))) h0
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2
          ((hmono.le_iff_le hb (Ioo_subset_Icc_self hs)).2 (by linarith))) h0
  · have hmem : ∀ᶠ w in 𝓝 (0 : ℝ), u e s + w ∈ Icc (u e 0) (u e 1) :=
      (continuous_const.add continuous_id).continuousAt.eventually_mem
        (by simpa using Icc_mem_nhds (H.param_mem_Ioo e hs).1 (H.param_mem_Ioo e hs).2)
    filter_upwards [hmem] with w hw
    obtain ⟨t, ht, htw⟩ := H.tracing.exists_param e ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one hw
    refine ⟨t - s, h.symm_apply_eq.2 ?_⟩
    rw [line, add_sub_cancel, happ, ← htw, H.tracing.proj e t ht]

/-- **The sign of a crossing of the disc is that of the shadows.** -/
theorem det_pos_iff {c : Fin D.numCrossings} {y : (Fin a × ℝ) × Fin a × ℝ}
    (hy : y ∈ arcDoubles L I lo hi) (hc : CrossesAt L comp u I lo hi c y) :
    0 < MovePlacement.crossingDet D c ↔ 0 < arcDet L I y := by
  obtain ⟨x, x', s, s', hx, hx', hs, hs', hline, e1, e2⟩ := hc
  obtain ⟨ψ, hψ⟩ := H.tracing.draws.1
  have hV := H.followsCurve hx' hs' e2
  rw [← hline] at hV
  have hp : h (AffineMap.lineMap (D.tail (D.overEdge c)) (D.head (D.overEdge c)) s) =
      planeProj (L (I y.1.1) y.1.2) := by
    rw [e1, ← hx.apply_eq, H.tracing.proj _ _ (Ioo_subset_Icc_self hs)]
  have hd : ∀ i t, HasStrictDerivAt (fun w => planeProj (L i (t + w))) (shadowVelocity L i t) 0 :=
    fun i t => by
      have h1 : HasStrictDerivAt (fun v => planeProj (L i v)) (shadowVelocity L i t) (t + 0) := by
        rw [add_zero]; exact hasStrictDerivAt_planeProj i t
      simpa [Function.comp_def] using h1.scomp 0 ((hasStrictDerivAt_id (0 : ℝ)).const_add t)
  exact det2_pos_iff_of_curves (γ := fun w => planeProj (L (I y.1.1) (y.1.2 + w)))
    (γ' := fun w => planeProj (L (I y.2.1) (y.2.2 + w))) ψ hψ (D.crosses c).1
    (arcDet_ne_zero H.tracing.draws.2.1 hy)
    ((contDiff_planeProj_apply _).continuous.comp (continuous_const.add continuous_id))
    ((contDiff_planeProj_apply _).continuous.comp (continuous_const.add continuous_id))
    (hd _ _) (hd _ _) (by rw [add_zero, hp]) (by rw [add_zero, hp, hy.2.2.1])
    (H.followsCurve hx hs e1) hV

end IsDrawnArcs

end FloerLinks.DiscArcs

end
