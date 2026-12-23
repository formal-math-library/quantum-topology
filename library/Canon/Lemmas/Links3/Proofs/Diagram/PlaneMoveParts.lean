import Canon.Lemmas.Links3.Diagram.FramedReorient
import Canon.Lemmas.Links3.Proofs.Diagram.EqualSignMoves
import Canon.Published3.Diagram.PlaneMoveParts

/-!
# The parts of the Reidemeister moves on the two kinds of plane diagrams

The crossings of arcs, the changes inside a disc, the moves that add two crossings, the third moves
and the framed equivalence of diagrams without directions are defined for the official plane
diagrams, with curves of period `2π`, and for diagrams of period one.  Reading an official diagram
with period one carries the ones to the others, up to a renumbering of the components, which only
the moves of the second kind of diagrams allow.

For the diagrams of period one an arc does not contain its ends, and the crossings of two arcs with
common points include these points.  So the crossings agree for arcs whose ends are at no crossing,
and for two arcs without common points; such are all the arcs of a disc.
-/

noncomputable section

open Set Real
open SharedLemmasB.PlaneDiagram
open Relation (ReflTransGen EqvGen)

namespace Published3.Links.PlaneMoveParts

variable {n k : ℕ} {D D' : Diagram.PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-! ### Crossings of arcs -/

/-- **Crossings of two arcs.**  With period one the crossings of two arcs, without the points that
the arcs have in common, are the official crossings inside both arcs. -/
theorem image_mutualCrossings (α β : Canon.DiagramArc n) :
    scale '' {p ∈ (toPeriodOne D).mutualCrossings α β |
        ¬ Canon.SameParam (α.component, p.1) (β.component, p.2)} =
      {p ∈ Published3.PlaneDiagram.mutualCrossings D α.component (2 * π * α.start)
          (2 * π * α.finish) β.component (2 * π * β.start) (2 * π * β.finish) |
        p.1 ∈ Ioo (2 * π * α.start) (2 * π * α.finish) ∧
          p.2 ∈ Ioo (2 * π * β.start) (2 * π * β.finish)} := by
  ext p
  obtain ⟨p, rfl⟩ := scale_surjective p
  rw [scale_injective.mem_set_image]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hne⟩
    exact ⟨⟨⟨two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self h1),
      two_pi_mul_mem_Icc_iff.2 (Ioo_subset_Icc_self h2), coordPair.injective h3⟩,
      fun h => hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.2 h)⟩,
      two_pi_mul_mem_Ioo_iff.2 h1, two_pi_mul_mem_Ioo_iff.2 h2⟩
  · rintro ⟨⟨⟨-, -, h3⟩, hne⟩, h1, h2⟩
    exact ⟨⟨two_pi_mul_mem_Ioo_iff.1 h1, two_pi_mul_mem_Ioo_iff.1 h2, congrArg coordPair h3⟩,
      fun h => hne (Canon.CurveFamily.sameParam_iff_two_pi_mul.1 h)⟩

/-- **Self-crossings of an arc.**  With period one the self-crossings of an arc are the official
ones at which the arc does not begin or end. -/
theorem image_selfCrossings (α : Canon.DiagramArc n) :
    scale '' (toPeriodOne D).selfCrossings α =
      {p ∈ Published3.PlaneDiagram.selfCrossings D α.component (2 * π * α.start)
          (2 * π * α.finish) | 2 * π * α.start < p.1 ∧ p.2 < 2 * π * α.finish} := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  ext p
  obtain ⟨p, rfl⟩ := scale_surjective p
  rw [scale_injective.mem_set_image]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have m1 : 2 * π * p.1 ∈ Icc (2 * π * α.start) (2 * π * α.finish) :=
      two_pi_mul_mem_Icc_iff.2 ⟨h1.le, (h2.trans h3).le⟩
    have m2 : 2 * π * p.2 ∈ Icc (2 * π * α.start) (2 * π * α.finish) :=
      two_pi_mul_mem_Icc_iff.2 ⟨(h1.trans h2).le, h3.le⟩
    have hlt : 2 * π * p.1 < 2 * π * p.2 := mul_lt_mul_of_pos_left h2 hp
    exact ⟨⟨⟨⟨m1, m2, coordPair.injective h4⟩, fun h =>
      hlt.ne (Diagram.PlaneDiagram.eq_of_sameParam_of_mem_Icc
        (by nlinarith [α.finish_lt]) m1 m2 h)⟩, hlt⟩,
      mul_lt_mul_of_pos_left h1 hp, mul_lt_mul_of_pos_left h3 hp⟩
  · rintro ⟨⟨⟨⟨-, -, h4⟩, -⟩, h2⟩, h1, h3⟩
    exact ⟨lt_of_mul_lt_mul_left h1 hp.le, lt_of_mul_lt_mul_left h2 hp.le,
      lt_of_mul_lt_mul_left h3 hp.le, congrArg coordPair h4⟩

/-- **The crossings of two arcs agree** for two arcs of a disc. -/
theorem mutualCrossings_eq_image {α : Fin k → Canon.DiagramArc n}
    (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) {m m' : Fin k} (hm : m ≠ m') :
    Published3.PlaneDiagram.mutualCrossings D (α m).component (2 * π * (α m).start)
        (2 * π * (α m).finish) (α m').component (2 * π * (α m').start) (2 * π * (α m').finish) =
      scale '' (toPeriodOne D).mutualCrossings (α m) (α m') := by
  rw [← arcMeet_eq_image h hm]
  refine Set.ext fun p => and_iff_left_of_imp ?_
  rintro ⟨h1, h2, -⟩ ⟨hi, l, hl⟩
  refine hm ((meetsDiscIn_toPeriodOne.1 h).2.2.1 m m' (α m).component p.1
    ⟨rfl, 0, by simpa using h1⟩ ⟨hi, -l, ?_⟩)
  rwa [show p.1 + ((-l : ℤ) : ℝ) * (2 * π) = p.2 by push_cast; linarith]

/-- **The self-crossings of an arc agree** for the arcs of a disc. -/
theorem selfCrossings_eq_image {α : Fin k → Canon.DiagramArc n}
    (h : (toPeriodOne D).MeetsDiscIn (coordPair c) r α) (m : Fin k) :
    Published3.PlaneDiagram.selfCrossings D (α m).component (2 * π * (α m).start)
        (2 * π * (α m).finish) = scale '' (toPeriodOne D).selfCrossings (α m) := by
  rw [image_selfCrossings, eq_comm, sep_eq_self_iff_mem_true]
  rintro p ⟨⟨⟨h1, h2, h3⟩, hne⟩, -⟩
  have hx := D.mem_crossings h3 hne
  have hc (t : ℝ) : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t (by positivity)
  have m1 := two_pi_mul_mem_Ioo_iff.2 (mem_Ioo_of_mem_crossings h h1 hx)
  have m2 := two_pi_mul_mem_Ioo_iff.2 (mem_Ioo_of_mem_crossings h h2 (h3 ▸ hx))
  rw [hc] at m1 m2
  exact ⟨m1.1, m2.2⟩

/-! ### Changes inside a disc -/

/-- **Changes inside a disc.**  With period one a change of a diagram inside a disc that meets it in
the arcs `α` is an official local change in such a disc, up to a renumbering of the components. -/
theorem isLocalChange_toPeriodOne_iff {e : Equiv.Perm (Fin n)} {α : Fin k → Canon.DiagramArc n} :
    Canon.PlaneDiagram.IsLocalChange (toPeriodOne D) (toPeriodOne D') e α ↔
      ∃ c r, Published3.PlaneDiagram.IsLocalChange D (D'.reindex e) c r ∧
        (toPeriodOne D).MeetsDiscIn (coordPair c) r α := by
  rw [SharedLemmasB.PlaneDiagram.isLocalChange_toPeriodOne_iff]
  refine exists_congr fun c => exists_congr fun r => ⟨fun ⟨h, _, h'⟩ => ⟨⟨h.1, _, _, h'⟩, h⟩, ?_⟩
  rintro ⟨⟨hr, C, O, hout, hC, hC'⟩, h⟩
  obtain ⟨-, hm, hdisj, hends⟩ := meetsDiscIn_toPeriodOne.1 h
  obtain rfl : C = fun j u => ∃ m, OnClosed (α m) j u :=
    funext fun j => funext fun u => propext ((hC.1 j u).symm.trans (hm.1 j u))
  obtain rfl : O = fun j u => ∃ m, OnOpen (α m) j u :=
    funext fun j => funext fun u => propext ((hC.2 j u).symm.trans (hm.2 j u))
  exact ⟨h, (isLocalChange_of_changedInDisc hr ⟨hout, hC, hC'⟩ hdisj hends).2.2, hout, hC, hC'⟩

/-! ### The moves -/

/-- **The second move that adds two crossings**, up to a renumbering of the components. -/
theorem addsBigon_toPeriodOne_iff :
    (toPeriodOne D).AddsBigon (toPeriodOne D') ↔
      ∃ σ, Published3.PlaneDiagram.AddsBigon D (D'.reindex σ) :=
  SharedLemmasB.PlaneDiagram.addsBigon_toPeriodOne_iff

/-- **The framed first move that adds two curls**, up to a renumbering of the components. -/
theorem addsCurlPair_toPeriodOne_iff :
    (toPeriodOne D).AddsCurlPair (toPeriodOne D') ↔
      ∃ σ, Published3.PlaneDiagram.AddsCurlPair D (D'.reindex σ) :=
  PlaneDiagram.addsCurlPair_toPeriodOne_iff

/-- **The data of a third move**: with a given renumbering of the components there are three arcs
that make a third move with period one exactly when there is an official third move. -/
theorem exists_slidesTriangle_toPeriodOne_iff {e : Equiv.Perm (Fin n)} :
    (∃ α, (toPeriodOne D).SlidesTriangle (toPeriodOne D') e α) ↔ D.IsOmega3 (D'.reindex e) := by
  constructor
  · rintro ⟨α, h⟩
    obtain ⟨c, r, a, b, a', b', a'', b'', x, y, z, x', y', z', h, -⟩ :=
      PlaneDiagram.exists_slidesTriangle h
    exact ⟨c, r, _, _, _, a, b, a', b', a'', b'', _, _, _, x', y', z', h⟩
  · rintro ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩
    obtain ⟨x, rfl⟩ := scale_surjective x
    obtain ⟨y, rfl⟩ := scale_surjective y
    obtain ⟨z, rfl⟩ := scale_surjective z
    obtain ⟨α, h, -⟩ := PlaneDiagram.exists_slidesTriangle_toPeriodOne h
    exact ⟨α, h⟩

/-- **The third moves with three crossings of one sign**, up to a renumbering of the components. -/
theorem isEqualSignOmega3_toPeriodOne_iff :
    (toPeriodOne D).IsEqualSignOmega3 (toPeriodOne D') ↔
      ∃ σ, Published3.PlaneDiagram.IsEqualSignOmega3 D (D'.reindex σ) :=
  PlaneDiagram.isEqualSignOmega3_toPeriodOne_iff.trans <| exists_congr fun _ =>
    exists_congr fun _ => ⟨.inl, fun h => h.elim id PlaneDiagram.isForwardMove_symm⟩

/-! ### Framed equivalence -/

/-- Framed Reidemeister equivalence of diagrams with directions agrees. -/
theorem framedReidemeisterEquiv_toPeriodOne_iff :
    (toPeriodOne D).FramedReidemeisterEquiv (toPeriodOne D') ↔
      D.FramedReidemeisterEquivalent D' := by
  rw [Diagram.PlaneDiagram.framedReidemeisterEquivalent_iff_reflTransGen]
  have key {X Y : Canon.PlaneDiagram} (e : Fin X.numComponents ≃ Fin Y.numComponents) :
      X.numComponents = Y.numComponents := by simpa using Fintype.card_congr e
  refine PlaneDiagram.reflTransGen_toPeriodOne_iff (fun X Y h => ?_) (fun E E' h => ?_)
    fun E E' h => ?_
  · rcases h with ⟨e, -⟩ | (⟨e, -⟩ | ⟨e, -⟩) | (⟨e, -⟩ | ⟨e, -⟩) | ⟨e, -⟩
    exacts [key e, key e, (key e).symm, key e, (key e).symm, key e]
  · have hσ (σ : Equiv.Perm (Fin n)) := (Diagram.PlaneDiagram.planeIsotopic_reindex E' σ).symm
    rcases h with h | h | h | h
    · exact .single (.inl (PlaneDiagram.isIsotopic_toPeriodOne_iff.1 h))
    · obtain ⟨σ, h⟩ := PlaneDiagram.isFramedOmega1_toPeriodOne_iff.1 h
      exact .head (.inr (.inl h)) (.single (.inl (hσ σ)))
    · obtain ⟨σ, h⟩ := isOmega2_toPeriodOne_iff.1 h
      exact .head (.inr (.inr (.inl h))) (.single (.inl (hσ σ)))
    · obtain ⟨σ, h⟩ := isOmega3_toPeriodOne_iff.1 h
      exact .head (.inr (.inr (.inr h))) (.single (.inl (hσ σ)))
  · refine h.imp PlaneDiagram.isIsotopic_toPeriodOne_iff.2 (.imp (fun h => ?_) (.imp (fun h => ?_)
      fun h => ?_))
    · exact PlaneDiagram.isFramedOmega1_toPeriodOne_iff.2 ⟨1, h⟩
    · exact isOmega2_toPeriodOne_iff.2 ⟨1, h⟩
    · exact isOmega3_toPeriodOne_iff.2 ⟨1, h⟩

/-- Diagrams are framed equivalent without directions exactly when they are so with them after some
components of the first have been reversed. -/
theorem exists_reorient_framedReidemeisterEquivalent_iff :
    (∃ ε, (D.reorient ε).FramedReidemeisterEquivalent D') ↔
      Published3.PlaneDiagram.UnorientedFramedReidemeisterEquivalent D D' := by
  constructor
  · rintro ⟨ε, h⟩
    refine .trans _ _ _
      (.rel _ _ (.inl (Diagram.PlaneDiagram.unorientedPlaneIsotopic_reorient D ε)))
      (EqvGen.mono (fun E E' h => ?_) _ _ h)
    exact h.imp_left fun h => ⟨fun _ => false, E.reorient_false.symm ▸ h⟩
  · intro h
    induction h with
    | rel E E' h =>
      rcases h with ⟨ε, h⟩ | h
      · exact ⟨ε, .rel _ _ (.inl h)⟩
      · exact ⟨fun _ => false, E.reorient_false.symm ▸ .rel _ _ (.inr h)⟩
    | refl E => exact ⟨fun _ => false, E.reorient_false.symm ▸ .refl _⟩
    | symm E E' _ ih =>
      obtain ⟨ε, h⟩ := ih
      obtain ⟨ε', h'⟩ :=
        (Published3.PlaneDiagram.FramedReidemeisterEquivalent.exists_reorient h).2 ε
      exact ⟨ε', .symm _ _ (E.reorient_reorient ε ▸ h')⟩
    | trans E E' E'' _ _ ih ih' =>
      obtain ⟨ε, h⟩ := ih
      obtain ⟨ε', h'⟩ := ih'
      obtain ⟨δ, h''⟩ :=
        (Published3.PlaneDiagram.FramedReidemeisterEquivalent.exists_reorient h).1 ε'
      exact ⟨_, .trans _ _ _ (E.reorient_reorient_xor δ ε ▸ h'') h'⟩

/-- **Framed Reidemeister equivalence of diagrams without directions agrees.** -/
theorem framedReidemeisterEquivUnoriented_toPeriodOne_iff :
    (toPeriodOne D).FramedReidemeisterEquivUnoriented (toPeriodOne D') ↔
      Published3.PlaneDiagram.UnorientedFramedReidemeisterEquivalent D D' := by
  refine Iff.trans (exists_congr fun ε : Fin n → Bool => ?_)
    exists_reorient_framedReidemeisterEquivalent_iff
  exact (iff_of_eq (congrArg (Canon.PlaneDiagram.FramedReidemeisterEquiv · (toPeriodOne D'))
    (PlaneDiagram.toPeriodOne_reorient D ε).symm)).trans framedReidemeisterEquiv_toPeriodOne_iff

end Published3.Links.PlaneMoveParts
