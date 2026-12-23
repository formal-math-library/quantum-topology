/-
The births and deaths of circles as steps between codes of link diagrams.
-/
import Canon.Lemmas.BarNatan.Assembly.StepNames
import Canon.Lemmas.BarNatan.Flip.StepColour
import Canon.Lemmas.FurtherNotions.TangleMovieIsotopy.Grown

/-!
# One more circle, as a step between codes

At the birth of a circle in an empty disk, the record of the link diagram gets one more circle.
The step between codes that underlies it carries every dart and every closed curve to itself, and
so does, backwards, the one that underlies the death of a circle.

## Main results

* `FurtherNotions.toKnot_birth`: the step between codes that underlies a birth.
* `FurtherNotions.toKnot_death`: the step between codes that underlies a death.
-/

namespace FurtherNotions

open BarNatan Diagram Knot

section Keeps

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  {L L' : OrientedTangleDiagram []} (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))

/-- A closed curve and a dart that a step relates have a common part outside the hole. -/
private theorem exists_isPart
    {n : Fin (D.toArcDiagram.subst fun i => (withActive L T i).arcs).loops}
    {y : Fin (∑ i, (pieces L' T i).numCrossings) × ZMod 4}
    (h : D.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν false n y) :
    ∃ c, D.IsPart ν (Sum.inl c) (Sum.inr n) ∧
      D.IsPart ν' (Sum.inl c) (Sum.inl (Sum.inr ⟨y.1, y.2⟩)) := by
  obtain ⟨q, z, h, e, hz⟩ := h
  refine ⟨Sum.inl z, ⟨ν q, ?_, e⟩, curve_of_onStrand hz⟩
  rw [← Equiv.eq_symm_apply]
  exact Fin.ext (h.trans (congrArg _ (congrArg Fin.val (ν.symm_apply_apply q).symm)))

end Keeps

section Act

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) {b : Bool} {m m' : ℕ}
  {J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T)}
  {hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J}
  {J' : D.PieceRegion (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) → Fin m'}
  {ν' : Fin (Fintype.card
      (D.SeamLoop (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))) ≃
    D.SeamLoop (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T)}
  {hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J'}
  {r : Fin (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ).regions}
  (G : Grown b (D.composite (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J ν hJ)
    (D.composite (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J' ν' hJ') r)
  (hs : ∀ u v, (D.compositeAssembly _ J ν hJ).Share (D.compositeAssembly _ J' ν' hJ')
    (Fin.cases (fun _ _ => False) fun _ => Eq) u v ↔ G.strand u = v)
  (hc : ∀ (j : Fin d) (c : Fin (T j).numCrossings),
    G.cross ((D.compositeAssembly _ J ν hJ).cross ⟨j.succ, c⟩) =
      (D.compositeAssembly _ J' ν' hJ').cross ⟨j.succ, c⟩)

include hs in
/-- The curves with a common part outside the new circle, named by marks. -/
private theorem share_iff_strand (u u') :
    D.Share ν ν' (Fin.cases (fun _ _ => False) fun _ => Eq) u u' ↔
      G.strand ((D.composite _ J ν hJ).curve u) = (D.composite _ J' ν' hJ').curve u' :=
  (TangleStep.keeps_act_iff D (.birth b) T J ν hJ J' ν' hJ' u u').trans (hs _ _)

include hc in
/-- The darts persist at a birth. -/
private theorem actDart_iff (x y) :
    actDart (OrientedTangleDiagram.circles 0 Fin.elim0) (OrientedTangleDiagram.circles 1 fun _ => b)
      T x y ↔ y = (G.cross x.1, x.2) := by
  constructor
  · rintro (⟨j, c, h, h', hp⟩ | ⟨c, -⟩)
    · refine Prod.ext ?_ hp
      rw [show x.1 = (D.compositeAssembly _ J ν hJ).cross ⟨j.succ, c⟩ from Fin.ext h]
      exact (Fin.ext h').trans (hc j c).symm
    · exact c.elim0
  · rintro rfl
    obtain ⟨n, p⟩ := x
    obtain ⟨⟨i, c⟩, rfl⟩ := (D.compositeAssembly _ J ν hJ).cross.surjective n
    revert c
    refine Fin.cases (fun c => c.elim0) (fun j c => ?_) i
    exact Or.inl ⟨j, c, rfl, congrArg Fin.val (hc j c), rfl⟩

include hs hc

/-- The step between codes that underlies the birth of a circle keeps the darts and the closed
curves that were there, and relates no closed curve to a dart. -/
theorem toKnot_birth :
    let σ := BarNatan.MovieStep.act D (.birth b) T J ν hJ J' ν' hJ'
    (∀ x y, σ.toKnot.dart x y ↔ y = (G.cross x.1, x.2)) ∧
      (∀ l l', σ.toKnot.loop l l' ↔ l' = G.loop (.inr l)) ∧
      (∀ l y, ¬ σ.toKnot.loopDart l y) ∧ ∀ x l', ¬ σ.toKnot.dartLoop x l' := by
  refine ⟨actDart_iff D T G hc, fun l l' => ?_, fun l y h => ?_, fun x l' h => ?_⟩
  · exact ((share_closed_iff D T ν ν' (fun q => q.elim0) l l').symm.trans
      (share_iff_strand D T G hs _ _)).trans
      ⟨fun h => (Curves.closed_injective h).symm, fun h => congrArg Curves.closed h.symm⟩
  · obtain ⟨c, h1, h2⟩ := exists_isPart D T ν ν' h
    exact Curves.closed_ne_thru _ _ ((share_iff_strand D T G hs _ _).1 (Or.inl ⟨c, h1, h2⟩))
  · obtain ⟨c, h1, h2⟩ := exists_isPart D T ν' ν h
    exact Curves.closed_ne_thru _ _ ((share_iff_strand D T G hs _ _).1 (Or.inl ⟨c, h2, h1⟩)).symm

/-- The step between codes that underlies the death of a circle keeps the darts and the other
closed curves, and relates no closed curve to a dart. -/
theorem toKnot_death :
    let σ := BarNatan.MovieStep.act D (.death b) T J' ν' hJ' J ν hJ
    (∀ x y, σ.toKnot.dart y x ↔ y = (G.cross x.1, x.2)) ∧
      (∀ l l', σ.toKnot.loop l' l ↔ l' = G.loop (.inr l)) ∧
      (∀ l y, ¬ σ.toKnot.loopDart l y) ∧ ∀ x l', ¬ σ.toKnot.dartLoop x l' := by
  obtain ⟨h1, h2, h3, h4⟩ := toKnot_birth D T G hs hc
  exact ⟨fun x y => Iff.trans ⟨actDart_swap, actDart_swap⟩ (h1 x y),
    fun l l' => Iff.trans ⟨actLoop_swap _ ν ν', actLoop_swap _ ν' ν⟩ (h2 l l'),
    fun l y => h4 y l, fun x l' => h3 l' x⟩

end Act

end FurtherNotions
