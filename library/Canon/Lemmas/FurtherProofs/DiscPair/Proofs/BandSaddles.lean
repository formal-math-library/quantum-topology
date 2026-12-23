/-
The two saddles of the knot of Hayden and Sundberg on one frame.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.BandReading
import Canon.Knot.BallSurface.Proofs.Khovanov.FaceBands
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.FlippedWindow
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.KnotPolygon
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RelabelledFrame

/-!
# The two saddles of the knot `J`

The rounded polygon of `J` has two pairs of antiparallel strands at opposite sides of a square
face.  The band in the window of each pair is a saddle step from one frame of the diagram of `J`
to a frame of the diagram after the band move.

## Main results

* `FurtherProofs.DiscPair.exists_bandSaddles`.
-/

noncomputable section

open Diagram Diagram.IntPolygons Set
open Canon (LinkDiagram)
open FarFloer.HaydenSundberg Knot.HaydenSundberg TopologicalFour.BallSurfaces
open scoped Manifold

namespace FurtherProofs.DiscPair

/-- The diagram of `J` with fixed slots. -/
abbrev knotDiagram : LinkDiagram :=
  knotPD.toLinkDiagram knotCode.2

/-- The slots at which the first edge of a band leaves its crossing. -/
def bandSlot : Fin 2 → Fin 17 × Fin 4 := ![(3, 3), (15, 2)]

/-- The slots at which the second edge of a band leaves its crossing. -/
def bandSlot' : Fin 2 → Fin 17 × Fin 4 := ![(11, 3), (7, 2)]

theorem isOutgoing_bandSlot : ∀ i, knotDiagram.isOutgoing (bandSlot i) = true := by
  decide +kernel

theorem isOutgoing_bandSlot' : ∀ i, knotDiagram.isOutgoing (bandSlot' i) = true := by
  decide +kernel

theorem bandSlot_ne : ∀ i, bandSlot i ≠ bandSlot' i := by
  decide +kernel

theorem canBand_bandSlot : ∀ i, knotDiagram.CanBand (bandSlot i) (bandSlot' i) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · refine canBand_of_iterate_right 2 ?_ ?_ <;> decide +kernel
  · refine canBand_of_iterate_right 2 ?_ ?_ <;> decide +kernel

/-- The place of a band in the diagram of `J`. -/
abbrev bandPlace (i : Fin 2) : knotDiagram.SaddleBand :=
  .betweenEdges (bandSlot i) (bandSlot' i) (isOutgoing_bandSlot i) (isOutgoing_bandSlot' i)
    (bandSlot_ne i) (canBand_bandSlot i)

/-- The diagram after a band move is the saddle of the diagram of `J`. -/
def bandRelabelling (i : Fin 2) : ((bandCode i).1.toLinkDiagram (bandCode i).2).Relabelling
    (knotDiagram.saddle (bandPlace i)) where
  crossing := Equiv.refl (Fin 17)
  circle := Equiv.refl (Fin 0)
  isPositive_eq := by revert i; decide +kernel
  edge_eq := by revert i; decide +kernel

/-- The window across the two level sides of the square face. -/
abbrev levelWindow : IntWindow := ⟨18, 22, 7, -1, 6, 0⟩

/-- The window across the two upright sides of the square face, with the coordinates
exchanged. -/
abbrev uprightWindow : IntWindow := ⟨22, 18, 7, 1, 6, 1⟩

set_option maxRecDepth 100000 in
theorem fits_levelWindow : levelWindow.Fits knotPoint (-1) := by decide +kernel

set_option maxRecDepth 100000 in
theorem fits_uprightWindow : uprightWindow.Fits (flippedPolygon knotPoint) (-1) := by
  decide +kernel

theorem readsAt_levelWindow :
    levelWindow.ReadsAt knotPoint knotUnder knotOver knotCode.2 (bandSlot 1) ⟨0, 62⟩ ∧
      levelWindow.ReadsAt knotPoint knotUnder knotOver knotCode.2 (bandSlot' 1) ⟨0, 20⟩ := by
  decide +kernel

theorem readsAt_uprightWindow :
    uprightWindow.ReadsAt (flippedPolygon knotPoint) knotUnder knotOver knotCode.2 (bandSlot 0)
        ⟨0, 1⟩ ∧
      uprightWindow.ReadsAt (flippedPolygon knotPoint) knotUnder knotOver knotCode.2
        (bandSlot' 0) ⟨0, 41⟩ := by
  decide +kernel

/-- **A frame of the diagram of `J` with both pairs of strands**: the middles of the strands lie
on the edges that the two band moves cut. -/
theorem exists_strandedFrame :
    ∃ (X : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
      (M : knotDiagram.Relabelling (X.toCode.1.toLinkDiagram X.toCode.2)),
      ∀ i : Fin 2, ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (z c : ℝ),
        HasStrands F.link e z c ∅ ∧ ∀ w, w = bandSlot i ∨ w = bandSlot' i →
          ∃ q, F.toDrawing.LiesOn (M.point (.inl w)) q ∧
            |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 0| = c ∧
            |windowCoord e (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4 := by
  obtain ⟨X, F, M, -, hfollow, hmem, hlies⟩ := exists_polygonFrame draws_knotPD knotCode.2
    (by decide +kernel) (δ := 1 / 100) (by norm_num)
  have hnear := fun i θ => (hfollow.1 i θ).imp_right fun ⟨q, hq⟩ => Exists.intro q hq.1
  have hlen : ∀ p, |(head knotPoint p).1 - (tail knotPoint p).1| ≤ 100 ∧
      |(head knotPoint p).2.1 - (tail knotPoint p).2.1| ≤ 100 := by decide +kernel
  have level : ∀ x p, levelWindow.ReadsAt knotPoint knotUnder knotOver knotCode.2 x p →
      ∃ q, F.toDrawing.LiesOn (M.point (.inl x)) q ∧
        |windowCoord (IntWindow.placement fits_levelWindow)
          (F.link.toPeriodOne.shadow q.1 q.2) 0| = (levelWindow.cI : ℝ) / levelWindow.a ∧
        |windowCoord (IntWindow.placement fits_levelWindow)
          (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4 := by
    rintro x p ⟨hout, hp, hg, hlt, hmid⟩
    obtain ⟨q, hq, hqe⟩ := hlies x p hout hp hg hlt
    refine ⟨q, hq, ?_⟩
    simp only [Canon.Link.shadow, hqe]
    rcases hmid with hmid | hmid
    exacts [IntWindow.IsMiddle.probe (.inl rfl) hmid fits_levelWindow,
      IntWindow.IsMiddle.probe (.inr rfl) hmid fits_levelWindow]
  have upright : ∀ x p,
      uprightWindow.ReadsAt (flippedPolygon knotPoint) knotUnder knotOver knotCode.2 x p →
      ∃ q, F.toDrawing.LiesOn (M.point (.inl x)) q ∧
        |windowCoord ((IntWindow.placement fits_uprightWindow).trans planeFlip.symm)
          (F.link.toPeriodOne.shadow q.1 q.2) 0| = (uprightWindow.cI : ℝ) / uprightWindow.a ∧
        |windowCoord ((IntWindow.placement fits_uprightWindow).trans planeFlip.symm)
          (F.link.toPeriodOne.shadow q.1 q.2) 1| < 1 / 4 := by
    rintro x p ⟨hout, hp, hg, hlt, hmid⟩
    obtain ⟨q, hq, hqe⟩ := hlies x p hout hp hg hlt
    refine ⟨q, hq, ?_⟩
    simp only [Canon.Link.shadow, hqe]
    rw [← windowCoord_windowPlacement (edgePoint knotPoint p (1 / 2))
      (edgePoint (flippedPolygon knotPoint) p (1 / 2))
      ((edgePoint_flippedPolygon p _).trans (windowPlacement_planeFlip _).symm)]
    rcases hmid with hmid | hmid
    exacts [IntWindow.IsMiddle.probe (.inl rfl) hmid fits_uprightWindow,
      IntWindow.IsMiddle.probe (.inr rfl) hmid fits_uprightWindow]
  refine ⟨X, F, M, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · refine ⟨_, _, _, hasStrands_of_fits_flipped fits_uprightWindow (δ := 1 / 100) (by norm_num)
      (fun p => ?_) hnear hmem, ?_⟩
    · have := (Int.cast_le (R := ℝ)).2 (hlen p).2
      push_cast at this
      linarith
    · rintro w (rfl | rfl)
      exacts [upright _ _ readsAt_uprightWindow.1, upright _ _ readsAt_uprightWindow.2]
  · refine ⟨_, _, _, fits_levelWindow.hasStrands (δ := 1 / 100) (by norm_num) (fun p => ?_) hnear
      hmem fun q hq _ => ?_, ?_⟩
    · have := (Int.cast_le (R := ℝ)).2 (hlen p).1
      push_cast at this
      linarith
    · push_cast at hq
      exact absurd hq (by linarith [abs_nonneg (q.2 - 22)])
    · rintro w (rfl | rfl)
      exacts [level _ _ readsAt_levelWindow.1, level _ _ readsAt_levelWindow.2]

/-- A cobordism that rests over the crossings, which are at the same places in both frames, keeps
the darts as the band step says. -/
theorem tracksStatic_bandStep {i : Fin 2} {F : Knot.Frame knotCode} {G : Knot.Frame (bandCode i)}
    {E : Knot.LinkCobordism F.link G.link}
    (hc : ∀ k : Fin 17, G.toDrawing.crossingPoint k = F.toDrawing.crossingPoint k)
    (hE : ∀ k : Fin 17, Knot.Frame.RestsOver E (F.toDrawing.crossingPoint k)) :
    Knot.TracksStatic F G (bandStep i) := by
  refine ⟨fun d d' => ?_, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩
  obtain ⟨⟨k, a⟩, rfl⟩ := (knotCode.1.slotDart knotCode.2).surjective d
  obtain ⟨⟨k', a'⟩, rfl⟩ := ((bandCode i).1.slotDart (bandCode i).2).surjective d'
  have hp : F.dartPoint (knotCode.1.slotDart knotCode.2 (k, a)) =
      G.dartPoint ((bandCode i).1.slotDart (bandCode i).2 (k', a')) ↔ k' = k := by
    rw [← coordPairL_injective.eq_iff, ← F.crossingPoint_toDrawing, ← G.crossingPoint_toDrawing]
    refine Iff.trans ?_ (F.toDrawing.crossingPoint_injective.eq_iff (a := k') (b := k))
    exact ⟨fun h => (hc k').symm.trans h.symm, fun h => h.symm.trans (hc k').symm⟩
  have hd : (bandStep i).dart (knotCode.1.slotDart knotCode.2 (k, a))
      ((bandCode i).1.slotDart (bandCode i).2 (k', a')) ↔ k' = k ∧ a' = a := by
    have key : (bandStep i).dart (knotCode.1.slotDart knotCode.2 (k, a))
        ((bandCode i).1.slotDart (bandCode i).2 (k', a')) ↔
        (knotCode.1.slotDart knotCode.2 (k, a) : Fin 17 × ZMod 4) =
          knotCode.1.slotDart knotCode.2 (k', a') :=
      ⟨fun h => Prod.ext (Fin.ext h.1) h.2, fun h => ⟨congrArg (fun x => (x.1 : ℕ)) h,
        congrArg Prod.snd h⟩⟩
    exact key.trans ((knotCode.1.slotDart knotCode.2).injective.eq_iff.trans
      ⟨fun h => ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩,
        fun h => Prod.ext h.1.symm h.2.symm⟩)
  rw [hd, hp]
  refine and_congr_right fun hk => ?_
  subst hk
  exact (Knot.Frame.RestsOver.sameRay_dartDir_iff (hc k') (hE k') a a').symm

/-- **The two saddles** of the diagram of `J` on one frame, each with the window of its band. -/
theorem exists_bandSaddles :
    ∃ F : Knot.Frame knotCode, ∀ i : Fin 2, ∃ (G : Knot.Frame (bandCode i))
      (E : Knot.LinkCobordism F.link G.link)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n)
      (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) (z c : ℝ),
      Knot.IsSaddleStep F G E (bandStep i) ∧ IsBandWindow L c ∧
        (∀ j t, F.link j t = windowPlacement e z (L j t)) ∧
        ∀ x t, (x, t) ∈ E.carrier ↔ ((windowPlacement e z).symm x, t) ∈ windowCarrier L c := by
  obtain ⟨X, F₀, M, hstr⟩ := exists_strandedFrame
  obtain ⟨eF, rF, hvF, hoF, hcF⟩ := exists_relabelledFrame F₀ M
  refine ⟨relabelledFrame F₀ hvF hoF, fun i => ?_⟩
  obtain ⟨e, z, c, hs, hq⟩ := hstr i
  obtain ⟨L, hL, hF⟩ := hs.exists_isBandWindow
  obtain ⟨Y, G₀, E, s, hk, hstep, hE, -, -⟩ := hL.exists_saddle F₀ e z hF
  obtain ⟨-, M', -, -, hcr, -⟩ := exists_saddle_reading_of_step hL hF hE hk hstep M
    (isOutgoing_bandSlot i) (isOutgoing_bandSlot' i) (bandSlot_ne i) (canBand_bandSlot i)
    (hq _ (.inl rfl)) (hq _ (.inr rfl))
  obtain ⟨eG, rG, hvG, hoG, hcG⟩ := exists_relabelledFrame G₀
    (LinkDiagram.Relabelling.between M' (bandRelabelling i).inverse)
  have hcc : ∀ k : Fin 17, (relabelledFrame G₀ hvG hoG).toDrawing.crossingPoint k =
      (relabelledFrame F₀ hvF hoF).toDrawing.crossingPoint k := fun k =>
    (hcG k).trans ((hcr k).trans (hcF k).symm)
  refine ⟨relabelledFrame G₀ hvG hoG, E, L, e, z, c, ?_, hL, hF, hE⟩
  obtain ⟨e', h, τ, γ, h1, h2, h3, h4, h5, h6, -⟩ := hstep
  exact ⟨e', h, τ, γ, h1, h2, h3, h4, h5, h6, tracksStatic_bandStep (E := E) hcc fun k =>
    (hcF k).symm ▸ restsOver_crossingPoint hL hF hE _⟩

end FurtherProofs.DiscPair

end
