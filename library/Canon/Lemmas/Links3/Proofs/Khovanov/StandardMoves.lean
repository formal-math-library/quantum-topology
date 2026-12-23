import Canon.Lemmas.Links3.Proofs.Diagram.MarkedMoves
import Canon.Lemmas.Links3.Proofs.Khovanov.CurlMap
import Canon.Lemmas.Links3.Proofs.Khovanov.MirrorPairing
import Canon.Lemmas.Links3.Proofs.Khovanov.TriangleMap
import Canon.Published3.Khovanov.MoveMap

/-!
# Reidemeister moves in standard position and their mirror images

The proofs give the chain map of a Reidemeister move between planar diagrams by a relation between
chains of the two diagrams.  A positive curl and a triangle in the first configuration are official
moves in standard position with the same relation.  The mirror image of such a move is an official
move, and its relation is that of the proofs, up to a sign.

## Main results

* `Published3.Links.StandardMoves.exists_isStandardMove_curl`: positive curls.
* `Published3.Links.StandardMoves.exists_isStandardMove_triangle`: triangles.
* `Published3.Links.StandardMoves.exists_isMove_mirror`: mirror images.
-/

noncomputable section

namespace Published3.Links.StandardMoves

open Canon.LinkHomology KhovanovB Diagram Diagram.PD IsotopyMap MarkedMoves
open Canon (LinkDiagram)
open Published3.Khovanov (IsStandardMove IsMove mirrorImage KeepsDirections SameLoopDirections)

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- The directions at a crossing depend only on its sign. -/
theorem isOutgoing_congr {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (h : D.isPositive c = D'.isPositive c') (i : Fin 4) :
    D.isOutgoing (c, i) = D'.isOutgoing (c', i) :=
  congrArg (fun b => (![false, b, true, !b] : Fin 4 → Bool) i) h

/-- The official first move, with the diagram without the curl given as another code. -/
theorem isStandardMove_curl {P Q : PD} {d : P.Dart} (hd : P.edge d = P.rot d)
    (hu : P.isOver d = false) (h : P.resolve d.1 true = Q) {o : Q.Orientation} {o' : P.Orientation}
    (ho : ∀ (k : (P.resolve d.1 true).Crossing) (k' : Q.Crossing) (i : ZMod 4), (k' : ℕ) = k →
      o'.out (skip d.1 k, i) = o.out (k', i))
    (hl : SameLoopDirections ⟨Q, o⟩ ⟨P, o'⟩) :
    IsStandardMove R ⟨Q, o⟩ ⟨P, o'⟩ fun z w =>
      w = Published3.Khovanov.curlMap R hd hu fun T => z (T.cast h) := by
  subst h
  exact .curl hd hu o o' (fun k i => ho k k i rfl) hl

/-- **A positive curl.** -/
theorem exists_isStandardMove_curl (M : ReidemeisterOneData D D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hs : (M.s : ℕ) % 2 = 0) :
    ∃ ρ, IsStandardMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) ↔
        M.Corresponds R v w := by
  refine ⟨_, isStandardMove_curl (CurlMap.edge_curl M hD') (CurlMap.isOver_curl M hD' hs)
    (CurlMap.resolve_crossing M hD hD' hs) (fun k k' i hk => ?_) fun _ _ _ => rfl,
    fun v w => (CurlMap.corresponds_iff M hD hD' R hs v w).symm⟩
  have h : skip M.crossing k = M.old k' := Fin.ext <| (skip_val _ _).trans <| by
    rw [← hk]
    exact if_pos k'.isLt
  exact (congrArg (fun c => D'.isOutgoing (c, i)) h).trans
    (isOutgoing_congr (M.isPositive_eq k') i).symm

/-- **A triangle** in the first configuration. -/
theorem exists_isStandardMove_triangle (M : ReidemeisterThreeData D D') (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) :
    ∃ ρ, IsStandardMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) ↔
        M.Corresponds R v w := by
  obtain ⟨x, y, z, h, -, hR⟩ := TriangleMap.exists_corresponds_iff M hD hD'
  refine ⟨_, .triangle h _ _ (fun k i => ?_) fun _ _ _ => rfl, fun v w =>
    ((hR R v w).trans (exists_congr fun _ => eq_comm)).symm⟩
  rw [add_zero]
  exact isOutgoing_congr (M.isPositive_eq k) i

/-- The mirror image of the official code of the mirror image has the directions of the official
code. -/
theorem keepsDirections (D : LinkDiagram) (hD : D.IsPlanar) :
    KeepsDirections (X := mirrorImage (ofPlanar D.mirror (Khovanov.isPlanar_linkMirror hD)))
      (Y := ofPlanar D hD) (ofIsIsoVia (MirrorPairing.isIsoVia D hD)) := by
  have key : ∀ (b : Bool) (i : Fin 4), (![false, b, true, !b] : Fin 4 → Bool)
      (i + if b = true then 3 else 1) = (![false, !b, true, !!b] : Fin 4 → Bool) i := by
    decide
  exact ⟨fun c i => key (D.isPositive c) i, fun _ => rfl⟩

/-- **The mirror image of a move.**  Two chains correspond when they pair in the same way with
chains of the mirror images that correspond, up to a sign. -/
theorem exists_isMove_mirror (hD : D.IsPlanar) (hD' : D'.IsPlanar) {ρ₀}
    (h : IsStandardMove R (ofPlanar D.mirror (Khovanov.isPlanar_linkMirror hD))
      (ofPlanar D'.mirror (Khovanov.isPlanar_linkMirror hD')) ρ₀)
    (hn : D'.numCrossings ≠ D.numCrossings + 2) :
    ∃ ρ, IsMove R (ofPlanar D hD) (ofPlanar D' hD') ρ ∧ ∀ v w,
      ρ (Khovanov.chainsEquiv R D hD v) (Khovanov.chainsEquiv R D' hD' w) → ∀ v' w',
        ρ₀ (Khovanov.chainsEquiv R _ (Khovanov.isPlanar_linkMirror hD) v')
          (Khovanov.chainsEquiv R _ (Khovanov.isPlanar_linkMirror hD') w') →
        (-1) ^ D.numCrossings.choose 2 * (mirrorDual R D v ⬝ᵥ v') =
          (-1) ^ D'.numCrossings.choose 2 * (mirrorDual R D' w ⬝ᵥ w') := by
  refine ⟨_, .isotopy _ _ (keepsDirections D hD) (keepsDirections D' hD') (.mirror h hn),
    fun v w ⟨u, u', hrel, hu, hu'⟩ v' w' h' => ?_⟩
  rw [← MirrorPairing.symm_mirrorDual_apply hu v', ← MirrorPairing.symm_mirrorDual_apply hu' w']
  exact hrel _ _ h'

end Published3.Links.StandardMoves
