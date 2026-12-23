import Canon.Knot.SphereMirror
import Canon.Lemmas.Braid.MarkovDiagram
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.LinkPoly.Mutation.ParallelCable
import Canon.Lemmas.LinkPoly.MortonCromwell.ClosedWords
import Canon.Lemmas.LinkPoly.MortonCromwell.MirrorDiagram
import Canon.Lemmas.LinkPoly.MortonCromwell.Slide

/-!
# Diagrams of the 3-parallels of the two knots

A knot with the closure of `conwayWord` or `kinoshitaTerasakaWord` as diagram has 0-framed
3-parallels with the closure of the word `threeCable`, up to the direction of all components.

## Main results

* `LinkPoly.MortonCromwell.isDiagramOfSphere_threeCable_of_isParallelLink`: for the knot.
* `LinkPoly.MortonCromwell.isDiagramOfSphere_threeCable_sphereMirror_of_isParallelLink`: for the
  parallels of the mirror image.

Route: with a negative crossing with a fifth strand the diagram has writhe `0`, so its blackboard
cable is a diagram of the 0-framed parallel; this cable is the closure of `cableFifteen`, and
Markov moves lead to `threeCable`.
-/

open scoped Manifold ContDiff

namespace LinkPoly.MortonCromwell

open Braid Diagram

/-- The word with a negative crossing of the last strand with a fifth one. -/
def fiveWord (w : List (Fin (4 - 1) × Bool)) : List (Fin (5 - 1) × Bool) :=
  w.map (liftLetter (N := 4)) ++ [(3, false)]

/-- The crossing of `cableFifteen` that stands at the crossing `9 c + 3 a + b` of the cable of
the closure diagram of `fiveWord`. -/
def gridPlace (w : List (Fin (4 - 1) × Bool)) (x : ℕ) : ℕ :=
  x / 9 * 9 + bif ((fiveWord w).getD (x / 9) (0, true)).2 then
    3 * (2 - x % 9 % 3) + (2 - x % 9 / 3) else 8 - x % 9

/-- A diagram of a knot with another direction is a diagram of the knot or of its reverse. -/
theorem isDiagramOfSphere_or_reverse {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (o' : P.Orientation) :
    P.IsDiagramOfSphere o' K ∨ P.IsDiagramOfSphere o' K.reverse := by
  rcases P.out_eq_or_ne_of_numComponents_eq_one h.numComponents_eq o o' with e | e
  · obtain ⟨o'', ho''⟩ := o.exists_reverse
    have h2 := (h.reverse ho'').reverse (o' := o') fun d => by
      rw [ho'', Bool.not_not]
      exact (e d).symm
    exact Or.inl (by rwa [Knot.Link.reverse_reverse] at h2)
  · refine Or.inr (h.reverse fun d => ?_)
    have he := e d
    cases h1 : o.out d <;> cases h2 : o'.out d <;> simp_all

/-- The facts about a word that the kernel checks. -/
def FiveWordData (w : List (Fin (4 - 1) × Bool)) : Prop :=
  (closureDiagram (fiveWord w)).writhe (closureOrientation (fiveWord w)) = 0 ∧
    (closureDiagram (fiveWord w)).mirror.writhe
      ⟨(closureOrientation (fiveWord w)).out, (closureOrientation (fiveWord w)).out_edge,
        (closureOrientation (fiveWord w)).out_opp,
        (closureOrientation (fiveWord w)).loopDir⟩ = 0 ∧
    (∃ j, (routeGroup w)^[j] 3 = 0) ∧
    PD.IsoCarrying ((closureDiagram (fiveWord w)).cable fun _ => 3)
      (closureDiagram (cableFifteen w))
      (fun x => (closureOrientation (fiveWord w)).out
        (((closureDiagram (fiveWord w)).cableTriple (fun _ => 3) x.1).1, x.2))
      (closureOrientation (cableFifteen w)).out ∧
    PD.IsoCarrying ((closureDiagram (fiveWord w)).mirror.cable fun _ => 3).mirror
      (closureDiagram (cableFifteen w))
      (fun x => (closureOrientation (fiveWord w)).out
        (((closureDiagram (fiveWord w)).mirror.cableTriple (fun _ => 3) x.1).1, x.2))
      (closureOrientation (cableFifteen w)).out

/-- The closure diagram of `fiveWord w` is a diagram of a knot or its reverse when that of `w`
is one. -/
theorem isDiagramOfSphere_fiveWord {w : List (Fin (4 - 1) × Bool)}
    {o : (closureDiagram w).Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : (closureDiagram w).IsDiagramOfSphere o K) :
    ∃ o', (closureDiagram (fiveWord w)).IsDiagramOfSphere o' K := by
  have hm : MarkovEquiv ⟨4, BraidGroup.mk 4 (FreeGroup.mk w)⟩
      ⟨5, BraidGroup.mk 5 (FreeGroup.mk (fiveWord w))⟩ := by
    refine MarkovEquiv.of_move (Or.inr (Or.inl ⟨3, rfl, Or.inr ?_⟩))
    rw [fiveWord, BraidGroup.mk_map_liftLetter_append]
    rfl
  obtain ⟨o', ho'⟩ := (closureOrientation (fiveWord w)).exists_reverse
  rcases isDiagramOfSphere_or_reverse h (closureOrientation w) with h' | h'
  · exact ⟨_, isDiagramOfSphere_closureDiagram_of_markovEquiv hm h'⟩
  · refine ⟨o', ?_⟩
    have h2 := (isDiagramOfSphere_closureDiagram_of_markovEquiv hm h').reverse ho'
    rwa [Knot.Link.reverse_reverse] at h2

/-- The blackboard cable of a diagram of writhe `0` of a knot is, with the directions of another
orientation, a diagram of a 0-framed parallel or of its reverse. -/
theorem exists_cable_of_isParallelLink {P : PD} {o : P.Orientation} (o' : P.Orientation)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : P.IsDiagramOfSphere o K) (hw : P.writhe o' = 0)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 K L) :
    ∃ oE : (P.cable fun _ => 3).Orientation,
      (∀ x, oE.out x = o'.out ((P.cableTriple (fun _ => 3) x.1).1, x.2)) ∧
        ((P.cable fun _ => 3).IsDiagramOfSphere oE L ∨
          (P.cable fun _ => 3).IsDiagramOfSphere oE L.reverse) := by
  have h1 := h.numComponents_eq
  have hwo : P.writhe o = 0 := by
    rw [← hw]
    exact Finset.sum_congr rfl fun c _ => P.sign_eq_of_numComponents_eq_one h1 o o' c
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable_const o 3
  have hE := PD.IsDiagramOfSphere.cable_of_isParallelLink h hoE (hwo ▸ hL)
  obtain ⟨oE', hoE'⟩ := P.exists_orientation_cable_const o' 3
  refine ⟨oE', hoE', ?_⟩
  rcases P.out_eq_or_ne_of_numComponents_eq_one h1 o o' with e | e
  · obtain ⟨o'', ho''⟩ := oE.exists_reverse
    have h2 := (hE.reverse ho'').reverse (o' := oE') fun d => by
      rw [ho'', Bool.not_not, hoE, hoE', e]
    exact Or.inl (by rwa [Knot.Link.reverse_reverse] at h2)
  · refine Or.inr (hE.reverse fun d => ?_)
    rw [hoE, hoE']
    have he := e ((P.cableTriple (fun _ => 3) d.1).1, d.2)
    revert he
    cases o.out ((P.cableTriple (fun _ => 3) d.1).1, d.2) <;>
      cases o'.out ((P.cableTriple (fun _ => 3) d.1).1, d.2) <;> simp

/-- A diagram that is the closure of `cableFifteen` after a relabelling gives the diagram
`threeCable`. -/
theorem isDiagramOfSphere_threeCable {w : List (Fin (4 - 1) × Bool)}
    (hj : ∃ j, (routeGroup w)^[j] 3 = 0) {P : PD} {o : P.Orientation} {k : ℕ}
    (hi : PD.IsoCarrying P (closureDiagram (cableFifteen w)) o.out
      (closureOrientation (cableFifteen w)).out)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o L) :
    (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w)) L := by
  obtain ⟨j, hj⟩ := hj
  obtain ⟨L₀, hL₀, hd⟩ := h
  exact isDiagramOfSphere_closureDiagram_of_markovEquiv (markovEquiv_cableFifteen w hj)
    ⟨L₀, hL₀, hd.of_isoCarrying hi⟩

/-- The relabelling of the crossings of the cable is an involution. -/
theorem gridPlace_gridPlace {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) :
    ∀ x : Fin (9 * (fiveWord w).length), ∀ (h : gridPlace w x.val < 9 * (fiveWord w).length),
      gridPlace w (⟨_, h⟩ : Fin (9 * (fiveWord w).length)).val = x.val := by
  rcases hw with rfl | rfl <;> decide +kernel

/-- The relabelling stays within the crossings of the cable. -/
theorem gridPlace_lt {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) :
    ∀ x : Fin (9 * (fiveWord w).length), gridPlace w x.val < 9 * (fiveWord w).length := by
  rcases hw with rfl | rfl <;> decide +kernel

/-- The relabelling of the crossings of the cable, as a permutation. -/
def gridPerm {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) :
    Equiv.Perm (Fin (9 * (fiveWord w).length)) :=
  Function.Involutive.toPerm (fun x => ⟨gridPlace w x.val, gridPlace_lt hw x⟩) fun x =>
    Fin.ext (gridPlace_gridPlace hw x _)

/-- A twist in the last cable comes to the first. -/
theorem exists_routeGroup {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) : ∃ j, (routeGroup w)^[j] 3 = 0 := by
  rcases hw with rfl | rfl
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩

set_option maxHeartbeats 1000000 in
-- the kernel compares diagrams with 108 crossings
/-- The facts hold for the two words. -/
theorem fiveWordData {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) : FiveWordData w := by
  rcases hw with rfl | rfl
  · exact ⟨by decide +kernel, by decide +kernel, exists_routeGroup (.inl rfl),
      ⟨by decide +kernel, (finCongr (by decide +kernel)).trans
        ((gridPerm (.inl rfl)).trans (finCongr (by decide +kernel))), fun _ => 0,
        by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, (finCongr (by decide +kernel)).trans
        ((gridPerm (.inl rfl)).trans (finCongr (by decide +kernel))), fun _ => 0,
        by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  · exact ⟨by decide +kernel, by decide +kernel, exists_routeGroup (.inr rfl),
      ⟨by decide +kernel, (finCongr (by decide +kernel)).trans
        ((gridPerm (.inr rfl)).trans (finCongr (by decide +kernel))), fun _ => 0,
        by decide +kernel, by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, (finCongr (by decide +kernel)).trans
        ((gridPerm (.inr rfl)).trans (finCongr (by decide +kernel))), fun _ => 0,
        by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- **The parallels of a knot with the closure of one of the two words as diagram.**  The closure
of `threeCable`, directed along the braid, is a diagram of a 0-framed 3-parallel or of its
reverse. -/
theorem isDiagramOfSphere_threeCable_of_isParallelLink {w : List (Fin (4 - 1) × Bool)}
    (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord) {o : (closureDiagram w).Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : (closureDiagram w).IsDiagramOfSphere o K)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 K L) :
    (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w)) L ∨
      (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w))
        L.reverse := by
  obtain ⟨hwr, -, hj, hi, -⟩ := fiveWordData hw
  obtain ⟨o', h'⟩ := isDiagramOfSphere_fiveWord h
  obtain ⟨oE, hoE, hE⟩ :=
    exists_cable_of_isParallelLink (closureOrientation (fiveWord w)) h' hwr hL
  rw [← funext hoE] at hi
  exact hE.imp (isDiagramOfSphere_threeCable hj hi) (isDiagramOfSphere_threeCable hj hi)

/-- **The parallels of the mirror image.**  If the closure of one of the two words is a diagram of
the mirror image of a knot, the closure of `threeCable` is a diagram of the mirror image of a
0-framed 3-parallel of the knot or of that of its reverse. -/
theorem isDiagramOfSphere_threeCable_sphereMirror_of_isParallelLink
    {w : List (Fin (4 - 1) × Bool)} (hw : w = conwayWord ∨ w = kinoshitaTerasakaWord)
    {o : (closureDiagram w).Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : (closureDiagram w).IsDiagramOfSphere o K.sphereMirror)
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) 0 K L) :
    (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w))
        L.sphereMirror ∨
      (closureDiagram (threeCable w)).IsDiagramOfSphere (closureOrientation (threeCable w))
        L.reverse.sphereMirror := by
  obtain ⟨-, hwr, hj, -, hi⟩ := fiveWordData hw
  obtain ⟨o', h'⟩ := isDiagramOfSphere_fiveWord h
  have hm := isDiagramOfSphere_mirror h'
  rw [sphereMirror_sphereMirror_eq] at hm
  obtain ⟨oE, hoE, hE⟩ := exists_cable_of_isParallelLink _ hm hwr hL
  have hi' : PD.IsoCarrying ((closureDiagram (fiveWord w)).mirror.cable fun _ => 3).mirror
      (closureDiagram (cableFifteen w)) oE.out (closureOrientation (cableFifteen w)).out := by
    obtain ⟨hl, e, r, he, hov, hdir⟩ := hi
    exact ⟨hl, e, r, he, hov, fun c i => (hdir c i).trans (hoE (c, i)).symm⟩
  exact hE.imp (fun hd => isDiagramOfSphere_threeCable hj hi' (isDiagramOfSphere_mirror hd))
    fun hd => isDiagramOfSphere_threeCable hj hi' (isDiagramOfSphere_mirror hd)

end LinkPoly.MortonCromwell
