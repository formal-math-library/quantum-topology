/-
The values of the smoothings of a diagram with a triangle, before and after the third move.
-/
import Canon.Lemmas.LinkPoly.KauffmanDescent
import Canon.Lemmas.Diagram.SmoothedFlip
import Canon.Lemmas.Diagram.TrianglePlanar
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.Diagram.TriangleSmoothingIso
import Canon.Lemmas.Diagram.TriangleSmoothings

/-!
# Smoothing a crossing of a diagram with a triangle, before and after the third move

Let `a`, `b`, `c` be the corners of a triangular face of a planar diagram whose three strands lie
in three layers.  The proof that Kauffman's invariant of regular isotopy does not change when a
strand is moved across the triangle compares the two smoothings of every crossing before and
after the move.

* For a crossing away from the triangle, the triangle survives the smoothing, and the move across
  it commutes with the smoothing (`Diagram.PD.flipsTriangle_resolve_of_ne`).
* For the crossing of a corner whose opposite strand passes over both or under both strands
  through it, the smoothing that does not cut the corner off gives two codes that differ by a
  relabelling (`LinkPoly.Descent.iso_resolve_flipTriangle`), and the smoothing that cuts the
  corner off turns the triangle into a face with two sides, before and after the move, so that
  the two codes are one planar code with a strand pushed over another
  (`Diagram.PD.exists_addsBigon_resolve_flipTriangle`).

So a function with the invariance properties `LinkPoly.KauffmanDescent.Good` for diagrams with at
most `n` crossings takes the same value on the two smoothed diagrams, in each of these cases
(`LinkPoly.KauffmanDescent.value_resolve_flipTriangle_of_ne`,
`LinkPoly.KauffmanDescent.value_resolve_flipTriangle` and its forms at the other two corners).
-/

namespace Diagram

namespace PD

open LinkPoly.Descent

/-- Carrying the arcs of a code along by a permutation of the darts that fixes the darts at a
crossing commutes with either smoothing of this crossing, when the permutation keeps the code on
the sphere and the permutation that it induces on the smoothed code keeps that one on the
sphere. -/
theorem conjEdge_resolve {D : PD} (ρ : Equiv.Perm D.Dart) (hp : D.ConjPlanar ρ) {y : D.Crossing}
    (hy : ∀ d : D.Dart, d.1 = y → ρ d = d) (s : Bool) (ρ' : Equiv.Perm (D.resolve y s).Dart)
    (hp' : (D.resolve y s).ConjPlanar ρ')
    (hρ' : ∀ z, D.resolveDart y s (ρ' z) = ρ (D.resolveDart y s z)) :
    (D.resolve y s).conjEdge ρ' = (D.conjEdge ρ).resolve y s := by
  refine mk_eq_mk (funext fun x => edge_conjEdge_resolve ρ hp hy ρ' hp' hρ' x) rfl ?_ _ _ _ _ _ _
  show D.loops + D.resolveLoops y s = D.loops + (D.conjEdge ρ).resolveLoops y s
  rw [resolveLoops_conjEdge ρ hp hy]

variable {D : PD} {a b c : D.Dart}

/-- **A triangle survives a smoothing elsewhere.**  Let `a`, `b`, `c` be the corners of a
triangle whose three strands lie in three layers, and `y` a crossing away from the triangle.
Either smoothing of `y` in the diagram with the strand moved across the triangle is the
smoothing of the diagram with the strand moved across the triangle that survives in it. -/
theorem flipsTriangle_resolve_of_ne (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (ho : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c)) {y : D.Crossing}
    (hya : y ≠ a.1) (hyb : y ≠ b.1) (hyc : y ≠ c.1) (s : Bool) :
    (D.resolve y s).FlipsTriangle ((D.flipTriangle a b c).resolve y s) := by
  have ha' : D.resolveDart y s (unskip y a.1 (Ne.symm hya), a.2) = a :=
    Prod.ext (skip_unskip y a.1 (Ne.symm hya)) rfl
  have hb' : D.resolveDart y s (unskip y b.1 (Ne.symm hyb), b.2) = b :=
    Prod.ext (skip_unskip y b.1 (Ne.symm hyb)) rfl
  have hc' : D.resolveDart y s (unskip y c.1 (Ne.symm hyc), c.2) = c :=
    Prod.ext (skip_unskip y c.1 (Ne.symm hyc)) rfl
  have hne : ∀ (p q : D.Dart) (p' q' : (D.resolve y s).Dart), D.resolveDart y s p' = p →
      D.resolveDart y s q' = q → p.1 ≠ q.1 → p'.1 ≠ q'.1 := by
    intro p q p' q' hp hq hpq h
    apply hpq
    rw [← hp, ← hq]
    show skip y p'.1 = skip y q'.1
    rw [h]
  have hE : (D.resolve y s).conjEdge ((D.resolve y s).trianglePerm
      (unskip y a.1 (Ne.symm hya), a.2) (unskip y b.1 (Ne.symm hyb), b.2)
      (unskip y c.1 (Ne.symm hyc), c.2)) = (D.conjEdge (D.trianglePerm a b c)).resolve y s :=
    conjEdge_resolve (D.trianglePerm a b c) (conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃)
      (fun _ hd => trianglePerm_apply_of_fst_ne hya hyb hyc hd) s _
      (conjPlanar_trianglePerm (hne _ _ _ _ ha' hb' hab) (hne _ _ _ _ hb' hc' hbc)
        (hne _ _ _ _ ha' hc' hac) (edge_rot_resolve ha' hb' hya hyb h₁)
        (edge_rot_resolve hb' hc' hyb hyc h₂) (edge_rot_resolve hc' ha' hyc hya h₃))
      (resolveDart_trianglePerm ha' hb' hc')
  refine flipsTriangle_iff.2 ⟨(unskip y a.1 (Ne.symm hya), a.2), (unskip y b.1 (Ne.symm hyb), b.2),
    (unskip y c.1 (Ne.symm hyc), c.2), hne _ _ _ _ ha' hb' hab, hne _ _ _ _ hb' hc' hbc,
    hne _ _ _ _ ha' hc' hac, edge_rot_resolve ha' hb' hya hyb h₁,
    edge_rot_resolve hb' hc' hyb hyc h₂, edge_rot_resolve hc' ha' hyc hya h₃, ?_, ?_⟩
  · have e1 : (D.resolve y s).isOver (unskip y a.1 (Ne.symm hya), a.2) = D.isOver a :=
      congrArg D.isOver ha'
    have e2 : (D.resolve y s).isOver (unskip y b.1 (Ne.symm hyb), b.2) = D.isOver b :=
      congrArg D.isOver hb'
    have e3 : (D.resolve y s).isOver (unskip y c.1 (Ne.symm hyc), c.2) = D.isOver c :=
      congrArg D.isOver hc'
    rw [e1, e2, e3]
    exact ho
  · have hiso : ∀ E E' : PD, E = E' → E.Iso E' := fun E _ h => h ▸ Iso.refl E
    exact hiso _ _ hE

/-- The smoothing that cuts the corner of a triangle off, for the code and for the code whose
arcs `e₂` are those of the code carried along by the exchange of passages at the triangle: both
smoothed codes are one planar code with a strand pushed over another, the two crossings of the
face with two sides being those of `b` and `c`. -/
theorem exists_addsBigon_resolve_of_arcs (hD : D.IsPlanar) (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hov : D.isOver b ≠ D.isOver c) {s : Bool}
    (hs : D.isOver a = s) (e₂ : D.Dart → D.Dart) (he₂ : ∀ d, e₂ (e₂ d) = d)
    (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) :
    ∃ Z : PD, Z.IsPlanar ∧ Z.AddsBigon (D.resolve a.1 s) ∧
      Z.AddsBigon (PD.resolve
          { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s) := by
  obtain ⟨Z, f, r, hZ, hE₁, hE₂⟩ :=
    exists_erasesVia_resolve_conj_trianglePerm hD hab hbc hac h₁ h₂ h₃ hs e₂ he₂ hne₂ hp₂ heq
  have hne : unskip a.1 b.1 (Ne.symm hab) ≠ unskip a.1 c.1 (Ne.symm hac) := fun h =>
    hbc (((skip_unskip a.1 b.1 (Ne.symm hab)).symm.trans (congrArg (skip a.1) h)).trans
      (skip_unskip a.1 c.1 (Ne.symm hac)))
  have hb : ∀ i : ZMod 4, D.isOver (skip a.1 (unskip a.1 b.1 (Ne.symm hab)), i) =
      D.isOver (b.1, i) := fun i => by rw [skip_unskip]
  have hc : ∀ i : ZMod 4, D.isOver (skip a.1 (unskip a.1 c.1 (Ne.symm hac)), i) =
      D.isOver (c.1, i) := fun i => by rw [skip_unskip]
  -- the face with two sides in the smoothing of the code
  have hsm : D.smooth (fun _ => s) a = D.rot a := if_pos hs
  obtain ⟨k₁, k₂⟩ := resolve_triangle_bigon hab hac h₁ h₂ h₃ hsm
  -- the face with two sides in the smoothing of the code with the arcs `e₂`
  obtain ⟨j₁, j₂, j₃⟩ := conj_trianglePerm_rot_opp hab hbc hac h₁ h₂ h₃ heq
  have hsm' : PD.smooth { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
      (fun _ => s)
      (D.opp a) = D.rot (D.opp a) := if_pos ((D.isOver_opp a).trans hs)
  obtain ⟨k₁', k₂'⟩ := resolve_triangle_bigon
    (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ })
    (a := D.opp a) (b := D.opp b) (c := D.opp c) hab hac j₁ j₂ j₃ hsm'
  refine ⟨Z, hZ, ⟨(unskip a.1 b.1 (Ne.symm hab), b.2), (unskip a.1 c.1 (Ne.symm hac), c.2), hne,
    k₁, k₂, ?_, f, r, hE₁⟩, ⟨(unskip a.1 b.1 (Ne.symm hab), b.2 + 2),
    (unskip a.1 c.1 (Ne.symm hac), c.2 + 2), hne, k₁', k₂', ?_, f, r, hE₂⟩⟩
  · show D.isOver (skip a.1 (unskip a.1 b.1 (Ne.symm hab)), b.2) ≠
      D.isOver (skip a.1 (unskip a.1 c.1 (Ne.symm hac)), c.2)
    rw [hb, hc]
    exact hov
  · show D.isOver (skip a.1 (unskip a.1 b.1 (Ne.symm hab)), b.2 + 2) ≠
      D.isOver (skip a.1 (unskip a.1 c.1 (Ne.symm hac)), c.2 + 2)
    rw [hb, hc]
    exact fun h => hov (((D.isOver_opp b).symm.trans h).trans (D.isOver_opp c))

/-- **The smoothing that cuts the corner of a triangle off, before and after the move.**  Let
`a`, `b`, `c` be the corners of a triangle of a planar code, let the strand opposite to `a` pass
over both or under both strands through the crossing of `a`, and let this crossing be smoothed
so that `a` is joined to the next dart.  The smoothed code and the smoothed code of the diagram
with the strand moved across the triangle are one planar code with a strand pushed over
another. -/
theorem exists_addsBigon_resolve_flipTriangle (hD : D.IsPlanar) (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (hov : D.isOver b ≠ D.isOver c) {s : Bool}
    (hs : D.isOver a = s) :
    ∃ Z : PD, Z.IsPlanar ∧ Z.AddsBigon (D.resolve a.1 s) ∧
      Z.AddsBigon ((D.flipTriangle a b c).resolve a.1 s) :=
  exists_addsBigon_resolve_of_arcs hD hab hbc hac h₁ h₂ h₃ hov hs
    (D.flipTriangle a b c).edge (D.flipTriangle a b c).edge_edge (D.flipTriangle a b c).edge_ne
    (D.flipTriangle a b c).planar (PD.flipTriangle_edge hab hbc hac h₁ h₂ h₃)

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z d : R} {n : ℕ} {D : PD} {p q r : D.Dart}

/-- **The smoothings of a crossing away from a triangle have the same value before and after the
move.**  Let the values of the planar diagrams with at most `n` crossings have the invariance
properties `Good`.  For a planar diagram with `n + 1` crossings, a triangle whose three strands
lie in three layers and a crossing `y` away from it, either smoothing of `y` has the same value
as the same smoothing of the diagram with the strand moved across the triangle. -/
theorem value_resolve_flipTriangle_of_ne (hG : Good κ a z d n) (hD : D.IsPlanar)
    (hn : D.numCrossings = n + 1) (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (ho : ¬ (D.isOver p = D.isOver q ∧ D.isOver q = D.isOver r)) {y : D.Crossing}
    (hyp : y ≠ p.1) (hyq : y ≠ q.1) (hyr : y ≠ r.1) (s : Bool) :
    value κ a z d (D.resolve y s) = value κ a z d ((D.flipTriangle p q r).resolve y s) :=
  hG.triangle _ _ (hD.resolve y s) (by show D.numCrossings - 1 ≤ n; omega)
    (PD.flipsTriangle_resolve_of_ne hpq hqr hpr h₁ h₂ h₃ ho hyp hyq hyr s)

/-- The smoothings of a corner of a triangle have the same value for the diagram and for the
diagram whose arcs `e₂` are those of the diagram carried along by the exchange of passages at the
triangle, when the values of the planar diagrams with at most `n` crossings have the invariance
properties `Good`. -/
theorem value_resolve_of_arcs (hG : Good κ a z d n) (hD : D.IsPlanar)
    (hn : D.numCrossings = n + 1) (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hov : D.isOver q ≠ D.isOver r)
    (e₂ : D.Dart → D.Dart) (he₂ : ∀ x, e₂ (e₂ x) = x) (hne₂ : ∀ x, e₂ x ≠ x)
    (hp₂ : Fact (IsPlanarPairing e₂))
    (heq : ∀ x, e₂ x = D.trianglePerm p q r (D.edge ((D.trianglePerm p q r).symm x)))
    (s : Bool) :
    value κ a z d (D.resolve p.1 s) = value κ a z d
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } p.1 s) :=
          by
  have hle : (D.resolve p.1 s).numCrossings ≤ n := by
    show D.numCrossings - 1 ≤ n
    omega
  have hle' : (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
      p.1
      s).numCrossings ≤ n := by
    show D.numCrossings - 1 ≤ n
    omega
  by_cases hs : D.isOver p = s
  · obtain ⟨Z, hZ, hb₁, hb₂⟩ :=
      PD.exists_addsBigon_resolve_of_arcs hD hpq hqr hpr h₁ h₂ h₃ hov hs e₂ he₂ hne₂ hp₂ heq
    rw [hG.bigon Z _ hZ (hD.resolve p.1 s) hle hb₁, hG.bigon Z _ hZ (PD.isPlanar _) hle' hb₂]
  · obtain ⟨ε, -, h⟩ :=
      Descent.isIsoVia_resolve_of_arcs hpq hqr hpr h₁ h₂ h₃ hov e₂ he₂ hne₂ hp₂ heq hs
    exact hG.iso _ _ (hD.resolve p.1 s) hle ((PD.iso_iff _ _).2 ⟨_, _, h⟩)

/-- **The smoothings of a corner of a triangle have the same value before and after the move.**
Let the values of the planar diagrams with at most `n` crossings have the invariance properties
`Good`.  For a planar diagram with `n + 1` crossings and a triangle with corners `p`, `q`, `r`
whose strand opposite to `p` passes over both or under both strands through the crossing of `p`,
either smoothing of this crossing has the same value as the same smoothing of the diagram with
the strand moved across the triangle. -/
theorem value_resolve_flipTriangle (hG : Good κ a z d n) (hD : D.IsPlanar)
    (hn : D.numCrossings = n + 1) (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hov : D.isOver q ≠ D.isOver r) (s : Bool) :
    value κ a z d (D.resolve p.1 s) = value κ a z d ((D.flipTriangle p q r).resolve p.1 s) :=
  value_resolve_of_arcs hG hD hn hpq hqr hpr h₁ h₂ h₃ hov
    (D.flipTriangle p q r).edge (D.flipTriangle p q r).edge_edge
    (D.flipTriangle p q r).edge_ne (D.flipTriangle p q r).planar
    (PD.flipTriangle_edge hpq hqr hpr h₁ h₂ h₃) s

/-- The smoothings of the second corner of a triangle have the same value before and after the
move, when the strand opposite to this corner passes over both or under both strands through
it. -/
theorem value_resolve_flipTriangle_snd (hG : Good κ a z d n) (hD : D.IsPlanar)
    (hn : D.numCrossings = n + 1) (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hov : D.isOver r ≠ D.isOver p) (s : Bool) :
    value κ a z d (D.resolve q.1 s) = value κ a z d ((D.flipTriangle p q r).resolve q.1 s) :=
  value_resolve_of_arcs hG hD hn hqr (Ne.symm hpr) (Ne.symm hpq) h₂ h₃ h₁ hov
    (D.flipTriangle p q r).edge (D.flipTriangle p q r).edge_edge
    (D.flipTriangle p q r).edge_ne (D.flipTriangle p q r).planar
    (fun x => (PD.flipTriangle_edge hpq hqr hpr h₁ h₂ h₃ x).trans
      (by rw [D.trianglePerm_rotate hpq hqr hpr])) s

/-- The smoothings of the third corner of a triangle have the same value before and after the
move, when the strand opposite to this corner passes over both or under both strands through
it. -/
theorem value_resolve_flipTriangle_trd (hG : Good κ a z d n) (hD : D.IsPlanar)
    (hn : D.numCrossings = n + 1) (hpq : p.1 ≠ q.1) (hqr : q.1 ≠ r.1) (hpr : p.1 ≠ r.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = r) (h₃ : D.edge (D.rot r) = p)
    (hov : D.isOver p ≠ D.isOver q) (s : Bool) :
    value κ a z d (D.resolve r.1 s) = value κ a z d ((D.flipTriangle p q r).resolve r.1 s) :=
  value_resolve_of_arcs hG hD hn (Ne.symm hpr) hpq (Ne.symm hqr) h₃ h₁ h₂ hov
    (D.flipTriangle p q r).edge (D.flipTriangle p q r).edge_edge
    (D.flipTriangle p q r).edge_ne (D.flipTriangle p q r).planar
    (fun x => (PD.flipTriangle_edge hpq hqr hpr h₁ h₂ h₃ x).trans (by
      rw [D.trianglePerm_rotate hqr (Ne.symm hpr) (Ne.symm hpq),
        D.trianglePerm_rotate hpq hqr hpr])) s

end KauffmanDescent

end LinkPoly
