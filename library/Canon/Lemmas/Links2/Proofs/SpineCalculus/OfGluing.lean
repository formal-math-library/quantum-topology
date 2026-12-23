import Canon.Lemmas.SpineCalculus.Moves.OfGluing
import Canon.Published2.FacePairing
import Canon.Published2.FacePairing.Triangulation

/-!
# Triangulations from a pairing of sides and maps of the tetrahedra

The proofs about spines triangulate a space by a pairing of the sides of tetrahedra and maps of
these tetrahedra into the space.  Officially the same data give
`Published2.FacePairing.triangulation`.  The two triangulations are equal, for all data: they have
the same tetrahedra and the same faces, glued in the same way, and the same homeomorphism onto the
space.

## Main results

* `Published2.Links.SpineCalculus.facePairing_triangulationOfGluing`: the two triangulations are
  equal, and their face pairing is the given one.
-/

open TuraevViro SpineCalculus Published2.FacePairing

namespace Published2.Links.SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A triangulation does not change when its pairs of sides and the images of its points are
described in another way. -/
theorem gluedTetrahedra_eq_mk (T : GluedTetrahedra M) {i : Fintype T.Tet} {j : Fintype T.Face}
    {side : T.Face × Bool ≃ T.Tet × Fin 4} {h hi} {e : GluedSpace side T.perm T.ideal ≃ₜ M}
    (hside : T.side = side) (he : ∀ p, T.homeo (Quot.mk _ p) = e (Quot.mk _ p)) :
    T = @GluedTetrahedra.mk M _ T.Tet T.Face i j side T.perm h T.ideal hi e := by
  obtain ⟨Tet, Face, s, perm, h, ideal, hi, e'⟩ := T
  subst hside
  obtain rfl : e' = e := Homeomorph.ext (by rintro ⟨p⟩; exact he p)
  congr 1 <;> exact Subsingleton.elim _ _

variable [T2Space M] {τ : Type} [Fintype τ]
  {g : TetrahedralGluing τ} {F : τ → stdSimplex ℝ (Fin 4) → M} (hF : ∀ t, Continuous (F t))
  (hglue : ∀ p q, g.Glued p q → F p.1 p.2 = F q.1 q.2)
  (hbij : Function.Bijective (Quot.lift (fun p => F p.1 p.2) hglue : g.space → M))

/-- The triangulation of the proofs and the official one are equal, for every pairing of sides and
all maps of the tetrahedra that triangulate the space, and their face pairing is the given one. -/
theorem facePairing_triangulationOfGluing :
    triangulationOfGluing g hF hglue hbij = triangulation g (fun t => ⟨F t, hF t⟩) hglue hbij ∧
      facePairing (triangulation g (fun t => ⟨F t, hF t⟩) hglue hbij) = g := by
  let T := triangulation g (fun t => ⟨F t, hF t⟩) hglue hbij
  exact ⟨gluedTetrahedra_eq_mk (triangulationOfGluing g hF hglue hbij) (Equiv.ext fun _ => rfl)
      fun _ => rfl,
    (SharedLemmasB.TetrahedralGluings.existsUnique_hasSamePairings T).unique
      (fun f => ⟨T.neighbourSide_side_false f, T.gluingPerm_side_false f⟩)
      (SharedLemmasB.TetrahedralGluings.hasSamePairings_ofGluing g _)⟩

end Published2.Links.SpineCalculus
