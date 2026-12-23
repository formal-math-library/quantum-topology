/-
The table of the figure-eight knot complement and the official gluing of two tetrahedra.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightTable
import Canon.Geometry.Hyperbolic.FigureEight
import Canon.Lemmas.Links2.Proofs.GluedTetrahedra.Table
import Canon.Lemmas.Topology.TetrahedralGluing.Iso

/-!
# The gluing of the figure-eight knot complement

`Hyperbolic.figureEightTable` codes a gluing of two tetrahedra, with all corners ideal. This gluing
is isomorphic to the official one, `FigureEightKnot.gluing`: the vertices of the first tetrahedron
are renamed by the exchange of `1` and `3`, those of the second by the exchange of `0` and `1`. So
the glued space of the table is the space of the official gluing less its vertices.
-/

namespace Published2.Links.FigureEight

open GluedTetrahedra

/-- The face pairings of the first tetrahedron that the table codes. -/
def codedPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩,
    ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩,
    ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩]

/-- The gluing of two tetrahedra that the table codes. -/
def codedGluing : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, if f.1 = 0 then f.2 + 1 else f.2 - 1)
  vertexMap f := if f.1 = 0 then codedPerm f.2 else (codedPerm (f.2 - 1))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The table codes this gluing, with all corners ideal. -/
theorem figureEightTable_eq_table :
    Hyperbolic.figureEightTable = table codedGluing fun _ => 15 :=
  rfl

/-- The gluing that the table codes is isomorphic to the official one. -/
theorem codedGluing_isIso : codedGluing.IsIso FigureEightKnot.gluing :=
  ⟨Equiv.refl _, ![Equiv.swap 1 3, Equiv.swap 0 1], by decide⟩

/-- The glued space of the table is the space of the official gluing less its vertices. -/
theorem nonempty_space_figureEightTable_homeomorph :
    Nonempty (Canon.GluedTetrahedra.Space Hyperbolic.figureEightTable ≃ₜ
      ↥(Set.range fun x : Fin 2 × Fin 4 => FigureEightKnot.gluing.vertex x.1 x.2)ᶜ) := by
  obtain ⟨φ, hφ⟩ := codedGluing_isIso.exists_homeomorph
  have h15 : ∀ a : Fin 4, Nat.testBit 15 a = true := by decide
  have hset : {x | ∃ (i : Fin 2) (a : Fin 4), Nat.testBit 15 a ∧ x = codedGluing.vertex i a} =
      Set.range fun x : Fin 2 × Fin 4 => codedGluing.vertex x.1 x.2 := by
    ext x
    exact ⟨fun ⟨i, a, _, h⟩ => ⟨(i, a), h.symm⟩, fun ⟨y, h⟩ => ⟨y.1, y.2, h15 _, h.symm⟩⟩
  refine ⟨(spaceHomeomorph codedGluing fun _ => 15).trans (φ.subtype fun x => ?_)⟩
  rw [hset, ← hφ, ← Set.image_compl_eq φ.bijective]
  exact φ.injective.mem_set_image.symm

end Published2.Links.FigureEight
