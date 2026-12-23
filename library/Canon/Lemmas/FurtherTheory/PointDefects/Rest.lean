import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.FurtherTheory.PointDefects.Fill

/-!
# The rest of a bordism around a piece

A piece of a bordism, inserted away from both ends, leaves a bordism out of the incoming end and
the boundary of the piece.  Filling this boundary with the piece gives the bordism back.

* `FurtherTheory.rest h`: what is left around an inserted piece.
* `FurtherTheory.toHom_eq_fill_rest`: the bordism is its rest filled with the piece.
-/

open CategoryTheory MonoidalCategory DefectTQFT
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {M N S : DefectObj E} {P : DefectBordism M N}
  {B : DefectBordism (DefectObj.empty E) S} {f : ℕ → ℕ} {R : StratifiedComplex E.Label 0}

/-- What is left of the bordism `P` around the inserted piece `B`: a bordism out of the incoming
end of `P` and the boundary of `B`, with a cylinder at both. -/
def rest (h : IsInsertion P B f R) : DefectBordism (M.tensor S) N :=
  have hW := h.isDecorated_attach_remainder
  let W := Prebordism.attach (DefectBordism.remainder M N S R P.inMap f P.outMap)
  { complex := W.complex
    inMap := W.inMap
    outMap := W.outMap
    injOn_in := hW.injOn_in
    injOn_out := hW.injOn_out
    label_in := hW.label_in
    label_out := hW.label_out
    disjoint_ends := hW.disjoint_ends
    isModelled := hW.isModelled
    cone_in := hW.cone_in
    cone_out := hW.cone_out }

/-- A bordism is its rest around an inserted piece, filled with the piece. -/
theorem toHom_eq_fill_rest (h : IsInsertion P B f R) : P.toHom = fill B.toHom (rest h).toHom := by
  have hM := Prebordism.hasEnds_cylinder M
  have hV := h.hasEnds_remainder
  have hBA := (hM.tensor B.hasEnds).comp hV.attach
  exact (Quotient.sound
    ((Prebordism.renumber_comp_collarEquiv hBA (injOn_two_mul _)
      (DefectObj.complex_tensor_empty M)).trans
      ((Prebordism.CollarEquiv.of_iso (hBA.twistIn (injOn_two_mul _)
        (DefectObj.complex_tensor_empty M)) (hM.comp P.hasEnds)
        (h.isoRelEnds_comp_attach (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hV
          (Prebordism.isoRelEnds_comp_cylinder B.hasEnds B.cone_out))).trans
        (Prebordism.cylinder_comp_collarEquiv P.hasEnds)))).symm

end FurtherTheory
