/-
Wehrli's formal bracket is Bar-Natan's with coefficients in the field with two elements.
-/
import Canon.BarNatan.FormalBracket
import Canon.Khovanov.Mutation

/-!
# Wehrli's formal bracket and Bar-Natan's

Wehrli takes the formal Khovanov bracket of Bar-Natan with coefficients in `𝔽₂`.  Without its shifts
the complex `KhovanovB.Wehrli.formalBracket T` of a tangle diagram `T` is the image of the complex
`BarNatan.formalBracket T`.

## Main result

* `KhovanovB.Wehrli.mapHomologicalComplex_formalBracket`
-/

open CategoryTheory BarNatan

noncomputable section

namespace KhovanovB.Wehrli

/-- **Wehrli's bracket is Bar-Natan's modulo two.**  For every tangle diagram the bracket of Wehrli,
with its shifts forgotten, is the image of the formal Khovanov bracket of Bar-Natan in the additive
closure of the category of cobordisms with coefficients in `𝔽₂`. -/
theorem mapHomologicalComplex_formalBracket {s : List Bool} (T : OrientedTangleDiagram s) :
    ((ShiftedEll.forget s.length).mapMat_.mapHomologicalComplex _).obj (formalBracket T) =
      ((Free.lift ℤ (toEll s.length)).mapMat_.mapHomologicalComplex _).obj
        (BarNatan.formalBracket T).obj := by
  refine HomologicalComplex.ext rfl fun r r' h => ?_
  obtain rfl : r + 1 = r' := h
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  funext e e'
  have hd : ((formalBracket T).d r (r + 1) e e').1 = edgeMor T e.1 e'.1 := by
    simp only [formalBracket, CochainComplex.of.d, ↓reduceDIte, eqToHom_refl]
    exact congrArg Subtype.val
      (congr_fun₂ (Category.comp_id (obj := Mat_ (ShiftedEll s.length)) _) e e')
  refine hd.trans ?_
  change edgeMor T e.1 e'.1 =
    (Free.lift ℤ (toEll s.length)).map (cubeEdge T.cubeFreeMap inferInstance e.1 e'.1)
  unfold edgeMor cubeEdge
  split_ifs with he
  · rw [Functor.map_zsmul, cubeSign, CobEll.zsmul_neg_one_pow]
    exact ((Free.lift_map_single ℤ (toEll s.length) (Cob3.homMk (T.cubeCob e.1 e'.1)) 1).trans
      (one_smul ℤ _)).symm
  · exact (Functor.map_zero _ _ _).symm

end KhovanovB.Wehrli

end
