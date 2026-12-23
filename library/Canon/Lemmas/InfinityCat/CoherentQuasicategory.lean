import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentInner
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The coherent nerve of a simplicial category with Kan mapping objects is a quasicategory

An inner horn of the coherent nerve is a partial coherent diagram, which extends to a coherent
diagram by one filling of a box in a mapping object.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The coherent nerve of a simplicial category whose mapping objects are Kan complexes is a
quasicategory. -/
instance quasicategory_simplicialNerve [∀ X Y : C, KanComplex (sHom X Y)] :
    Quasicategory (SimplicialNerve C) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨obj, P, hP⟩ := exists_hornDiagram i σ₀
    obtain ⟨F, hF⟩ := P.exists_diagram_of_inner (z := ULift.up 0)
      (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) h0 hn
      (fun x => Fin.le_last x.down)
    exact ⟨yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌),
      (ι_comp_yonedaEquiv_symm_toFunctor i σ₀ P hP F hF).symm⟩

end CoherentNerve
