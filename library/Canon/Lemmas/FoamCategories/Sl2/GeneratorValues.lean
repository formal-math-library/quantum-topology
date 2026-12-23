/-
The values of the foamation on generating diagrams.
-/
import Canon.Lemmas.FurtherNotions.Foamation.FoamationValues

/-!
# The values of the foamation on generating diagrams

* `FoamCat.Sl2.foamation_map₂_generator`: the foamation takes every generating diagram of Lauda,
  Queffelec and Rose to the foam that they draw for it.
-/

open CategoryTheory Bicategory PresentedBicategory KacMoody

namespace FoamCat.Sl2

variable {m : ℕ}

/-- **The foamation takes every generating diagram to the foam that is drawn for it.** Let `g` be a
generating diagram from the word `w` to the word `w'` in `E_i` and `F_i`, and let the shifts `s` and
`t` differ by its degree. The diagram of the source is `sourceSign` times the one of the library
with the same picture, and the 2-functor sends it, as a 2-morphism from `w{s}` to `w'{t}`, to
`generatorFoam`. -/
theorem foamation_map₂_generator (N : ℕ) (g : SlGen m) (mu : Fin (m - 1) → ℤ)
    (hd : wordAct (act (slRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (slRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ)
    (hst : s - t = g.deg (QuantumGroup.glCartan m) (slCoroot m)
      (leftDeg (QuantumGroup.glCartan m) (slCoroot m))) :
    (CategorifiedSl.foamation N).1.map₂
        (SlDiagrams.matrix ((sourceSign true g : ℤ) • FreeAlgebra.ι ℤ ([], g, []))
          (wordSum (g.dom leftDom) (g.reg leftReg) mu hd s)
          (wordSum (g.cod leftCod) (g.reg leftReg) mu hc t)) =
      generatorFoam true N g _ _ := by
  have h := rep_slMatrix_word (hd := hd) (hc := hc) (s := s) (t := t)
    (Submodule.smul_mem _ (sourceSign true g : ℤ) (gen_mem_cells g (hd.trans hc.symm)))
    (Submodule.smul_mem _ (sourceSign true g : ℤ)
      (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hst.symm))
  have e : diagramFoam true (ofWeight N (weightFrom true (g.reg leftReg)))
      ((sourceSign true g : ℤ) • FreeAlgebra.ι ℤ ([], g, [])) =
        drawnFoam true g (ofWeight N (weightFrom true (g.reg leftReg))) := by
    rw [map_smul, FurtherNotions.Foamation.diagramFoam_gen, FurtherTheory.sourceFoam, smul_smul,
      Int.units_coe_mul_self, one_smul]
  exact (FurtherNotions.Foamation.map₂_eq N h).trans
    (congrArg (fun ρ => Foam.matrix ρ (ladders N _) (ladders N _)) e)

end FoamCat.Sl2
