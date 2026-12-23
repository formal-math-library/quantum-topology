/-
The top of the tower of a rational homology sphere.
-/
import Canon.HeegaardFloer.Involutive.Proofs.CobordismOfInputs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.TopCycles

/-!
# The top of the tower of a rational homology sphere

The minus complex of a rational homology sphere is graded and its homology is one tower up to
torsion.  So it has a correction term, and its homology modulo torsion and the multiples of the
variable is a line.

## Main results

* `FurtherProofs.FloerNaturality.exists_isCorrectionTerm`: the correction term.
* `FurtherProofs.FloerNaturality.finrank_towerTop`: the line.
-/

open FurtherTheory.FloerNaturality FloerTheory.InvolutiveCobordism FloerAnalysis HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass}
  (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier) {deg : DegreeFamily}
  {n : FloerVertex X Flavour.minus s}
  {gr : n.diagram.spinGenerators s × Flavour.minus.levels → ℤ} {c : ℚ}
  (h : n.IsMinusGrading deg gr c)
include hY h

/-- The minus complex of a rational homology sphere has a correction term. -/
theorem exists_isCorrectionTerm :
    ∃ d, HeegaardFloer.IsCorrectionTerm n.chainU n.chainDifferential gr (c + 2) d := by
  obtain ⟨-, -, d, -, -, hd, -⟩ := exists_correctionTerms hY h (ι := LinearMap.id)
    ((hasDegree_iff_self h (k := 0) _).2 (Involutive.LocalMap.isHomogeneous_id gr))
    IsEquivariantChainMap.id.homotopic .id
  exact ⟨d, hd⟩

/-- **The top of the tower is a line.** -/
theorem finrank_towerTop : Module.finrank (ZMod 2) (towerTop.obj (vertexComplex n)) = 1 := by
  obtain ⟨d, hd⟩ := exists_isCorrectionTerm hY h
  have hU := commute_chainU hY h
  obtain ⟨k, a, ha, -⟩ := exists_isTowerTop hU hd
  exact finrank_top_eq_one ha.cycle (fun hl => ha.notMem _
    (ha.exists_pow_mem hU (isHomogeneous_chainU h) (isHomogeneous_chainDifferential hY h) ha.mem
      hl).choose_spec) fun b hb => ha.exists_sub_smul_mem hU (isHomogeneous_chainU h)
        (isHomogeneous_chainDifferential hY h) (hasOneTower hY h) hb

end FurtherProofs.FloerNaturality
