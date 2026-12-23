/-
The hooks of a knot complex beyond the genus are lines.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.GridLevelPieces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.LevelBound
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.HatCone.HookStep

/-!
# Hooks beyond the genus

Hat grid homology vanishes in the Alexander gradings beyond the genus, on both sides by symmetry.
So the points `(0, a)` of a knot complex of `K` with `|a| > g(K)` are acyclic and the hat space of
`A⁺ₛ` is a line for `g(K) ≤ |s|`.

## Main results

* `DehnSurgery.finrank_hatSpace_eq_one_of_genus_le`
-/

noncomputable section

open HeegaardFloer KnotFloer FurtherProofs.RationalSurgery.KnotFloer FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis Module
open scoped Manifold DirectSum

namespace FurtherProofs.RationalSurgery.DehnSurgery

open Metric (sphere)

/-- **Beyond the genus the hat spaces are lines.** -/
theorem finrank_hatSpace_eq_one_of_genus_le
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {G : Type}
    {C : KnotComplex G} (hmodel : GridConcordance.IsHatKnotComplex K (SurgeryFormula.knotColumn C))
    (hcol : SurgeryFormula.HasSphereColumn C) (hC : HasFlipEquivalence C) {s : ℤ}
    (hs : (Knot.genus K : ℤ) ≤ |s|) :
    finrank (ZMod 2) (HatCone.hatSpace C s) = 1 := by
  classical
  have := C.finite_generator
  refine HatCone.finrank_hatSpace_eq_one_of_point_eq_zero hcol hC (fun a ha => ?_) hs
  by_contra hne
  refine absurd ha (not_lt.2 ?_)
  obtain ⟨n, E, hE⟩ := hmodel.1
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  obtain ⟨e⟩ := Surgery.nonempty_directSum_gridHomology_equiv_levelPiece
    (C := SurgeryFormula.knotColumn C) (0 : Fin (m + 2)) hE.comp_eq (hmodel.2 _ E hE 0) a
  have hnt : Nontrivial (⨁ d : ℤ,
      E.gridHomology (ZMod 2) (fun _ => 1) {(0 : Fin (m + 2))} d fun _ => (a : ℚ)) := by
    refine Module.nontrivial_of_finrank_pos (R := ZMod 2) (Nat.pos_of_ne_zero fun h0 => hne ?_)
    rw [← Surgery.finrank_levelPiece_columnComplex]
    exact e.finrank_eq.symm.trans h0
  have ha' : a ∈ Grid.levelSupport (SurgeryFormula.knotColumn C) :=
    (Grid.mem_levelSupport_iff_gridHomology hmodel hE 0 a).2
      ((DirectSum.nontrivial_iff_exists _).1 hnt)
  exact abs_le'.2 ⟨Grid.le_genus_of_mem_levelSupport hmodel ha',
    Grid.le_genus_of_mem_levelSupport hmodel
      ((Grid.mem_levelSupport_neg_of_isHatKnotComplex hmodel a).1 ha')⟩

end FurtherProofs.RationalSurgery.DehnSurgery

end
