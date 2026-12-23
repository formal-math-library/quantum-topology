/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation
import Canon.Lemmas.Unicity.Density
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Characters of a simply connected group

The root elements generate the points of a simply connected split group, and a character is
constant on each root group.  So the characters are trivial, and representations have determinant
one.

## Main results

* `HopfAlgebra.CellDatum.eq_one_of_isGroupLikeElem`: the characters are trivial.
* `HopfAlgebra.CellDatum.det_coeff_eq_one`: the determinants of representations.
-/

noncomputable section

open Coalgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H] [AddCommGroup X]
  [AddCommGroup Y] [Module.Finite ℤ X] (D : CellDatum ℂ H ι X Y)

/-- **The characters of a simply connected group are trivial.** -/
theorem eq_one_of_isGroupLikeElem (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {a : H}
    (ha : IsGroupLikeElem ℂ a) : a = 1 := by
  have : IsReduced H := isReduced_of_charZero (k := ℂ)
  have hmul (g g' : Points ℂ H ℂ) : (g * g').toAlgHom a = g.toAlgHom a * g'.toAlgHom a := by
    have h := congrArg (fun φ => φ.ofConv a) (Points.toConvForm_mul g g')
    simpa [Points.toConvForm, LinearMap.convMul_def, ha.comul_eq_tmul_self] using h
  have h1 : (1 : Points ℂ H ℂ).toAlgHom a = 1 := by
    rw [Points.toAlgHom_one_apply, ha.counit_eq_one, map_one]
  have h (g : Points ℂ H ℂ) : g.toAlgHom a = 1 := by
    have hg : g ∈ D.elementary ℂ := D.elementary_eq_top hD ℂ ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, r, rfl⟩ := hg
      obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.1 (ha.isUnit.map (D.root i))
      have h0 := (D.isRootHom i).coeff_zero a
      rw [← hc, Polynomial.coeff_C_zero, ha.counit_eq_one] at h0
      rw [x, rootPoint, Points.toAlgHom_ofAlgHom, AlgHom.comp_apply, ← hc, h0, map_one, map_one]
    | one => exact h1
    | mul g g' _ _ hg hg' => rw [hmul, hg, hg', one_mul]
    | inv g _ hg =>
      have h2 := hmul g g⁻¹
      rwa [mul_inv_cancel, h1, hg, one_mul, eq_comm] at h2
  by_contra hne
  obtain ⟨f, hf⟩ := Unicity.exists_algHom_apply_ne_zero (k := ℂ) (sub_ne_zero.2 hne)
  refine hf ?_
  rw [map_sub, map_one, sub_eq_zero, ← Points.toAlgHom_ofAlgHom f, h]

/-- **Representations of a simply connected group have determinant one.** -/
theorem det_coeff_eq_one (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (V : FDComod.{0, 0} ℂ H)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ V) : (Matrix.of (FDComod.coeff V b)).det = 1 :=
  D.eq_one_of_isGroupLikeElem hD (isGroupLikeElem_det (FDComod.isComatrix_coeff V b))

end HopfAlgebra.CellDatum
