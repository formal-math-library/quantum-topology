/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Loops at the ends of paths gauge the holonomy

The holonomy of a path is read with paths from the images of its ends to the base point.  Loops
put after these paths change it by their values.

## Main results

* `DefectTQFT.SurgeryHQFT.holonomy_trans_loops`: the change.
-/

open AlgebraicTopology HQFT HQFT.StateSum

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] {x : X}
  (φ : FundamentalGroup.Concat X x ≃* G) {M : Type} [TopologicalSpace M] (g : C(M, X))

/-- Loops after the paths of the vertices gauge the holonomy. -/
theorem holonomy_trans_loops {a b : M} (γa : Path (g a) x) (γb : Path (g b) x) (qa qb : Path x x)
    (p : Path a b) :
    holonomy φ g (γa.trans qa) (γb.trans qb) p =
      (φ (FundamentalGroup.Concat.mk qa))⁻¹ * holonomy φ g γa γb p *
        φ (FundamentalGroup.Concat.mk qb) := by
  have hq : ∀ {a : M} (γa : Path (g a) x) (qa : Path x x),
      holonomy φ g γa (γa.trans qa) (Path.refl a) = φ (FundamentalGroup.Concat.mk qa) :=
    fun {a} γa qa => congrArg φ (concatMk_congr (Path.Homotopic.Quotient.eq.1 (by
      rw [show (Path.refl a).map g.continuous = Path.refl (g a) from rfl]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans])))
  have hinv : holonomy φ g (γa.trans qa) γa (Path.refl a) =
      (φ (FundamentalGroup.Concat.mk qa))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hq γa qa, ← holonomy_trans φ g (γa.trans qa) γa (γa.trans qa),
      holonomy_congr φ g (.refl _) (.refl _) (Path.Homotopic.trans_refl (Path.refl a)),
      holonomy_refl]
  rw [holonomy_congr φ g (.refl _) (.refl _)
      (((Path.Homotopic.refl_trans p).hcomp (.refl (Path.refl b))).trans
        (Path.Homotopic.trans_refl p)).symm,
    holonomy_trans φ g (γa.trans qa) γb (γb.trans qb),
    holonomy_trans φ g (γa.trans qa) γa γb, hinv, hq]

end DefectTQFT.SurgeryHQFT

end
