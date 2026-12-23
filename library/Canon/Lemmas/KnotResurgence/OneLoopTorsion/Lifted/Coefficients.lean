/-
The coefficients of the adjoint torsion of a decorated ideal gluing.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Aspherical
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.EdgeLabels
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.SpineComplex
import Canon.Lemmas.Torsion.AdjointChoices
import Canon.Lemmas.Triangulation.UniversalChains.TwistedBlocks

/-!
# Coefficients

The adjoint representation of a holonomy whose crossings are the transitions of a decoration
takes the loops through the sides to the adjoint transitions.  Gaussian parity triangular
matrices of a representation give such matrices on the group ring, and the interior of a
hyperbolic gluing is covered by a convex half space.

* `TuraevViro.GluedTetrahedra.Decoration.adTrans_eq_coeffHom`: the transitions.
* `Torsion.isParityTriangular_representationBlocks`: parity on the group ring.
* `TuraevViro.IdealDeveloping.exists_convexCover`: the covering.
-/

noncomputable section

open Matrix Hyperbolic
open scoped MatrixGroups

namespace Torsion

/-- Parity triangular matrices on a group give such matrices on its group ring. -/
theorem isParityTriangular_representationBlocks {G : Type*} [Monoid G] {k : ℕ} {c : Fin k → Bool}
    (r : G →* Matrix (Fin k) (Fin k) GaussianInt) (hr : ∀ g, IsParityTriangular c c (r g))
    (x : MonoidAlgebra ℤ G) : IsParityTriangular c c (representationBlocks r x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact IsParityTriangular.zero
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | single g a =>
    rw [representationBlocks_single]
    induction a using Int.induction_on with
    | zero => rw [zero_smul]; exact IsParityTriangular.zero
    | succ i ih => rw [add_smul, one_smul]; exact ih.add (hr g)
    | pred i ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact ih.add (hr g).neg

end Torsion

namespace TuraevViro

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The covering of the interior by the half space.** -/
theorem IdealDeveloping.exists_convexCover (hI : ∀ t a, T.ideal t a)
    (S : Hyperbolic.CompleteStructure (InteriorSpace T)) (x₀ : M) :
    ∃ (C : Set (ℂ × ℝ)) (_ : Convex ℝ C) (p : C(C, InteriorSpace T)) (_ : IsCoveringMap p)
      (c₀ : C), p c₀ = IdealDeveloping.retract hI x₀ := by
  have hcov := S.proj_isQuotientCoveringMap.isCoveringMap
  let e := Hyperbolic.UpperHalfSpace.homeomorphSubtype
  obtain ⟨q, hq⟩ := S.proj_isQuotientCoveringMap.surjective (IdealDeveloping.retract hI x₀)
  refine ⟨{q : ℂ × ℝ | 0 < q.2}, convex_halfSpace_gt (LinearMap.snd ℝ ℂ ℝ).isLinear 0,
    ⟨S.proj ∘ e.symm, hcov.continuous.comp e.symm.continuous⟩, hcov.comp_homeomorph e.symm, e q,
    ?_⟩
  show S.proj (e.symm (e q)) = _
  rw [e.symm_apply_apply, hq]

variable (D : T.Decoration) {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- **The transitions are the images of the loops through the sides.** -/
theorem GluedTetrahedra.Decoration.adTrans_eq_coeffHom
    (htrans : ∀ f, (D.trans (T.side (f, false)).1 (T.side (f, false)).2 :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f))
    (hinv : ∀ t b, D.trans (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (D.trans t b)⁻¹)
    (t : T.Tet) (b : Fin 4) :
    D.adTrans t b = TriangulationB.coeffHom (adjointPSL.comp ρ) (T.sideLoop γ t b) := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [T.sideLoop_side_false]
    simp only [TriangulationB.coeffHom, MonoidHom.comp_apply, ← htrans]
    rfl
  · have h := hinv (T.side (f, false)).1 (T.side (f, false)).2
    rw [T.neighbourSide_side_false] at h
    rw [T.sideLoop_side_true]
    simp only [TriangulationB.coeffHom, MonoidHom.comp_apply, map_inv, ← htrans, adTrans, h]
    rw [← map_inv, ← QuotientGroup.mk_inv]
    rfl

end TuraevViro

end
