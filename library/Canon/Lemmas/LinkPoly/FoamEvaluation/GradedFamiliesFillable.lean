/-
The colourings of a web with dual families can be filled.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies

/-!
# Colourings of webs with dual families

The pairing matrix of dual families is the product of two square matrices indexed by the
colourings, so no colouring has a zero column in the first: every colouring can be filled.

* `GlFoam.HasDualFamilies.isFillable`: the colourings can be filled.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ : PlaneWeb}

/-- **Every colouring of a web with dual families can be filled.** -/
theorem HasDualFamilies.isFillable (h : HasDualFamilies N Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) : IsFillable γ := by
  classical
  by_contra hne
  obtain ⟨n, d, u, v, -, -, hdet, hmoy⟩ := h
  set P : Matrix (Fin n) (Fin n) (SymPoly N ℚ) :=
    Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)
  let e : {γ // γ ∈ Γ.colourings N} ≃ Fin n := Fintype.equivFinOfCardEq (card_colourings_eq hmoy)
  set γ₀ : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  set U : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun a i => colourRow N (u a) (e.symm i)
  set V : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun i b => colourColumn N (v b) (e.symm i)
  have hP : P.map (symPolyMap N) = U * V := by
    ext a b
    rw [Matrix.map_apply, Matrix.mul_apply]
    exact (foamPairing_colour (u a) (v b)).trans
      (e.symm.sum_comp fun γ => colourRow N (u a) γ * colourColumn N (v b) γ).symm
  have hU : U.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (e γ₀) fun a => by
    show colourRow N (u a) (e.symm (e γ₀)) = 0
    rw [Equiv.symm_apply_apply]
    exact Finset.sum_eq_zero fun F _ => by
      simp [γ₀, colourVector_eq_zero F hne]
  have h0 := (symPolyMap N).map_det P
  rw [RingHom.mapMatrix_apply, hP, Matrix.det_mul, hU, zero_mul] at h0
  exact hdet (symPolyMap_injective N (h0.trans (map_zero _).symm))

end GlFoam
