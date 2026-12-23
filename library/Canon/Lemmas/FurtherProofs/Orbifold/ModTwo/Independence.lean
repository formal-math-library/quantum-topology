/-
Exactness modulo two does not depend on the metric and the perturbation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MiddleSlice
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.MiddleSlice

/-!
# Independence of the data modulo two

Two slices with isomorphic bundles may have different metrics and perturbations.  One of them lies
in the middle of the cylinder over the other.  So if all cycles modulo two of the one are
boundaries, then this is so for the other.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.IsExact.of_isCovered`
-/

open scoped Quaternion
open Matrix Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open Bordism

/-- **Exactness modulo two** for isomorphic bundles. -/
theorem IsExact.of_isCovered {K N : ModTwoSlice} (hK : K.IsExact)
    {φ : OpenPartialHomeomorph K.datum.Slice N.datum.Slice}
    {U : K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hs : φ.source = univ) (ht : φ.target = univ)
    (h : K.datum.frame.IsPositive N.datum.frame φ) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : K.datum.bundle.IsCovered N.datum.bundle.toMetricBundle φ U) : N.IsExact := by
  have : ConnectedSpace (SliceType.datum N).Slice := N.connectedSpace
  obtain ⟨X, L, R, Y, left, right, b, b', j, V, hX, hY, hj⟩ :=
    SliceType.exists_isComposite_middle (N := N) (K := K) N.datum.hasIndexStep hs ht h hU hF
  let u (M : ModTwoSlice) : M.datum.Symmetries Empty :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hu (M : ModTwoSlice) : (u M).Detects := (u M).detects_of_isEmpty
    (M.exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩)
  have h0 {ι κ : Type} {N : ι → ModTwoSlice} {N' : κ → ModTwoSlice} {X : Bordism N N'}
      {U : Empty → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : ∀ e, (slice N N' e).Symmetries Empty} :
      X.IsSymmetry U u := ⟨isEmptyElim, fun _ => ⟨0, isEmptyElim⟩, fun _ => ⟨0, isEmptyElim⟩⟩
  have hu' (e : Unit ⊕ Unit) : (lineSymmetries (u N) e).Detects := by
    rcases e with e | e <;> exact hu N
  obtain ⟨c, hc, -⟩ :=
    (h0 (X := X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm)
      (U := isEmptyElim) (u := lineSymmetries (u N))).exists_isKeptCount hu'
  obtain ⟨c', hc', -⟩ := (h0 (X := Y) (U := isEmptyElim)
    (u := lineSymmetries (u N))).exists_isKeptCount hu'
  obtain ⟨(f : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N)), -, hf⟩ :=
    hj.exists_boundary_eq h0 h0 isEmptyElim hu' hc hc'
  obtain ⟨f', hf'⟩ := hY.exists_boundary_eq hc'
  obtain ⟨m, m', n, hm, hm', -, hn⟩ := hX.exists_homotopy (u := u N) (k := u K) h0 h0 h0 (hu N)
    (hu K) hc (f := f + f') isEmptyElim (by
      have h1 (p q r : ZMod 2) : p + r = p + q + (q + r) := by
        revert p q r
        decide
      rw [map_add]
      exact funext fun x => (h1 _ _ _).trans (congrArg₂ (· + ·) (congrFun hf x) (congrFun hf' x)))
  have h2 (N : ModTwoSlice) (v : N.Generator →₀ ZMod 2) :
      ⇑(N.boundary v) = v ᵥ* N.differential := by
    ext t
    simp [boundary, Finsupp.linearCombination_apply, Finsupp.sum_fintype, vecMul, dotProduct]
  intro v hv
  have h3 : v ᵥ* N.differential = 0 := by
    rw [← h2, LinearMap.mem_ker.1 hv, Finsupp.coe_zero]
  have h4 : v ᵥ* (m * K.differential) = 0 := by
    have h5 := congrArg (v ᵥ* ·) hm
    beta_reduce at h5
    rwa [vecMul_add, ← vecMul_vecMul, h3, zero_vecMul, zero_add, vecMul_zero] at h5
  obtain ⟨w, hw⟩ := hK (x := Finsupp.equivFunOnFinite.symm (v ᵥ* m)) (LinearMap.mem_ker.2
    (DFunLike.coe_injective ((h2 K _).trans ((vecMul_vecMul _ _ _).trans h4))))
  have h5 : w ᵥ* K.differential = v ᵥ* m := (h2 K w).symm.trans (congrArg DFunLike.coe hw)
  have h6 := congrArg (w ᵥ* ·) hm'
  have h7 := congrArg (v ᵥ* ·) hn
  beta_reduce at h6 h7
  rw [vecMul_add, ← vecMul_vecMul, h5, vecMul_vecMul, vecMul_zero] at h6
  rw [vecMul_add, vecMul_one, vecMul_add, ← vecMul_vecMul _ N.differential, h3, zero_vecMul,
    zero_add] at h7
  refine ⟨Finsupp.equivFunOnFinite.symm (w ᵥ* m' + v ᵥ* n), DFunLike.coe_injective ?_⟩
  refine (h2 N _).trans ((add_vecMul _ _ _).trans ?_)
  rw [vecMul_vecMul, vecMul_vecMul, ← h7, ← add_assoc, add_comm (w ᵥ* _), h6, zero_add]

end FurtherProofs.Orbifold.ModTwoSlice
