/-
The surface of a diagram read off from a flow, in a crossing box.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Corners
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot

/-!
# The surface of a diagram in a crossing box

A crossing box at an orbit between saddles gives the surface of a diagram read off from the flow
coordinates of positive orientation.

## Main results

* `FurtherProofs.TautFoliation.FlowReading.jacobian_pos`
-/

noncomputable section

open Set Filter Function Topology Metric Module
open Canon (LinearZeroFlow ClosedOrientedManifold)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.FlowReading

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev JS : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  𝓘(ℝ, ℂ).prod 𝓘(ℝ)

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {D : PointedDiagram}
  (R : FlowReading H D) {q q' : M.carrier} {e : OpenPartialHomeomorph M.carrier E3}

/-- In a crossing box the surface has a positive Jacobian in the first two coordinates. -/
theorem jacobian_pos {z : D.Surface} {t : ℝ} (he : IsCrossingBox H q q' (R.collar (z, t)) e)
    {dE : E3 →L[ℝ] E3} {dC : ℂ × ℝ →L[ℝ] E3}
    (hE : dE = mfderiv (𝓡 3) (𝓡 3) e (R.collar (z, t)))
    (hC : dC = mfderiv JS (𝓡 3) R.collar (z, t)) :
    0 < dE (dC (1, 0)) 0 * dE (dC (Complex.I, 0)) 1 -
      dE (dC (1, 0)) 1 * dE (dC (Complex.I, 0)) 0 := by
  obtain ⟨oS, hoS, hpres⟩ := R.isPositive
  obtain ⟨L, hL, hLo⟩ := hpres (z, t)
  have hn : finrank ℝ (ℂ × ℝ) = 3 := by simp
  have hn' : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  rw [Diag.prod_orientation_eq hoS (fun _ => rfl) hn] at hLo
  obtain ⟨b', hbe', hbo'⟩ := he.positive
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := b'
  set b3 : Basis (Fin 3) ℝ E3 := b.reindex (finCongr hn') with hb3
  have hb : b = b3.reindex (finCongr hn'.symm) := by
    apply Basis.eq_of_apply_eq; intro i; simp [hb3]
  have hpos := (Manifold.reindex_map_orientation_eq_iff hn hn' L.finrank_eq
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) b3 L).1
    (hLo.trans (hbo'.symm.trans (congrArg Basis.orientation hb)))
  have hrepr : ∀ (x : E3) (l : Fin 3), b3.repr x l = dE x l := fun x l => by
    have : b3.coord l = ((EuclideanSpace.proj (𝕜 := ℝ) l).comp dE).toLinearMap := by
      refine b3.ext fun k => ?_
      have hk : dE (b3 k) = EuclideanSpace.single k (1 : ℝ) := by
        rw [hb3, Basis.reindex_apply, hE]
        exact hbe' _
      simp [hk, Finsupp.single_apply, eq_comm]
    exact DFunLike.congr_fun this x
  have hvert : dE (dC (0, 1)) = EuclideanSpace.single 2 (1 : ℝ) := by
    have h := R.isFlowCollar.mfderiv_vertical z t 1
    rw [one_smul] at h
    rw [hC, hE, ← he.vertical _ he.mem_source]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) e (R.collar (z, t))) h
  have hfun : (fun i => L (((Complex.basisOneI.prod
      (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) i)) =
      (![dC (1, 0), dC (Complex.I, 0), dC (0, 1)] : Fin 3 → E3) := by
    have hL' : ∀ (i : Fin 2 ⊕ Fin 1) (v : ℂ × ℝ), Sum.elim (LinearMap.inl ℝ ℂ ℝ ∘ Complex.basisOneI)
        (LinearMap.inr ℝ ℂ ℝ ∘ Basis.singleton (Fin 1) ℝ) i = v →
        L (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
          (finSumFinEquiv i)) = dC v := fun i v hv =>
      (hL _).trans (by
        rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, hv, hC]
        rfl)
    funext i
    fin_cases i
    · exact hL' (.inl 0) _ (by simp)
    · exact hL' (.inl 1) _ (by simp)
    · exact hL' (.inr 0) _ (by simp)
  replace hpos := hpos.trans_eq (congrArg (fun f : Fin 3 → E3 => b3.det f) hfun)
  rw [Basis.det_apply, Matrix.det_fin_three] at hpos
  simp only [Basis.toMatrix_apply, hrepr] at hpos
  simp [hvert] at hpos
  linarith

end FurtherProofs.TautFoliation.FlowReading

end
