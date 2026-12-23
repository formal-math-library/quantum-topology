/-
Handlebodies from handlebodies after surgery on a circle that bounds.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CrossedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.GivenCircles

/-!
# Handles taken off

The circle of a cut bounds in a handlebody. It belongs to a complete system, and the other circles
of the system are a complete system after surgery. So the handlebody is one with a handle less, and
a handle over which the circle bounds. The same holds for a dual circle.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_addCut_eq`;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_addDual_eq`.
-/

noncomputable section

open Set Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {F : BasedSurface} {U : Body F} {g : ℕ} {u : Fin (g + 2) → SimpleClosedCurve (𝓡 2) F}

/-- **The handlebody before a handle**, over which the circle of the cut bounds. -/
theorem Cut.exists_addCut_eq (hU : U.IsCompleteSystem u) (K : Cut F) (hK : U.Bounds K.curve) :
    ∃ (V : Body K.base) (v : Fin (g + 1) → SimpleClosedCurve (𝓡 2) K.base),
      V.IsCompleteSystem v ∧ K.addCut V = U := by
  obtain ⟨a, ⟨-, hF, ha⟩, h0⟩ := hU.exists_zero_range_eq K hK
  have hoff : ∀ i : Fin (g + 1), Disjoint (a i.succ).range K.curve.range := fun i =>
    h0 ▸ ha.1 (Fin.succ_ne_zero i)
  choose v _ hv using fun i : Fin (g + 1) => CutAndCap.exists_curve_toFun K.cap (a i.succ)
    (disjoint_left.1 (hoff i))
  obtain ⟨V, hV⟩ := K.exists_isOfSystem_image hoff
    (fun i j hij => ha.1 ((Fin.succ_injective _).ne hij)) (fun i => ha.2.1 _) (by
      have h := ha.2.2.1
      rwa [show ⋃ i, (a i).range = K.curve.range ∪ ⋃ i : Fin (g + 1), (a i.succ).range by
        ext x
        simp [Fin.exists_fin_succ, h0]] at h) hv
  refine ⟨V, v, ⟨g.succ_pos, K.isOfType_of_succ hF, hV⟩, ?_⟩
  rw [Cut.addCut_eq_add]
  exact (K.isOfSystem_add none hV (fun i => (union_self K.curve.range).symm ▸ hoff i)
    fun i => (hv i).symm).eq_of_range_eq ha (Fin.cases h0.symm fun _ => rfl)

/-- **The handlebody before a handle**, over which a dual circle bounds. -/
theorem Cut.Dual.exists_addDual_eq (hU : U.IsCompleteSystem u) {K : Cut F} (e : K.Dual)
    (he : U.Bounds e.curve) :
    ∃ (V : Body K.base) (v : Fin (g + 1) → SimpleClosedCurve (𝓡 2) K.base),
      V.IsCompleteSystem v ∧ K.addDual e V = U := by
  obtain ⟨c, h1, h2, h3⟩ := e
  obtain ⟨L, -, hL, -⟩ := Cut.Dual.exists_cut ⟨c, h1, h2, h3⟩
  obtain rfl : L.curve = c := hL
  obtain ⟨θ, hθ⟩ := K.exists_isCrossed L h2 h3
  obtain ⟨V, v, hV, rfl⟩ := L.exists_addCut_eq hU he
  have h : (V.map θ.symm.loops).map θ.loops = V :=
    (V.map_map _ _).trans ((congrArg V.map θ.symm.loops_symm_comp).trans V.map_id)
  exact ⟨V.map θ.symm.loops, _, hV.map θ.symm fun i =>
    ((v i).range_mapDiffeomorph θ.symm.toDiffeomorph).symm,
      (hθ.addCut_map _).symm.trans (congrArg L.addCut h)⟩

end FurtherProofs.FloerNaturality

end
