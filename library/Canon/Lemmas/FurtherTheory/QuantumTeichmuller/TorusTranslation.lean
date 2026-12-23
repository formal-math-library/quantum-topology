import Canon.Lemmas.FareySet.CuspSymmetry
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.QuantumTeichmuller.EllipticInvolution
import Canon.Lemmas.QuantumTeichmuller.ModularCurve
import Canon.Lemmas.QuantumTeichmuller.SymmetryRealization

/-!
# The translation of the torus with one puncture

Every symmetry of the Farey set of a triangulated surface is induced by a lift of a homeomorphism.
The translation `z ↦ z + 1` is a symmetry of the Farey set of the torus with one puncture and
carries its Farey triangulation to itself, the edge of index `i + 1` to the one of index `i`.

## Main results

* `FareySet.IdealTriangulation.exists_isSymmetryOver_orderNormalizer`: realisation of symmetries.
* `FareySet.IsSymmetryOver.inv`: inverses.
* `FareySet.Modular.torusLabel_shift`, `FareySet.Modular.puncturedTorus_eq_reindex_shift`: the
  edges of the torus under the translation.
-/

namespace FareySet

/-- Every symmetry of the Farey set of a triangulated surface is induced by a lift of a
homeomorphism. -/
theorem IdealTriangulation.exists_isSymmetryOver_orderNormalizer {S : Type*} [TopologicalSpace S]
    {G : Type*} {C : Type*} [Group G] [CircularOrder C] [MulAction G C] {E : Type*}
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
    {ι : Type*} (T : IdealTriangulation G p cusp ι) (Φ : orderNormalizer G C) :
    ∃ φ : S ≃ₜ S, IsSymmetryOver p cusp φ Φ := by
  obtain ⟨φ, Ψ, hΨ, -, hcusp⟩ := T.exists_homeomorph_of_orderNormalizer Φ
  obtain ⟨Φ₁, hΦ₁⟩ := T.exists_perm_cusp hΨ
  refine ⟨φ, Ψ, hΨ, fun c => (hΦ₁ c).trans (congrArg cusp ?_)⟩
  by_contra hne
  have h := hcusp c
  rw [hΦ₁, (T.disjoint_cusp _ _ hne).eq_bot] at h
  exact h.ne rfl

/-- The inverse of a homeomorphism induces the inverse symmetry. -/
theorem IsSymmetryOver.inv {S E C : Type*} [TopologicalSpace S] [TopologicalSpace E] {p : E → S}
    {cusp : C → Filter E} {φ : S ≃ₜ S} {Φ : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) :
    IsSymmetryOver p cusp φ⁻¹ Φ⁻¹ := by
  obtain ⟨ψ, hψ, hc⟩ := h
  refine ⟨ψ.symm, fun e => ?_, fun c => ?_⟩
  · rw [← ψ.apply_symm_apply e, hψ, ψ.apply_symm_apply]
    exact (φ.symm_apply_apply _).symm
  · obtain ⟨d, rfl⟩ := Φ.surjective c
    rw [← hc, Filter.map_map, ψ.symm_comp_self, Filter.map_id]
    exact congrArg cusp (Φ.symm_apply_apply d).symm

namespace Modular

open IdealTriangulation

set_option maxRecDepth 100000 in
/-- The translation lowers the index of two vectors by one. -/
theorem index_add : ∀ u₁ u₂ v₁ v₂ : ZMod 3, u₁ * v₂ - u₂ * v₁ = 1 ∨ u₁ * v₂ - u₂ * v₁ = -1 →
    index (u₁ + u₂) u₂ (v₁ + v₂) v₂ = index u₁ u₂ v₁ v₂ - 1 := by
  unfold index
  decide

/-- The translation lowers the indices of the edges of the torus by one. -/
theorem torusLabel_shift (x y : Cusp) :
    torusLabel (shift • x) (shift • y) = (torusLabel x y).map fun i => i - 1 := by
  simp only [torusLabel, abs_det_vec_smul]
  split_ifs with h
  · have key : torusIndex (act shift (vec x)) (act shift (vec y)) =
        torusIndex (vec x) (vec y) - 1 := by
      simp only [torusIndex, act, shift, mk]
      simp
      exact index_add _ _ _ _ (det_intCast_eq_or h 3)
    rw [Option.map_some, ← key]
    rcases vec_smul shift x with hx | hx <;> rcases vec_smul shift y with hy | hy <;>
      simp only [hx, hy, torusIndex_neg_left, torusIndex_neg_right]
  · rfl

/-- The translation carries the Farey triangulation of the torus to itself, the edge of index
`i + 1` to the edge of index `i`. -/
theorem puncturedTorus_eq_reindex_shift :
    puncturedTorus = ((⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_of_normal torusGroup
      shift⟩ : orderNormalizer torusGroup Cusp) • puncturedTorus).reindex (Equiv.addRight 1) := by
  refine ext_label (funext fun s => ?_)
  induction s using Sym2.ind with
  | _ x y =>
  show torusLabel x y =
    (torusLabel (shift⁻¹ • x) (shift⁻¹ • y)).map (Equiv.addRight (1 : Fin 3)).symm
  conv_lhs => rw [← smul_inv_smul shift x, ← smul_inv_smul shift y, torusLabel_shift]
  exact congrArg (Option.map · _) (funext fun i => by simp [sub_eq_add_neg])

end Modular

end FareySet
