/-
The energy of a pair of vertex defects in a Walker–Wang model.
-/
import Canon.LatticeConjectures.WalkerWang.Hamiltonian
import Canon.Lemmas.FurtherTheorems.WalkerWang.BulkStrings
import Canon.Lemmas.FurtherNotions.BoundaryStrings.VertexTerms
import Mathlib.Data.Set.Card

/-!
# The energy of a pair of vertex defects

Let an operator commute with the Hamiltonian except at two vertices. Then the state that it makes of
a ground state has an energy cost at these vertices alone. If both vertex terms have the value `0`
in it, then it is an eigenvector of the Hamiltonian, and its energy exceeds that of the ground
states by the number of the terms at the two vertices.

## Main results

* `FurtherNotions.BoundaryStrings.hamiltonian_add_card_apply`
* `FurtherNotions.BoundaryStrings.hamiltonian_apply_eq`
-/

open CombinatorialMapB LatticeConjectures FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F P : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **The energy cost is at the two vertices.** In the state that `W` makes of a ground state, the
energy above that of the ground states is that of the terms at `u` and `v`. -/
theorem hamiltonian_add_card_apply {u v : V} (huv : u ≠ v)
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hV : ∀ w, w ≠ u → w ≠ v → Commute W (T.vertexProj Γ b w))
    (hP : ∀ p, u ∉ L.plaquetteVertices p → v ∉ L.plaquetteVertices p →
      Commute W (L.plaquetteOp T B b p))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b) :
    (L.hamiltonian T B b + Fintype.card V + Fintype.card P) (W Ω) =
      ((1 - T.vertexProj Γ b u) + (1 - T.vertexProj Γ b v) +
        ∑ p with u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p,
          (1 - L.plaquetteOp T B b p)) (W Ω) := by
  have h₁ (w : V) (hw : w ∉ ({u, v} : Finset V)) : (1 - T.vertexProj Γ b w) (W Ω) = 0 := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rw [sub_apply, vertexProj_apply_eq_of_commute (hV w hw.1 hw.2) hΩ]
    exact sub_self _
  have h₂ (p : P) (hp : (1 - L.plaquetteOp T B b p) (W Ω) ≠ 0) :
      u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p := by
    by_contra! h
    have h' := DFunLike.congr_fun (hP p h.1 h.2).eq Ω
    rw [mul_apply_eq_comp, mul_apply_eq_comp, plaquetteOp_of_mem_groundSpace hΩ] at h'
    exact hp (sub_eq_zero.2 h')
  have h₃ : L.hamiltonian T B b + Fintype.card V + Fintype.card P =
      ∑ w, (1 - T.vertexProj Γ b w) + ∑ p, (1 - L.plaquetteOp T B b p) := by
    simp only [PlaquetteCurves.hamiltonian, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_one]
    abel
  rw [h₃, add_apply, add_apply, add_apply, sum_apply, sum_apply, sum_apply,
    Finset.sum_filter_of_ne fun p _ => h₂ p,
    ← Finset.sum_subset (Finset.subset_univ {u, v}) fun w _ => h₁ w, Finset.sum_pair huv]

/-- **A pair of vertex defects is an eigenstate.** Its energy exceeds that of the ground states by
the number of the terms at the two vertices. -/
theorem hamiltonian_apply_eq {u v : V} (huv : u ≠ v)
    {W : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hV : ∀ w, w ≠ u → w ≠ v → Commute W (T.vertexProj Γ b w))
    (hP : ∀ p, u ∉ L.plaquetteVertices p → v ∉ L.plaquetteVertices p →
      Commute W (L.plaquetteOp T B b p))
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (hu : T.vertexProj Γ b u (W Ω) = 0) (hv : T.vertexProj Γ b v (W Ω) = 0) :
    L.hamiltonian T B b (W Ω) =
      ((2 + {p | u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p}.ncard : ℂ) -
        (Fintype.card V + Fintype.card P)) • W Ω := by
  have key {z : V} {p : P} (hz : z ∈ L.plaquetteVertices p) (h : T.vertexProj Γ b z (W Ω) = 0) :
      L.plaquetteOp T B b p (W Ω) = 0 := by
    rw [← plaquetteOp_mul_vertexProj hz, mul_apply_eq_comp, h, map_zero]
  have h := hamiltonian_add_card_apply (B := B) huv hV hP hΩ
  have h₂ : ∑ p with u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p,
      (W Ω - L.plaquetteOp T B b p (W Ω)) =
        {p | u ∈ L.plaquetteVertices p ∨ v ∈ L.plaquetteVertices p}.ncard • W Ω := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.1 hp).2.elim (key · hu) (key · hv), sub_zero]
  simp only [add_apply, sub_apply, sum_apply, one_apply_eq_self, hu, hv, sub_zero, h₂,
    ContinuousLinearMap.natCast_apply] at h
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq h)]
  module

end FurtherNotions.BoundaryStrings
