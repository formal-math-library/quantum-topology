/-
The twisted signature of a compact four-manifold over a group.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.ClosedSignature
import Canon.Lemmas.TopologicalTheories.Rho.Transport
import Canon.Lemmas.TopologicalTheories.Rho.Vanishing

/-!
# The twisted signature of a compact four-manifold

On a compact four-manifold with a cocycle in a PTFA group and a cycle relative to the boundary the
twisted signature exists.  It is the signature of the matrix of intersection numbers of every
family of relative cocycles that generates the classes, up to nonzero factors and up to those which
come from the boundary.  It depends on the cycle through its class and on the cocycle through the
homomorphism that it induces, and on a closed manifold it is the ordinary signature.

## Main results

* `FurtherTheory.Rho.exists_isEquivariantL2Signature`: existence.
* `FurtherTheory.Rho.isEquivariantL2Signature_of_generating`: the matrix of a generating family.
* `FurtherTheory.Rho.isEquivariantL2Signature_add_boundary`: homologous cycles.
* `FurtherTheory.Rho.isEquivariantL2Signature_of_inducesHom`: systems with one homomorphism.
* `FurtherTheory.Rho.isEquivariantL2Signature_of_unit`: closed manifolds.
-/

open CategoryTheory Simplicial AlgebraicTopology SingularSimplex MulOpposite
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace FurtherTheory.Rho

variable {V : Type} [TopologicalSpace V] {Γ : Type} [Group Γ] {a a' : singularCochain V Γ 1}
  {z : singularChain V 4} {s : ℝ}

/-- Relative cocycles have the same intersection numbers on homologous relative cycles. -/
theorem equivariantPairing_add_boundary (ha : IsGroupCocycle a) {S : Set V} (w : singularChain V 5)
    {b : singularChain V 4} (hb : b ∈ singularChainsIn V S 4)
    {φ ψ : singularCochain V (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a S)
    (hψ : ψ ∈ equivariantCocycles a S) :
    equivariantPairing a (z + singularChainBoundary V 5 w + b) φ ψ = equivariantPairing a z φ ψ := by
  have h1 := cupValue_eq_zero_of_left (a := a) (q := 2) hb hφ.1 ψ
  have h0 : cupValue a (2 + 1) 2 (2 + 2 + 1) w
      (0 : singularCochain V (MonoidAlgebra ℂ Γ) (2 + 1)) ψ = 0 := by
    rw [← sub_self (0 : singularCochain V (MonoidAlgebra ℂ Γ) (2 + 1)), cupValue_sub_left, sub_self]
  have h2 := cupValue_singularChainBoundary ha 2 2 w φ ψ
  rw [hφ.2, hψ.2, map_zero, smul_zero, add_zero, h0] at h2
  rw [cupValue_apply] at h1 h2
  rw [equivariantPairing_eq_cupValue, equivariantPairing_eq_cupValue, cupValue_apply,
    cupValue_apply, map_add, map_add, h1, add_zero]
  exact (congrArg (_ + ·) h2).trans (add_zero _)

/-- **Homologous relative cycles** have the same signature. -/
theorem isEquivariantL2Signature_add_boundary (ha : IsGroupCocycle a) (w : singularChain V 5)
    {b : singularChain V 4} (hb : b ∈ singularChainsIn V (boundary 4 V) 4)
    (h : IsEquivariantL2Signature a z s) :
    IsEquivariantL2Signature a (z + singularChainBoundary V 5 w + b) s := by
  obtain ⟨hΓ, k, φ, hφ, h⟩ := h
  refine ⟨hΓ, k, φ, hφ, fun l ψ hψ => ?_⟩
  have hmem : ∀ i, Fin.append φ ψ i ∈ equivariantCocycles a (boundary 4 V) :=
    Fin.addCases (fun i => by simpa using hφ i) fun i => by simpa using hψ i
  refine (congrArg (IsL2Signature · s) (funext fun i => funext fun j => ?_)).mpr (h l ψ hψ)
  exact equivariantPairing_add_boundary ha w hb (hmem i) (hmem j)

variable [CompactSpace V]

/-- **Existence** of the signature of a compact four-manifold. -/
theorem exists_isEquivariantL2Signature (hV : IsTopologicalManifold 4 V)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3) :
    ∃ s, IsEquivariantL2Signature a z s := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have hB := cocyclePairing_symm ha hz
  obtain ⟨K, hK⟩ := exists_rank_bound hV (hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ) ha hz
  obtain ⟨s, hs⟩ := HasPairingSignature.exists_of_rank hB hK
  exact ⟨s, (isEquivariantL2Signature_iff hV hΓ ha hz hB).2 hs⟩

/-- **The matrix of a generating family**: the relative cocycles `φ i` are to generate all others
up to a nonzero factor and up to coboundaries of cochains that need not vanish on the boundary. -/
theorem isEquivariantL2Signature_of_generating (hV : IsTopologicalManifold 4 V)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3) {k : ℕ}
    {φ : Fin k → singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hφ : ∀ i, φ i ∈ equivariantCocycles a (boundary 4 V))
    (hgen : ∀ ψ ∈ equivariantCocycles a (boundary 4 V), ∃ r ≠ (0 : MonoidAlgebra ℂ Γ),
      ∃ (d : Fin k → MonoidAlgebra ℂ Γ) (θ : singularCochain V (MonoidAlgebra ℂ Γ) 1),
        (fun σ => ψ σ * r) = (fun σ => ∑ i, φ i σ * d i) + equivariantCoboundary a θ)
    (h : IsL2Signature (fun i j => equivariantPairing a z (φ i) (φ j)) s) :
    IsEquivariantL2Signature a z s := by
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have hB := cocyclePairing_symm ha hz
  refine (isEquivariantL2Signature_iff hV hΓ ha hz hB).2
    ⟨k, fun i => ⟨φ i, hφ i⟩, fun ψ => ?_, h⟩
  obtain ⟨r, hr, d, θ, hd⟩ := hgen ψ.1 ψ.2
  let _ := groupStarRing Γ
  refine ⟨adjointElement r, fun h0 => hr (star_eq_zero.1 h0), fun i => adjointElement (d i),
    fun w => ?_⟩
  have e1 : (fun σ => ψ.1 σ * r) = op r • ψ.1 := rfl
  have e2 : (fun σ => ∑ i, φ i σ * d i) = ∑ i, op (d i) • φ i := funext fun σ => by
    rw [Finset.sum_apply]
    rfl
  have key : cocyclePairing a z (boundary 4 V) w ψ * r =
      ∑ i, cocyclePairing a z (boundary 4 V) w ⟨φ i, hφ i⟩ * d i := by
    have h1 := congrArg (cupValue a 2 2 4 z w.1) hd
    rw [e1, e2, map_add, map_sum, cupValue_coboundary_eq_zero ha hz w.2, add_zero, map_smul] at h1
    refine Eq.trans h1 (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    rfl
  have h2 := congrArg adjointElement key
  rw [adjointElement_mul, ← hB] at h2
  rw [h2, ← adjointAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjointAddHom_apply, adjointElement_mul, ← hB]

/-- **Systems inducing one homomorphism** of the fundamental group have the same signature. -/
theorem isEquivariantL2Signature_of_inducesHom [PathConnectedSpace V]
    (hV : IsTopologicalManifold 4 V) (ha : IsGroupCocycle a) (ha' : IsGroupCocycle a') {x : V}
    {ψ : FundamentalGroup V x →* Γ} (hψ : InducesHom a x ψ) (hψ' : InducesHom a' x ψ)
    (hz : singularChainBoundary V 4 z ∈ singularChainsIn V (boundary 4 V) 3)
    (h : IsEquivariantL2Signature a z s) : IsEquivariantL2Signature a' z s := by
  have hΓ := h.1
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  obtain ⟨u, rfl⟩ := (isCocycle_of_isGroupCocycle ha).exists_gauge_of_loops_eq
    (isCocycle_of_isGroupCocycle ha') x (apply_ofPath_eq_of_inducesHom hψ hψ')
  exact (isEquivariantL2Signature_iff hV hΓ ha' hz (cocyclePairing_symm ha' hz)).2
    (hasPairingSignature_gauge u (cocyclePairing_symm ha' hz)
      ((isEquivariantL2Signature_iff hV hΓ ha hz (cocyclePairing_symm ha hz)).1 h))

/-- **Closed manifolds** have the twisted signature that they have over the trivial group. -/
theorem isEquivariantL2Signature_of_unit (hV : IsTopologicalManifold 4 V)
    (hb : boundary 4 V = ∅) (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a)
    (hz : IsRelativeFundamentalCycle z)
    (h : IsEquivariantL2Signature (fun _ => (1 : Unit)) z s) : IsEquivariantL2Signature a z s := by
  have hU := h.1
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := uniqueProds_of_isPolyTorsionFreeAbelian hU
  have := hV.t2Space
  have := hV.1
  let _ := TopologicalSpace.metrizableSpaceMetric V
  have hF := hasFolnerSets_of_isPolyTorsionFreeAbelian hΓ
  have h1 : IsGroupCocycle fun _ : (TopCat.toSSet.obj (TopCat.of V)) _⦋1⦌ => (1 : Γ) := fun _ =>
    one_mul 1
  have hchart : ∀ x : V, ∃ Φ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source :=
    fun x => (hV.2.2 x).resolve_right fun ⟨_, hx⟩ =>
      Set.notMem_empty x (hb ▸ (show x ∈ boundary 4 V from hx))
  have hgen : IsLocallyGenerating z := by
    refine ⟨Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
      Set.notMem_empty _ (hb ▸ (mem_singularChainsIn_iff _).1 hz.1 σ hσ (stdSimplex.vertex 0))),
      fun x c hc => ?_⟩
    obtain ⟨m, w, u, hu, hw⟩ := hz.2 x (by simp [hb]) c hc
    exact ⟨m, -w, -u, neg_mem hu, by rw [map_neg, hw]; abel⟩
  obtain ⟨t, ht, ht'⟩ := hasClosedSignatures hΓ V ‹_› ‹_› ‹_› hchart a z ha hgen
  have hs := (isEquivariantL2Signature_iff hV hU (fun _ => rfl) hz.1
    (cocyclePairing_symm (fun _ => rfl) hz.1)).1 h
  have e : s = t := (hasPairingSignature_trivial (cocyclePairing_symm h1 hz.1) hs).unique hF
    (cocyclePairing_symm h1 hz.1) (by rw [hb]; exact ht')
  refine (isEquivariantL2Signature_iff hV hΓ ha hz.1 (cocyclePairing_symm ha hz.1)).2 ?_
  rw [e, hb]
  exact ht

end FurtherTheory.Rho

end
