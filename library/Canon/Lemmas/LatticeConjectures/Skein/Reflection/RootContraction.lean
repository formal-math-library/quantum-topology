import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgeJunctions
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Trace

/-!
# The trace of a network operator as a contraction at the roots

A trace sees one junction on each edge and at each root the diagonal entries of its kernel.

## Main definitions

* `LatticeConjectures.Reflection.rootDiag`: the diagonal of a kernel at three junctions.

## Main results

* `LatticeConjectures.Reflection.trace_networkOperator_eq_sum_edges`: the trace.
-/

open FusionTheory CombinatorialMapB

namespace LatticeConjectures.Reflection

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The diagonal entries of a kernel at three junctions, summed over the state of the vertex. -/
noncomputable def rootDiag {Zr Z₁ Z₂ : T.Obj} (K : VertexKernel T Zr Z₁ Z₂) (jr : Junction T Zr)
    (j₁ : Junction T Z₁) (j₂ : Junction T Z₂) : ℂ :=
  ∑ y, kernelEntry K y (y, jr, j₁, j₂)

variable {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {X : E → T.Obj}

/-- **The trace of a network operator**: a junction on each edge and a diagonal at each root. -/
theorem trace_networkOperator_eq_sum_edges (hΓ : Γ.IsTrivalent) (K : BundleKernels Γ b X) :
    LinearMap.trace ℂ _ (networkOperator Γ b X K).toLinearMap =
      ∑ j : ∀ e, Junction T (X e), ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1),
        rootDiag (K r) (j (Γ.edge r)) (j (Γ.edge (Γ.firstLeg b.1 r)))
          (j (Γ.edge (Γ.secondLeg b.1 r))) := by
  rw [trace_networkOperator_eq_contraction hΓ, sum_prod_bundleLink_mul X]
  refine Finset.sum_congr rfl fun j _ => (?_ : _ = _).symm
  refine Finset.prod_bij (fun r _ => Γ.vert r) (fun r _ => Finset.mem_univ _)
    (fun r hr r' hr' h => b.2.isRoot_unique hΓ h (Finset.mem_filter.1 hr).2
        (Finset.mem_filter.1 hr').2) (fun v _ => ?_) fun r hr => ?_
  · obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
    exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩, hrv⟩
  · exact (sum_rootTensor_diag hΓ rfl (Finset.mem_filter.1 hr).2
        (Z := fun d => X (Γ.edge d)) K fun d => j (Γ.edge d.1)).symm

end LatticeConjectures.Reflection
