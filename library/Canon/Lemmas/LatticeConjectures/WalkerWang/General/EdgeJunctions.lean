/-
Networks of edge bundles with one junction on each edge.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Product

/-!
# One junction on each edge

The identity matrices of a network of edge bundles leave one junction on each edge.

## Main results

* `LatticeConjectures.sum_prod_bundleLink_mul`: a sum over junctions at the darts against the
  identity matrices is one over junctions on the edges.
* `LatticeConjectures.networkOperator_single_apply`: an entry of a network operator.
-/

open FusionTheory CombinatorialMapB

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- **One junction on each edge.** The identity matrices reduce a sum over junctions at the darts
to a sum over junctions on the edges. -/
theorem sum_prod_bundleLink_mul (X : E → T.Obj) (φ : (∀ d, Junction T (X (Γ.edge d))) → ℂ) :
    ∑ J, (∏ e, bundleLink Γ b X e (J (b.1 e)) (J (Γ.flip (b.1 e)))) * φ J =
      ∑ j : ∀ e, Junction T (X e), φ fun d => j (Γ.edge d) := by
  classical
  refine (Fintype.sum_of_injective (fun j d => j (Γ.edge d)) (fun j j' h => funext fun e => ?_)
    _ _ (fun J hJ => ?_) fun j => ?_).symm
  · have h' : (⟨_, j (Γ.edge (b.1 e))⟩ : Σ e, Junction T (X e)) = ⟨_, j' (Γ.edge (b.1 e))⟩ :=
      congrArg (Sigma.mk _) (congrFun h (b.1 e))
    rw [b.2.1 e] at h'
    exact eq_of_heq (Sigma.mk.inj_iff.1 h').2
  · refine mul_eq_zero_of_left (by_contra fun h => hJ ?_) _
    have hJ' : ∀ d, (⟨_, J (b.1 (Γ.edge d))⟩ : Σ e, Junction T (X e)) = ⟨_, J d⟩ := fun d => by
      by_cases ho : b.1 (Γ.edge d) = d
      · exact congrArg (fun d => (⟨_, J d⟩ : Σ e, Junction T (X e))) ho
      · refine (ite_ne_right_iff.1 (Finset.prod_ne_zero_iff.1 h _
          (Finset.mem_univ (Γ.edge d)))).1.trans
            (congrArg (fun d => (⟨_, J d⟩ : Σ e, Junction T (X e))) ?_)
        rw [b.2.dir_edge_eq_flip ho, Γ.flip_flip]
    refine ⟨fun e => b.2.1 e ▸ J (b.1 e), funext fun d => ?_⟩
    have := hJ' d
    rw [Sigma.mk.inj_iff] at this
    have key : ∀ {e e' : E} (h : e = e') (x : Junction T (X e)),
        (h ▸ x : Junction T (X e')) ≍ x := by
      rintro e _ rfl x
      rfl
    exact eq_of_heq ((key (b.2.1 _) _).trans this.2)
  · have hlink : ∀ e, bundleLink Γ b X e (j (Γ.edge (b.1 e))) (j (Γ.edge (Γ.flip (b.1 e)))) = 1 :=
      fun e => if_pos (congrArg (fun e => (⟨e, j e⟩ : Σ e, Junction T (X e)))
        (Γ.edge_flip_apply _).symm)
    simp only [hlink, Finset.prod_const_one, one_mul]

variable [Fintype V] [DecidableEq V]

/-- An entry of a network operator: a junction on each edge and a factor at each vertex. -/
theorem networkOperator_single_apply (X : E → T.Obj) (K : BundleKernels Γ b X)
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    networkOperator Γ b X K (EuclideanSpace.single c 1) c' =
      ∑ j : ∀ e, Junction T (X e), ∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v)
        (localConfig Γ b.1 c v) fun d => j (Γ.edge d) := by
  rw [← sum_prod_bundleLink_mul (b := b) X fun J => ∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v)
    (localConfig Γ b.1 c v) J]
  simp [networkOperator, linkedOperator, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

end LatticeConjectures
