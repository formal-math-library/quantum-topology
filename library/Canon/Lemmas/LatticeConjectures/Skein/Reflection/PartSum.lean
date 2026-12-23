import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Operator

/-!
# The contraction of a part of the graph

The trace of the net of curves is a product of a contraction over the part where `σ` holds and
one over the rest; each sees the labels of its curves alone. Reflection conjugates the first.

## Main definitions

* `LatticeConjectures.Reflection.partSum`: the contraction over a part.

## Main results

* `LatticeConjectures.Reflection.partSum_congr`: it sees the labels of its part alone.
* `LatticeConjectures.Reflection.trace_netOperator_eq_partSum`,
  `LatticeConjectures.Reflection.trace_netOperator_curves`: the traces.
-/

open FusionTheory CombinatorialMapB LatticeConjectures.Modular

namespace LatticeConjectures.Reflection

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {σ : V → Bool} {P : Type*} (L : PlaquetteCurves Γ P)
  (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (act : P → Bool) (lab : P → M) (B : T.Braiding)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The contraction, over the part where `Q` holds, of the diagonals at its roots. -/
noncomputable def partSum (Q : Bool → Prop) [DecidablePred Q] : ℂ :=
  ∑ j : ∀ e : {e : E // Q (σ (Γ.vert (b.1 e)))}, Junction T (netBundle L act b.1 T lab e.1),
    ∏ r : {r : D // Γ.IsRoot b.1 r ∧ Q (σ (Γ.vert r))},
      rootDiag (netKernels L act lab B b r.1)
        (j ⟨Γ.edge r.1, by rw [vert_dir hσ b.2]; exact r.2.2⟩)
        (j ⟨Γ.edge (Γ.firstLeg b.1 r.1), by rw [vert_dir hσ b.2, (vert_legs r.1).1]; exact r.2.2⟩)
        (j ⟨Γ.edge (Γ.secondLeg b.1 r.1), by rw [vert_dir hσ b.2, (vert_legs r.1).2]; exact r.2.2⟩)

include hσ

omit [Fintype V] [DecidableEq V] in
/-- **The contraction of a part sees the labels of its curves alone.** -/
theorem partSum_congr {lab' : P → M} (Q : Bool → Prop) [DecidablePred Q]
    (h : ∀ p, Q (curveSide σ L p) → lab p = lab' p) :
    partSum L hσ act lab B b Q = partSum L hσ act lab' B b Q := by
  classical
  refine Fintype.sum_equiv (Equiv.piCongrRight fun e => Equiv.cast (congrArg (Junction T)
    (netBundle_congr_side (T := T) hσ (fun p hp => h p (by rw [hp]; exact e.2)) act rfl))) _ _
    fun j => Finset.prod_congr rfl fun r _ => ?_
  exact rootDiag_netKernels_congr_side hσ act B b
    (fun p hp => h p (by rw [hp]; exact r.2.2)) rfl
    (cast_heq _ _).symm (cast_heq _ _).symm (cast_heq _ _).symm

omit [Fintype V] [DecidableEq V] in
/-- The sum over a junction on each edge of a product over the roots factors over the two
parts. -/
theorem sum_prod_roots_eq_partSum (c : Bool → ℂ →+* ℂ) :
    ∑ j : ∀ e, Junction T (netBundle L act b.1 T lab e),
      ∏ r ∈ Finset.univ.filter (Γ.IsRoot b.1), c (σ (Γ.vert r))
        (rootDiag (netKernels L act lab B b r) (j (Γ.edge r)) (j (Γ.edge (Γ.firstLeg b.1 r)))
          (j (Γ.edge (Γ.secondLeg b.1 r)))) =
      c true (partSum L hσ act lab B b (· = true)) *
        c false (partSum L hσ act lab B b (¬· = true)) := by
  rw [partSum, partSum, map_sum, map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun e => σ (Γ.vert (b.1 e)) = true)
    fun e => Junction T (netBundle L act b.1 T lab e)) _ _ fun j => ?_
  rw [map_prod, map_prod, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter _)
    fun r => σ (Γ.vert r) = true, Finset.filter_filter, Finset.filter_filter,
    Finset.prod_subtype (p := fun r => Γ.IsRoot b.1 r ∧ σ (Γ.vert r) = true) _ (by simp),
    Finset.prod_subtype (p := fun r => Γ.IsRoot b.1 r ∧ ¬σ (Γ.vert r) = true) _ (by simp)]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ => ?_)
    (Finset.prod_congr rfl fun r _ => ?_)
  · rw [r.2.2]
    rfl
  · rw [Bool.eq_false_iff.2 r.2.2]
    rfl

/-- **The trace of a net** is the product of the contractions of the two parts. -/
theorem trace_netOperator_eq_partSum :
    LinearMap.trace ℂ _ (netOperator L act lab B b).toLinearMap =
      partSum L hσ act lab B b (· = true) * partSum L hσ act lab B b (¬· = true) := by
  rw [netOperator, trace_networkOperator_eq_sum_edges L.trivalent]
  exact sum_prod_roots_eq_partSum L hσ act lab B b fun _ => RingHom.id ℂ

/-- **The trace of the reflected net**: the contraction of the reflected part is conjugated. -/
theorem trace_netOperator_curves :
    LinearMap.trace ℂ _ (netOperator (curves σ L hσ) act lab B
        ⟨branch Γ σ b.1, isBranching_branch Γ σ b.2 hσ⟩).toLinearMap =
      star (partSum L hσ act lab B b (· = true)) * partSum L hσ act lab B b (¬· = true) := by
  rw [netOperator, trace_networkOperator_eq_sum_edges (curves σ L hσ).trivalent]
  refine Eq.trans ?_ (sum_prod_roots_eq_partSum L hσ act lab B b fun i =>
    bif i then starRingEnd ℂ else RingHom.id ℂ)
  refine Fintype.sum_equiv (Equiv.piCongrRight fun e => Equiv.cast (congrArg (Junction T)
    (netBundle_curves T σ L hσ act lab b.1 e))) _ _ fun j => ?_
  refine Finset.prod_congr (Finset.filter_congr fun r _ =>
    isRoot_branch_iff b.2 L.trivalent hσ r) fun r hr => ?_
  have hl := legs_branch b.2 L.trivalent hσ r
  refine (rootDiag_netKernels_curves hσ act B b lab (Finset.mem_filter.1 hr).2
    (cast_heq _ _).symm ?_ ?_).trans (by cases σ (Γ.vert r) <;> rfl)
  · exact (congr_arg_heq (fun d => j (Γ.edge d)) hl.1).trans (cast_heq _ _).symm
  · exact (congr_arg_heq (fun d => j (Γ.edge d)) hl.2).trans (cast_heq _ _).symm

end LatticeConjectures.Reflection
