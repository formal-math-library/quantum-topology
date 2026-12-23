import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PhaseForm
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Lifting

/-!
# Integer forms on chains of edges

A chain on the edges is a flow on the darts. A flux then gives three integer rows over the edges:
its chain, its form against the potentials, and the part of the form in the upper sheet. These
are the matrices of `LatticeConjectures.PhaseForm`: their values on a chain are the sums of the
flux against the potentials, and the form is bilinear in the chain of the flux.

## Main definitions

* `LatticeConjectures.edgeFlow`: the flow of a chain on the edges.
* `LatticeConjectures.edgeChain`, `LatticeConjectures.ribbonRow`,
  `LatticeConjectures.topRow`: the rows of a flux.
* `LatticeConjectures.ribbonMatrix`: the ribbon form on two edges.

## Main results

* `LatticeConjectures.evalForm_ribbonRow`, `LatticeConjectures.evalForm_topRow`: values.
* `LatticeConjectures.ribbonRow_eq_sum`: the bilinear form.
* `LatticeConjectures.pairing_ribbonRow`, `LatticeConjectures.pairing_topRow`: pairings of two
  fluxes.
-/

namespace LatticeConjectures

open CombinatorialMapB PhaseForm

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (r : V → D) (dir : E → D) {A B : Type*} [AddCommGroup A]
  [AddCommGroup B] {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The flow out of the vertices of a chain on the edges. -/
def edgeFlow : (E → A) →+ (D → A) :=
  AddMonoidHom.mk' (fun z d => PointedLift.flow Γ dir d (z (Γ.edge d))) fun z w => by
    funext d
    simp [PointedLift.flow_add]

/-- The flow of a chain by its definition. -/
theorem edgeFlow_apply (z : E → A) (d : D) :
    edgeFlow Γ dir z d = PointedLift.flow Γ dir d (z (Γ.edge d)) :=
  rfl

/-- The flow of a chain changes sign along each edge. -/
theorem edgeFlow_flip (hb : Γ.IsBranching dir) (z : E → A) (d : D) :
    edgeFlow Γ dir z (Γ.flip d) = -edgeFlow Γ dir z d := by
  rw [edgeFlow_apply, edgeFlow_apply, Γ.edge_flip_apply, PointedLift.flow_flip Γ hb]

/-- The chain on the edges of a flux, along the orientation. -/
def edgeChain (u : Γ.SidePoint mid corner → ℤ) (e : E) : ℤ :=
  chainOf Γ u (dir e)

/-- The flow of the chain of a flux is that chain. -/
theorem edgeFlow_edgeChain (hb : Γ.IsBranching dir) {u : Γ.SidePoint mid corner → ℤ}
    (hu : ∀ x, u (joinPoint x) = -u x) : edgeFlow Γ dir (edgeChain Γ dir u) = chainOf Γ u := by
  funext d
  simp only [edgeFlow_apply, edgeChain, PointedLift.flow]
  by_cases ho : dir (Γ.edge d) = d
  · rw [if_pos ho, ho]
  · rw [if_neg ho, IsBranching.dir_edge_eq_flip hb ho, chainOf_flip Γ hu, neg_neg]

variable [DecidableEq E]

/-- The row of the form of a flux against the potentials. -/
def ribbonRow (u : Γ.SidePoint mid corner → ℤ) (e : E) : ℤ :=
  fluxPotential Γ r dir u (edgeFlow Γ dir (Pi.single e (1 : ℤ)))

/-- The row of the part of that form in the upper sheet. -/
def topRow (u : Γ.SidePoint mid corner → ℤ) (e : E) : ℤ :=
  topFluxPotential Γ r dir u (edgeFlow Γ dir (Pi.single e (1 : ℤ)))

/-- The ribbon form of two edges. -/
def ribbonMatrix (f e : E) : ℤ :=
  ribbonForm Γ r dir (smulAddHom ℤ ℤ) (edgeFlow Γ dir (Pi.single f (1 : ℤ)))
    (edgeFlow Γ dir (Pi.single e (1 : ℤ)))

variable [Fintype E]

/-- The flow of a chain as a sum over the edges. -/
theorem edgeFlow_eq_sum (z : E → A) :
    edgeFlow Γ dir z =
      ∑ e, fun d => edgeFlow Γ dir (Pi.single e (1 : ℤ)) d • z e := by
  funext d
  rw [Finset.sum_apply, Finset.sum_eq_single (Γ.edge d)]
  · simp only [edgeFlow_apply, PointedLift.flow, Pi.single_eq_same]
    split_ifs <;> simp
  · intro e _ he
    simp [edgeFlow_apply, he.symm, PointedLift.flow_zero]
  · simp

omit [DecidableEq E] [Fintype E] in
/-- The potential at a point is additive in the flow. -/
theorem pointPotential_add (z w : D → A) (x : Γ.SidePoint mid corner) :
    pointPotential Γ r dir (z + w) x =
      pointPotential Γ r dir z x + pointPotential Γ r dir w x := by
  simp only [pointPotential, map_add, Pi.add_apply, sumAfter, sumBefore]
  split_ifs <;> abel

omit [DecidableEq E] [Fintype E] in
/-- The potential at a point commutes with homomorphisms of the values. -/
theorem map_pointPotential (f : A →+ B) (z : D → A) (x : Γ.SidePoint mid corner) :
    f (pointPotential Γ r dir z x) = pointPotential Γ r dir (fun d => f (z d)) x := by
  simp only [pointPotential, sumAfter]
  split_ifs <;> simp [map_leftPotential, map_sumBefore]

/-- A sum of integer multiples of potentials, evaluated on a chain edge by edge. -/
theorem sum_smul_pointPotential_edgeFlow {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (x : ι → Γ.SidePoint mid corner) (z : E → A) :
    ∑ i ∈ s, n i • pointPotential Γ r dir (edgeFlow Γ dir z) (x i) =
      ∑ e, (∑ i ∈ s, n i •
        pointPotential Γ r dir (edgeFlow Γ dir (Pi.single e (1 : ℤ))) (x i)) • z e := by
  have h : ∀ i, pointPotential Γ r dir (edgeFlow Γ dir z) (x i) = ∑ e,
      pointPotential Γ r dir (edgeFlow Γ dir (Pi.single e (1 : ℤ))) (x i) • z e := fun i => by
    have := map_sum (AddMonoidHom.mk' (fun w : D → A => pointPotential Γ r dir w (x i))
      fun w w' => pointPotential_add Γ r dir w w' (x i))
      (fun e d => edgeFlow Γ dir (Pi.single e (1 : ℤ)) d • z e) Finset.univ
    rw [← edgeFlow_eq_sum Γ dir z] at this
    refine this.trans (Finset.sum_congr rfl fun e _ => ?_)
    exact (map_pointPotential Γ r dir (zmultiplesHom A (z e)) _ (x i)).symm
  simp only [h, Finset.smul_sum, Finset.sum_smul, smul_assoc]
  exact Finset.sum_comm

/-- The value of the ribbon row on a chain. -/
theorem evalForm_ribbonRow (u : Γ.SidePoint mid corner → ℤ) (z : E → A) :
    evalForm (ribbonRow Γ r dir u) z = fluxPotential Γ r dir u (edgeFlow Γ dir z) :=
  (sum_smul_pointPotential_edgeFlow Γ r dir Finset.univ u id z).symm

/-- The value of the top row on a chain. -/
theorem evalForm_topRow (u : Γ.SidePoint mid corner → ℤ) (z : E → A) :
    evalForm (topRow Γ r dir u) z = topFluxPotential Γ r dir u (edgeFlow Γ dir z) := by
  simp only [evalForm, topRow, topFluxPotential, ← Finset.sum_filter]
  exact (sum_smul_pointPotential_edgeFlow Γ r dir _ u id z).symm

/-- The ribbon row is bilinear in the chain of the flux. -/
theorem ribbonRow_eq_sum (hb : Γ.IsBranching dir) {u : Γ.SidePoint mid corner → ℤ}
    (hu : ∀ x, u (joinPoint x) = -u x) (e : E) :
    ribbonRow Γ r dir u e = ∑ f, edgeChain Γ dir u f * ribbonMatrix Γ r dir f e := by
  rw [ribbonRow, fluxPotential_eq_ribbonForm Γ r dir hu, ← edgeFlow_edgeChain Γ dir hb hu,
    edgeFlow_eq_sum Γ dir (edgeChain Γ dir u), map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [ribbonMatrix, ribbonForm_apply, Finset.mul_sum, smulAddHom_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- The pairing of the ribbon row of one flux with the chain of another. -/
theorem pairing_ribbonRow (hb : Γ.IsBranching dir) {P : Type*}
    {u : P → Γ.SidePoint mid corner → ℤ} (hu : ∀ p x, u p (joinPoint x) = -u p x) (p q : P) :
    pairing (fun p => edgeChain Γ dir (u p)) (fun p => ribbonRow Γ r dir (u p)) p q =
      fluxPotential Γ r dir (u p) (chainOf Γ (u q)) := by
  rw [← edgeFlow_edgeChain Γ dir hb (hu q), ← evalForm_ribbonRow]
  simp [pairing, evalForm]

/-- The pairing of the top row of one flux with the chain of another. -/
theorem pairing_topRow (hb : Γ.IsBranching dir) {P : Type*}
    {u : P → Γ.SidePoint mid corner → ℤ} (hu : ∀ p x, u p (joinPoint x) = -u p x) (p q : P) :
    pairing (fun p => edgeChain Γ dir (u p)) (fun p => topRow Γ r dir (u p)) p q =
      topFluxPotential Γ r dir (u p) (chainOf Γ (u q)) := by
  rw [← edgeFlow_edgeChain Γ dir hb (hu q), ← evalForm_topRow]
  simp [pairing, evalForm]

end LatticeConjectures
