/-
The state sums of a diagram under ring homomorphisms and relabellings.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.FaceWalk
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.LinkPoly.ConwayPotential

/-!
# The state sums under homomorphisms and relabellings

A ring homomorphism carries the state sums of a diagram along, and a relabelling that keeps the
directions keeps them, the variables being carried along.

## Main results

* `Lescop.map_potentialSum_hom`
* `Lescop.componentEquiv`, `Lescop.potentialSum_dartEquiv`
-/

noncomputable section

namespace Lescop

open Diagram LinkPoly

/-- A ring homomorphism carries the weight of a corner to that at the images of the
variables. -/
theorem map_potentialWeight_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (D : PD)
    (o : D.Orientation) (x : D.Dart → Rˣ) (d : D.Dart) :
    f (potentialWeight D o x d) =
      potentialWeight D o (fun d => Units.map f.toMonoidHom (x d)) d := by
  simp only [potentialWeight]
  split_ifs <;> cases o.out (d.1, d.2 - 1) <;> cases o.out d <;> simp

/-- A ring homomorphism carries the state sum to that at the images of the variables. -/
theorem map_potentialSum_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (D : PD)
    (o : D.Orientation) (x : D.Dart → Rˣ) (b : D.Dart ⊕ Fin D.loops) :
    f (potentialSum D o x b) = potentialSum D o (fun d => Units.map f.toMonoidHom (x d)) b := by
  rcases b with b | k <;> simp only [potentialSum, apply_ite f, map_sum, map_prod, map_zero,
    map_one, map_potentialWeight_hom]

section Relabel

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
  (h : D.IsIsoVia D' e r) {o : D.Orientation} {o' : D'.Orientation}
  {R : Type*} [CommRing R]

/-- A relabelling carries components to components. -/
def componentEquiv : D.Component ≃ D'.Component :=
  Equiv.sumCongr
    (Quotient.congr h.dartEquiv fun a b => by
      rw [← Quotient.eq (r := D.componentSetoid), ← Quotient.eq (r := D'.componentSetoid)]
      constructor
      · intro hab
        have := D.eq_of_componentOf_eq (fun x => D'.componentOf (h.dartEquiv x))
          (fun x => by rw [← h.edge_dartEquiv, D'.componentOf_edge])
          (fun x => by rw [← h.opp_dartEquiv, D'.componentOf_opp]) (congrArg Sum.inl hab)
        exact Sum.inl_injective this
      · intro hab
        have := D'.eq_of_componentOf_eq (fun x => D.componentOf (h.dartEquiv.symm x))
          (fun x => by
            obtain ⟨y, rfl⟩ := h.dartEquiv.surjective x
            rw [h.edge_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              D.componentOf_edge])
          (fun x => by
            obtain ⟨y, rfl⟩ := h.dartEquiv.surjective x
            rw [h.opp_dartEquiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
              D.componentOf_opp]) (congrArg Sum.inl hab)
        simp only [Equiv.symm_apply_apply] at this
        exact Sum.inl_injective this)
    (finCongr h.loops_eq)

theorem componentEquiv_componentOf (d : D.Dart) :
    componentEquiv h (D.componentOf d) = D'.componentOf (h.dartEquiv d) := rfl

/-- A variable at the over strand of a crossing is that at each of its darts. -/
theorem apply_ite_oddOver_eq {x : D.Dart → Rˣ} (hx : ∀ d, x (D.opp d) = x d) {b : Bool}
    {c : D.Crossing} {i : ZMod 4} (hi : D.isOver (c, i) = b) :
    x (c, if D.oddOver c == b then 1 else 0) = x (c, i) := by
  have h2 : ∀ j : ZMod 4, x (c, j + 2) = x (c, j) := fun j => hx (c, j)
  rw [PD.isOver_eq] at hi
  subst hi
  fin_cases i <;> cases D.oddOver c <;>
    first
      | rfl
      | exact (h2 0).symm
      | exact (h2 1).symm

/-- A relabelling that keeps the directions keeps the weights of the corners. -/
theorem potentialWeight_dartEquiv (hout : ∀ d, o'.out (h.dartEquiv d) = o.out d)
    (x : D'.Dart → Rˣ) (hx : ∀ d, x (D'.opp d) = x d) (d : D.Dart) :
    potentialWeight D' o' x (h.dartEquiv d) =
      potentialWeight D o (x ∘ h.dartEquiv) d := by
  obtain ⟨c, i⟩ := d
  have hsign : D'.sign o' (e c) = D.sign o c := by
    rw [← h.sign_mapOrientation o c]
    refine PD.sign_congr (funext fun d' => ?_) (e c)
    obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d'
    rw [hout, h.mapOrientation_out]
  have hvar : ∀ b : Bool, x (e c, if D'.oddOver (e c) == b then 1 else 0) =
      (x ∘ h.dartEquiv) (c, if D.oddOver c == b then 1 else 0) := fun b => by
    refine apply_ite_oddOver_eq hx (i := (if D.oddOver c == b then (1 : ZMod 4) else 0) + r c) ?_
    refine (h.2.2 c _).trans ?_
    rw [PD.isOver_eq]
    cases D.oddOver c <;> cases b <;> decide
  have hu : x (e c, if D'.oddOver (e c) then 1 else 0) =
      (x ∘ h.dartEquiv) (c, if D.oddOver c then 1 else 0) := by simpa using hvar true
  have hv : x (e c, if D'.oddOver (e c) then 0 else 1) =
      (x ∘ h.dartEquiv) (c, if D.oddOver c then 0 else 1) := by
    have := hvar false
    cases hD : D.oddOver c <;> cases hD' : D'.oddOver (e c) <;>
      simpa [hD, hD'] using this
  have hprev : o'.out (e c, i + r c - 1) = o.out (c, i - 1) := by
    rw [← hout (c, i - 1), h.dartEquiv_apply, sub_add_eq_add_sub]
  have hi : o'.out (e c, i + r c) = o.out (c, i) := hout (c, i)
  simp only [potentialWeight, h.dartEquiv_apply, hsign, hprev, hi]
  erw [hu, hv]

/-- The states of the relabelled diagram, read in the diagram. -/
def stateEquiv : (D.Crossing → ZMod 4) ≃ (D'.Crossing → ZMod 4) where
  toFun s c' := s (e.symm c') + r (e.symm c')
  invFun s c := s (e c) - r c
  left_inv s := by ext c; simp
  right_inv s := by ext c; simp

/-- A relabelling keeps states. -/
theorem isPotentialState_dartEquiv (b : D.Dart) (s : D.Crossing → ZMod 4) :
    IsPotentialState D' (h.dartEquiv b) (stateEquiv (e := e) (r := r) s) ↔
      IsPotentialState D b s := by
  have hdart : ∀ c, ((e c, stateEquiv (e := e) (r := r) s (e c)) : D'.Dart) =
      h.dartEquiv (c, s c) := fun c => by
    simp [stateEquiv, h.dartEquiv_apply]
  simp only [IsPotentialState, SameFace, h.edge_dartEquiv, ← e.forall_congr_right,
    ← h.dartEquiv.forall_congr_right, ← e.exists_congr_right, hdart,
    h.sameCycle_faceWalk_dartEquiv, e.apply_eq_iff_eq]

/-- A relabelling that keeps the directions keeps the state sums. -/
theorem potentialSum_dartEquiv (hout : ∀ d, o'.out (h.dartEquiv d) = o.out d)
    (x : D'.Dart → Rˣ) (hx : ∀ d, x (D'.opp d) = x d) (b : D.Dart ⊕ Fin D.loops) :
    potentialSum D' o' x (Sum.map h.dartEquiv (finCongr h.loops_eq) b) =
      potentialSum D o (x ∘ h.dartEquiv) b := by
  rcases b with b | k
  · simp only [Sum.map_inl, potentialSum, h.loops_eq]
    congr 1
    refine (Fintype.sum_equiv (stateEquiv (e := e) (r := r)) _ _ fun s => ?_).symm
    have hp : ∏ c, potentialWeight D' o' x (c, stateEquiv (e := e) (r := r) s c) =
        ∏ c, potentialWeight D o (x ∘ h.dartEquiv) (c, s c) := by
      refine (Fintype.prod_equiv e _ _ fun c => ?_).symm
      rw [← potentialWeight_dartEquiv h hout x hx]
      simp [stateEquiv, h.dartEquiv_apply]
    simp only [isPotentialState_dartEquiv h, hp]
  · simp [potentialSum, h.loops_eq, h.numCrossings_eq]

end Relabel

end Lescop

end
