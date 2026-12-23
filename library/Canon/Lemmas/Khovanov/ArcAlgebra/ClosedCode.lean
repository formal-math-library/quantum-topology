/-
A planar tangle code closed up by a crossingless pairing of its end points, as a link code.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.ResolveCircles
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.Khovanov.EraseFace

/-!
# Closing a tangle code up by a crossingless pairing

Let `D` be a planar tangle code and `κ` a crossingless pairing of its end points, read along the
boundary of the strip.  Outside the strip the arcs of `κ` close `D` up to a diagram on the sphere,
as the closed manifolds `W(b) T a` of Khovanov's bimodules.  A code of a link diagram has no end
points, so each closing arc receives one kink: a new crossing whose ends `0` and `1` are the two
end points of the arc and whose ends `2` and `3` are joined.  In the states that smooth all new
crossings by `0` the kink is a plain arc, so these states give the circles of `D` closed by `κ`.

The code obtained is planar, so the lemmas on cubes of circles of planar link codes apply to it.

## Main definitions and results

* `TangleB.RawPD.capEnd`, `TangleB.RawPD.capSlot`: the arcs of the pairing, numbered.
* `TangleB.RawPD.closeWith`: the closed code; `TangleB.RawPD.closedState`: a state of `D` as a
  state of the closed code.
* `TangleB.RawPD.isPlanarPairing_closedEdge`: the closed code is planar.
* `TangleB.RawPD.dartCircle_closeWith_eq_iff`: its circles are the classes of the arcs of `D`
  under the smoothing and the closing pairing.
-/

open Equiv TemperleyLiebB

namespace TangleB

namespace RawPD

variable {a b : ℕ} {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b}

/-! ### The arcs of a pairing of the end points -/

/-- The number of arcs of a pairing of the end points. -/
def capCount (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) : ℕ :=
  Fintype.card {p // boundaryPos p < boundaryPos (κ p)}

/-- The end point at which the arc `j` of a pairing begins, reading along the boundary. -/
noncomputable def capFirst (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (j : Fin (capCount κ)) :
    Fin a ⊕ Fin b :=
  ((Fintype.equivFin {p // boundaryPos p < boundaryPos (κ p)}).symm j).1

/-- The two ends of the arcs of a pairing. -/
noncomputable def capEnd (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (x : Fin (capCount κ) × Bool) :
    Fin a ⊕ Fin b :=
  bif x.2 then κ (capFirst κ x.1) else capFirst κ x.1

/-- The first end of an arc comes before the second one. -/
theorem boundaryPos_capFirst_lt (j : Fin (capCount κ)) :
    boundaryPos (capFirst κ j) < boundaryPos (κ (capFirst κ j)) :=
  ((Fintype.equivFin {p // boundaryPos p < boundaryPos (κ p)}).symm j).2

/-- End points at the same place of the boundary are equal. -/
theorem boundaryPos_injective : Function.Injective (boundaryPos : Fin a ⊕ Fin b → ℕ) := by
  intro p q h
  rw [← val_boundaryEquiv, ← val_boundaryEquiv] at h
  exact (boundaryEquiv a b).injective (Fin.ext h)

variable (hκ : IsDiagram κ)

section Pairing

include hκ

/-- The pairing exchanges the two ends of each of its arcs. -/
theorem apply_capEnd (j : Fin (capCount κ)) (v : Bool) :
    κ (capEnd κ (j, v)) = capEnd κ (j, !v) := by
  cases v
  · rfl
  · exact hκ.1 _

/-- Every end point is an end of exactly one arc of the pairing. -/
theorem capEnd_bijective : Function.Bijective (capEnd κ) := by
  constructor
  · rintro ⟨j, v⟩ ⟨j', v'⟩ h
    have hj := boundaryPos_capFirst_lt (κ := κ) j
    have hj' := boundaryPos_capFirst_lt (κ := κ) j'
    have inj : ∀ i i' : Fin (capCount κ), capFirst κ i = capFirst κ i' → i = i' := fun i i' e =>
      (Fintype.equivFin _).symm.injective (Subtype.ext e)
    cases v <;> cases v' <;> simp only [capEnd, cond_true, cond_false] at h
    · rw [inj j j' h]
    · rw [h, hκ.1] at hj
      omega
    · rw [← h, hκ.1] at hj'
      omega
    · rw [inj j j' (by rw [← hκ.1 (capFirst κ j), h, hκ.1])]
  · intro p
    have hne : boundaryPos p ≠ boundaryPos (κ p) := fun e =>
      hκ.2.1 p (boundaryPos_injective e).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨(Fintype.equivFin _ ⟨p, h⟩, false), ?_⟩
      simp [capEnd, capFirst]
    · refine ⟨(Fintype.equivFin _ ⟨κ p, by rw [hκ.1]; exact h⟩, true), ?_⟩
      simp [capEnd, capFirst, hκ.1]

/-- The arc of the pairing at an end point and the side of the end point on it. -/
noncomputable def capSlot : Fin a ⊕ Fin b ≃ Fin (capCount κ) × Bool :=
  (Equiv.ofBijective (capEnd κ) (capEnd_bijective hκ)).symm

/-- The side and arc of the end of an arc. -/
theorem capSlot_capEnd (x : Fin (capCount κ) × Bool) : capSlot hκ (capEnd κ x) = x :=
  (Equiv.ofBijective (capEnd κ) (capEnd_bijective hκ)).symm_apply_apply x

/-- An end point is the end of its arc on its side. -/
theorem capEnd_capSlot (p : Fin a ⊕ Fin b) : capEnd κ (capSlot hκ p) = p :=
  (Equiv.ofBijective (capEnd κ) (capEnd_bijective hκ)).apply_symm_apply p

end Pairing

/-! ### The closed code -/

/-- The four ends at a kink: the two ends of the closing arc, then the two ends of the loop. -/
def kinkSlot : Bool ⊕ Bool ≃ ZMod 4 where
  toFun := Sum.elim (fun v => bif v then 1 else 0) fun v => bif v then 3 else 2
  invFun i := if i = 0 then Sum.inl false else if i = 1 then Sum.inl true
    else if i = 2 then Sum.inr false else Sum.inr true
  left_inv := by decide
  right_inv := by decide

/-- The darts of the closed code: the darts of `D`, an end point becoming an end of the kink on
its closing arc, and the two further ends of every kink. -/
noncomputable def closedDart (D : RawPD a b) (hκ : IsDiagram κ) :
    D.Dart ⊕ (Fin (capCount κ) × Bool) ≃ Fin (D.numCrossings + capCount κ) × ZMod 4 :=
  (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _)
    (((capSlot hκ).sumCongr (Equiv.refl _)).trans
      ((Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) kinkSlot)))).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))))

variable (D : RawPD a b)

/-- An end at a crossing keeps its crossing and its label. -/
theorem closedDart_inl_inl (x : D.Crossing × ZMod 4) :
    D.closedDart hκ (Sum.inl (Sum.inl x)) = (Fin.castAdd _ x.1, x.2) :=
  rfl

/-- An end point becomes the end `0` or `1` of the kink on its closing arc. -/
theorem closedDart_inl_inr (p : Fin a ⊕ Fin b) :
    D.closedDart hκ (Sum.inl (Sum.inr p)) =
      (Fin.natAdd _ (capSlot hκ p).1, bif (capSlot hκ p).2 then 1 else 0) :=
  rfl

/-- The further ends of a kink are its ends `2` and `3`. -/
theorem closedDart_inr (y : Fin (capCount κ) × Bool) :
    D.closedDart hκ (Sum.inr y) = (Fin.natAdd _ y.1, bif y.2 then 3 else 2) :=
  rfl

/-- The arcs of the closed code. -/
noncomputable def closedEdge (hκ : IsDiagram κ) (x : Fin (D.numCrossings + capCount κ) × ZMod 4) :
    Fin (D.numCrossings + capCount κ) × ZMod 4 :=
  D.closedDart hκ (Sum.map D.edge (fun y => (y.1, !y.2)) ((D.closedDart hκ).symm x))

/-- The arcs of the closed code, read on the darts of `D` and the further ends of the kinks. -/
theorem closedEdge_closedDart (d : D.Dart ⊕ (Fin (capCount κ) × Bool)) :
    D.closedEdge hκ (D.closedDart hκ d) =
      D.closedDart hκ (Sum.map D.edge (fun y => (y.1, !y.2)) d) := by
  rw [closedEdge, Equiv.symm_apply_apply]

/-- Following an arc of the closed code twice leads back. -/
theorem closedEdge_closedEdge (x : Fin (D.numCrossings + capCount κ) × ZMod 4) :
    D.closedEdge hκ (D.closedEdge hκ x) = x := by
  obtain ⟨d, rfl⟩ := (D.closedDart hκ).surjective x
  rw [closedEdge_closedDart, closedEdge_closedDart]
  rcases d with d | y <;> simp [D.edge_edge]

/-- The two ends of an arc of the closed code are different. -/
theorem closedEdge_ne (x : Fin (D.numCrossings + capCount κ) × ZMod 4) :
    D.closedEdge hκ x ≠ x := by
  obtain ⟨d, rfl⟩ := (D.closedDart hκ).surjective x
  rw [closedEdge_closedDart, ne_eq, (D.closedDart hκ).injective.eq_iff]
  rcases d with d | y
  · simpa using D.edge_ne d
  · simp [Prod.ext_iff]

/-! ### Planarity -/

section Potential

variable {D}

/-- Around the boundary, a face potential drops at each end point by the value of the flow. -/
theorem IsFacePotential.apply_rotPerm_inr {z : D.Dart → ℤ} {g : D.Dart → ℚ}
    (hg : D.IsFacePotential z g) (p : Fin a ⊕ Fin b) :
    g (D.rotPerm (Sum.inr p)) = g (Sum.inr p) - (z (Sum.inr p) : ℚ) := by
  have h1 := hg.1 (D.edge (Sum.inr p))
  rw [D.edge_edge] at h1
  rw [h1, hg.2 (Sum.inr p)]
  ring

/-- A face potential of a flow with opposite values at partners has the same value at an end
point and at the end point just before its partner, reading along the boundary from the first
end of an arc of a crossingless pairing. -/
theorem IsFacePotential.apply_rotPerm_partner {z : D.Dart → ℤ} {g : D.Dart → ℚ}
    (hg : D.IsFacePotential z g) (hκ : IsDiagram κ)
    (hz : ∀ p, z (Sum.inr (κ p)) = -z (Sum.inr p)) {p : Fin a ⊕ Fin b}
    (hp : boundaryPos p < boundaryPos (κ p)) :
    g (D.rotPerm (Sum.inr (κ p))) = g (Sum.inr p) := by
  classical
  let P : Fin (a + b) → ℚ := fun k => g (Sum.inr ((boundaryEquiv a b).symm k))
  have hlt : ∀ r : Fin a ⊕ Fin b, boundaryPos r < a + b := fun r => by
    rw [← val_boundaryEquiv]
    exact (boundaryEquiv a b r).2
  have hval : ∀ (k : ℕ) (hk : k < a + b),
      boundaryPos ((boundaryEquiv a b).symm ⟨k, hk⟩) = k := fun k hk => by
    rw [← val_boundaryEquiv, Equiv.apply_symm_apply]
  -- one step along the boundary
  have hstep : ∀ (k : ℕ) (hk : k + 1 < a + b), P ⟨k, by omega⟩ =
      P ⟨k + 1, hk⟩ - (z (Sum.inr ((boundaryEquiv a b).symm ⟨k + 1, hk⟩)) : ℚ) := by
    intro k hk
    have h := hg.apply_rotPerm_inr ((boundaryEquiv a b).symm ⟨k + 1, hk⟩)
    rwa [rotPerm_apply_inr, Equiv.apply_symm_apply, finRotate_symm_apply_succ k hk] at h
  -- several steps
  let S : ℕ → Finset (Fin a ⊕ Fin b) := fun m =>
    Finset.univ.filter fun r => boundaryPos p < boundaryPos r ∧ boundaryPos r ≤ boundaryPos p + m
  have hsum : ∀ (m : ℕ) (hm : boundaryPos p + m < a + b),
      P ⟨boundaryPos p + m, hm⟩ = P ⟨boundaryPos p, hlt p⟩ + ∑ r ∈ S m, (z (Sum.inr r) : ℚ) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have : S 0 = ∅ := Finset.filter_false_of_mem fun r _ => by omega
      rw [this, Finset.sum_empty]
      exact (congrArg P (Fin.ext (Nat.add_zero _))).trans (_root_.add_zero _).symm
    | succ m ih =>
      intro hm
      set r₀ := (boundaryEquiv a b).symm ⟨boundaryPos p + m + 1, hm⟩ with hr₀
      have hpos : boundaryPos r₀ = boundaryPos p + m + 1 := hval _ _
      have hS : S (m + 1) = insert r₀ (S m) := by
        ext r
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_ge (boundaryPos r) (boundaryPos p + m + 1) with h3 | h3
          · exact Or.inr ⟨h1, by omega⟩
          · exact Or.inl (boundaryPos_injective (by omega))
        · rintro (rfl | ⟨h1, h2⟩) <;> omega
      have hmem : r₀ ∉ S m := fun h => by
        have := (Finset.mem_filter.1 h).2
        omega
      have h' := hstep (boundaryPos p + m) hm
      rw [← hr₀, ih (by omega)] at h'
      rw [hS, Finset.sum_insert hmem]
      show P ⟨boundaryPos p + m + 1, hm⟩ = _
      linarith
  obtain ⟨m, hm⟩ : ∃ m, boundaryPos (κ p) = boundaryPos p + m + 1 :=
    ⟨boundaryPos (κ p) - boundaryPos p - 1, by omega⟩
  have hκp := hlt (κ p)
  -- the values strictly inside the arc cancel in pairs
  have hzero : ∑ r ∈ S m, (z (Sum.inr r) : ℚ) = 0 := by
    refine Finset.sum_involution (fun r _ => κ r) (fun r _ => ?_) (fun r _ _ => hκ.2.1 r)
      (fun r hr => ?_) (fun r _ => hκ.1 r)
    · rw [hz, Int.cast_neg, add_neg_cancel]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hin : boundaryPos r < boundaryPos (κ p) := by omega
      refine ⟨?_, ?_⟩
      · by_contra hle
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with h | h
        · exact hκ.2.2 (κ r) p h (by rw [hκ.1]; exact hr.1) (by rw [hκ.1]; exact hin)
        · rw [← boundaryPos_injective h, hκ.1] at hin
          exact lt_irrefl _ hin
      · by_contra hle
        have hge : boundaryPos (κ p) ≤ boundaryPos (κ r) := by omega
        rcases Nat.lt_or_eq_of_le hge with h | h
        · exact hκ.2.2 p r hr.1 hin h
        · have e := congrArg κ (boundaryPos_injective h)
          rw [hκ.1, hκ.1] at e
          rw [← e] at hr
          exact lt_irrefl _ hr.1
  have h := hsum m (by omega)
  rw [hzero, add_zero] at h
  rw [rotPerm_apply_inr]
  have e1 : boundaryEquiv a b (κ p) = ⟨boundaryPos p + m + 1, by omega⟩ :=
    Fin.ext (by rw [val_boundaryEquiv, hm])
  rw [e1, finRotate_symm_apply_succ (boundaryPos p + m) (by omega)]
  have e2 : (boundaryEquiv a b).symm ⟨boundaryPos p, hlt p⟩ = p :=
    boundaryPos_injective (hval _ _)
  have e3 : P ⟨boundaryPos p, hlt p⟩ = g (Sum.inr p) := congrArg (fun r => g (Sum.inr r)) e2
  exact h.trans e3

end Potential

variable (hD : D.IsPlanar)

section Planar

include hD

/-- **The closed code is planar.** -/
theorem isPlanarPairing_closedEdge : Diagram.IsPlanarPairing (D.closedEdge hκ) := by
  refine ⟨D.closedEdge_closedEdge hκ, Diagram.faceCount_eq_of_flows _ _ (D.closedEdge_ne hκ)
    fun z hz hc => ?_⟩
  set Ψ := D.closedDart hκ with hΨ
  -- the flow read on `D`
  let z₀ : D.Dart → ℤ := fun d => z (Ψ (Sum.inl d))
  have hflow : D.IsFlow z₀ := by
    refine ⟨fun d => ?_, fun c => hc (Fin.castAdd _ c)⟩
    have h := hz (Ψ (Sum.inl d))
    rwa [D.closedEdge_closedDart hκ] at h
  -- the two sides of every closing arc carry opposite values
  have hkink : ∀ j, z₀ (Sum.inr (capEnd κ (j, false))) + z₀ (Sum.inr (capEnd κ (j, true))) = 0 := by
    intro j
    have h4 : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + (f 2 + f 3) := fun f => by
      rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    have h := hc (Fin.natAdd _ j)
    rw [h4] at h
    have h23 := hz (Ψ (Sum.inr (j, false)))
    rw [D.closedEdge_closedDart hκ] at h23
    simp only [z₀, hΨ, closedDart_inl_inr, closedDart_inr, capSlot_capEnd, Sum.map_inr,
      cond_true, cond_false, Bool.not_false] at h23 ⊢
    omega
  have hneg : ∀ p, z₀ (Sum.inr (κ p)) = -z₀ (Sum.inr p) := by
    intro p
    obtain ⟨⟨j, v⟩, rfl⟩ := (capEnd_bijective hκ).2 p
    rw [apply_capEnd hκ]
    have := hkink j
    cases v <;> simp only [Bool.not_true, Bool.not_false] <;> omega
  obtain ⟨g, hg⟩ := hD.exists_isFacePotential hflow
  -- the potential at the further ends of the kinks
  let g₂ : Fin (capCount κ) → ℚ := fun j => g (D.rotPerm (Sum.inr (capEnd κ (j, true))))
  let g' : D.Dart ⊕ (Fin (capCount κ) × Bool) → ℚ := Sum.elim g fun y =>
    bif y.2 then g₂ y.1 - (z (Ψ (Sum.inr (y.1, false))) : ℚ) else g₂ y.1
  have hC2 : ∀ j, g₂ j = g (Sum.inr (capEnd κ (j, false))) := fun j =>
    hg.apply_rotPerm_partner hκ hneg (boundaryPos_capFirst_lt j)
  have hC1 : ∀ j, g (Sum.inr (capEnd κ (j, true))) =
      g (D.rotPerm (Sum.inr (capEnd κ (j, false)))) := by
    intro j
    have e1 := hg.apply_rotPerm_inr (capEnd κ (j, true))
    have e2 := hg.apply_rotPerm_inr (capEnd κ (j, false))
    have e3 : g₂ j = g (D.rotPerm (Sum.inr (capEnd κ (j, true)))) := rfl
    have e4 : (z₀ (Sum.inr (capEnd κ (j, false))) : ℚ) +
        (z₀ (Sum.inr (capEnd κ (j, true))) : ℚ) = 0 := by exact_mod_cast hkink j
    rw [e2]
    linarith [hC2 j]
  refine ⟨fun x => g' (Ψ.symm x), fun x => ?_, fun x => ?_⟩
  · obtain ⟨d, rfl⟩ := Ψ.surjective x
    show g' (Ψ.symm ((D.closedEdge hκ (Ψ d)).1, (D.closedEdge hκ (Ψ d)).2 + 1)) =
      g' (Ψ.symm (Ψ d))
    rw [Equiv.symm_apply_apply, D.closedEdge_closedDart hκ]
    rcases d with d | ⟨j, v⟩
    · have hd := hg.1 d
      simp only [Sum.map_inl]
      rcases hed : D.edge d with ⟨c, i⟩ | p
      · rw [hed, rotPerm_apply_inl] at hd
        have : ((Ψ (Sum.inl (Sum.inl (c, i)))).1, (Ψ (Sum.inl (Sum.inl (c, i)))).2 + 1) =
            Ψ (Sum.inl (Sum.inl (c, i + 1))) := rfl
        rw [this, Equiv.symm_apply_apply]
        exact hd
      · rw [hed] at hd
        obtain ⟨⟨j, v⟩, rfl⟩ := (capEnd_bijective hκ).2 p
        cases v
        · have : ((Ψ (Sum.inl (Sum.inr (capEnd κ (j, false))))).1,
              (Ψ (Sum.inl (Sum.inr (capEnd κ (j, false))))).2 + 1) =
              Ψ (Sum.inl (Sum.inr (capEnd κ (j, true)))) := by
            simp [hΨ, closedDart_inl_inr, capSlot_capEnd]
          rw [this, Equiv.symm_apply_apply]
          exact (hC1 j).trans hd
        · have : ((Ψ (Sum.inl (Sum.inr (capEnd κ (j, true))))).1,
              (Ψ (Sum.inl (Sum.inr (capEnd κ (j, true))))).2 + 1) = Ψ (Sum.inr (j, false)) := by
            simp only [hΨ, closedDart_inl_inr, closedDart_inr, capSlot_capEnd, cond_true,
              cond_false]
            rfl
          rw [this, Equiv.symm_apply_apply]
          exact hd
    · cases v
      · have : ((Ψ (Sum.map D.edge (fun y => (y.1, !y.2)) (Sum.inr (j, false)))).1,
            (Ψ (Sum.map D.edge (fun y => (y.1, !y.2)) (Sum.inr (j, false)))).2 + 1) =
            Ψ (Sum.inl (Sum.inr (capEnd κ (j, false)))) := by
          simp only [hΨ, Sum.map_inr, closedDart_inl_inr, closedDart_inr, capSlot_capEnd,
            cond_true, cond_false, Bool.not_false]
          rfl
        rw [this, Equiv.symm_apply_apply]
        exact (hC2 j).symm
      · have : ((Ψ (Sum.map D.edge (fun y => (y.1, !y.2)) (Sum.inr (j, true)))).1,
            (Ψ (Sum.map D.edge (fun y => (y.1, !y.2)) (Sum.inr (j, true)))).2 + 1) =
            Ψ (Sum.inr (j, true)) := by
          simp only [hΨ, Sum.map_inr, closedDart_inr, cond_true, cond_false, Bool.not_true]
          rfl
        rw [this, Equiv.symm_apply_apply]
  · obtain ⟨d, rfl⟩ := Ψ.surjective x
    show (z (Ψ d) : ℚ) = g' (Ψ.symm (Ψ d)) - g' (Ψ.symm (D.closedEdge hκ (Ψ d)))
    rw [D.closedEdge_closedDart hκ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases d with d | ⟨j, v⟩
    · exact hg.2 d
    · have h23 := hz (Ψ (Sum.inr (j, false)))
      rw [D.closedEdge_closedDart hκ] at h23
      cases v
      · simp [g']
      · simp only [Sum.map_inr, Bool.not_false] at h23
        simp only [g', Sum.elim_inr, Sum.map_inr, Bool.not_true, cond_true, cond_false, hΨ] at h23 ⊢
        rw [h23, Int.cast_neg]
        ring

/-- **A tangle code closed up by a crossingless pairing.**  The crossings of `D`, and one more
crossing, a kink, on every closing arc. -/
@[reducible]
noncomputable def closeWith : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing (D.closedEdge hκ)) :=
    ⟨D.isPlanarPairing_closedEdge hκ hD⟩
  { numCrossings := D.numCrossings + capCount κ
    edge := D.closedEdge hκ
    edge_edge := D.closedEdge_closedEdge hκ
    edge_ne := D.closedEdge_ne hκ
    isOver := Diagram.PD.overOfOdd (Fin.addCases D.oddOver fun _ => false)
    isOver_rot := Diagram.PD.overOfOdd_rot _
    loops := D.loops }

end Planar

/-- A state of `D` as a state of the closed code: the kinks get the `0`-smoothing, which makes
them plain arcs. -/
def closedState (κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (s : D.State) :
    Fin (D.numCrossings + capCount κ) → Bool :=
  Fin.addCases s fun _ => false

/-- The smoothing of a closed state at the crossings of `D` and at the kinks. -/
theorem closeWith_smooth (s : D.State) (d : D.Dart ⊕ (Fin (capCount κ) × Bool)) :
    (D.closeWith hκ hD).smooth (D.closedState κ s) (D.closedDart hκ d) = D.closedDart hκ
      (match d with
        | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl (D.smooth s x))
        | Sum.inl (Sum.inr p) => Sum.inr ((capSlot hκ p).1, !(capSlot hκ p).2)
        | Sum.inr y => Sum.inl (Sum.inr (capEnd κ (y.1, !y.2)))) := by
  rcases d with (⟨c, i⟩ | p) | ⟨j, v⟩
  · simp only [closedDart_inl_inl, Diagram.PD.smooth, closedState, RawPD.smooth]
    show (if Diagram.PD.overOfOdd (Fin.addCases D.oddOver fun _ => false) (Fin.castAdd _ c, i) =
        (Fin.addCases s (fun _ => false) (Fin.castAdd (capCount κ) c) : Bool) then _ else _) = _
    rw [Fin.addCases_left]
    have ho : Diagram.PD.overOfOdd (Fin.addCases D.oddOver fun _ => false)
        (Fin.castAdd (capCount κ) c, i) = D.isOver (c, i) := by
      simp [Diagram.PD.overOfOdd, RawPD.isOver]
    rw [ho]
    split_ifs <;> rfl
  · obtain ⟨⟨j, v⟩, rfl⟩ := (capEnd_bijective hκ).2 p
    simp only [closedDart_inl_inr, closedDart_inr, capSlot_capEnd]
    cases v
    · simp [Diagram.PD.smooth, closedState, closeWith, Diagram.PD.overOfOdd]
      rfl
    · simp [Diagram.PD.smooth, closedState, closeWith, Diagram.PD.overOfOdd]
      rfl
  · simp only [closedDart_inl_inr, closedDart_inr, capSlot_capEnd]
    cases v
    · simp [Diagram.PD.smooth, closedState, closeWith, Diagram.PD.overOfOdd]
      rfl
    · simp [Diagram.PD.smooth, closedState, closeWith, Diagram.PD.overOfOdd]
      rfl

/-- **The circles of the closed code.**  Two darts of `D` lie on one circle of a closed state
exactly when they are joined by the arcs of `D`, the smoothing and the closing pairing. -/
theorem dartCircle_closeWith_eq_iff (s : D.State) (d d' : D.Dart) :
    (D.closeWith hκ hD).dartCircle (D.closedState κ s) (D.closedDart hκ (Sum.inl d)) =
        (D.closeWith hκ hD).dartCircle (D.closedState κ s) (D.closedDart hκ (Sum.inl d')) ↔
      Diagram.Linked D.edge (Sum.map (D.smooth s) κ) d d' := by
  rw [Diagram.PD.dartCircle_eq_iff_linked]
  set τ := Sum.map (D.smooth s) κ with hτ
  constructor
  · intro h
    let π : D.Dart ⊕ (Fin (capCount κ) × Bool) → D.Dart :=
      Sum.elim id fun y => Sum.inr (capEnd κ (y.1, !y.2))
    have key := Diagram.Linked.rec_on
      (r := fun x y => Diagram.Linked D.edge τ (π ((D.closedDart hκ).symm x))
        (π ((D.closedDart hκ).symm y)))
      ⟨fun x => Diagram.Linked.refl _ _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun x => ?_) (fun x => ?_) h
    · simpa [π] using key
    · obtain ⟨e, rfl⟩ := (D.closedDart hκ).surjective x
      show Diagram.Linked D.edge τ (π ((D.closedDart hκ).symm (D.closedDart hκ e)))
        (π ((D.closedDart hκ).symm (D.closedEdge hκ (D.closedDart hκ e))))
      rw [D.closedEdge_closedDart hκ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases e with e | ⟨j, v⟩
      · exact Diagram.linked_left _ _ _
      · have h := Diagram.linked_right D.edge τ (Sum.inr (capEnd κ (j, !v)))
        simpa [π, hτ, apply_capEnd hκ] using h
    · obtain ⟨e, rfl⟩ := (D.closedDart hκ).surjective x
      rw [D.closeWith_smooth hκ hD, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases e with (y | p) | ⟨j, v⟩
      · exact Diagram.linked_right _ _ (Sum.inl y)
      · show Diagram.Linked D.edge τ (Sum.inr p)
          (Sum.inr (capEnd κ ((capSlot hκ p).1, !!(capSlot hκ p).2)))
        rw [Bool.not_not, Prod.mk.eta, capEnd_capSlot]
        exact Diagram.Linked.refl _ _ _
      · exact Diagram.Linked.refl _ _ _
  · intro h
    refine Diagram.Linked.rec_on
      (r := fun x y => Diagram.Linked (D.closeWith hκ hD).edge
        ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inl x))
        (D.closedDart hκ (Sum.inl y)))
      ⟨fun x => Diagram.Linked.refl _ _ _, fun h => h.symm, fun h h' => h.trans h'⟩
      (fun x => ?_) (fun x => ?_) h
    · have h1 := Diagram.linked_left (D.closeWith hκ hD).edge
        ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inl x))
      rwa [show (D.closeWith hκ hD).edge (D.closedDart hκ (Sum.inl x)) =
        D.closedDart hκ (Sum.inl (D.edge x)) from D.closedEdge_closedDart hκ _] at h1
    · rcases x with y | p
      · have h1 := Diagram.linked_right (D.closeWith hκ hD).edge
          ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inl (Sum.inl y)))
        rwa [D.closeWith_smooth hκ hD] at h1
      · obtain ⟨⟨j, v⟩, rfl⟩ := (capEnd_bijective hκ).2 p
        have h1 := Diagram.linked_right (D.closeWith hκ hD).edge
          ((D.closeWith hκ hD).smooth (D.closedState κ s))
          (D.closedDart hκ (Sum.inl (Sum.inr (capEnd κ (j, v)))))
        have h2 := Diagram.linked_left (D.closeWith hκ hD).edge
          ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inr (j, !v)))
        have h3 := Diagram.linked_right (D.closeWith hκ hD).edge
          ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inr (j, v)))
        rw [D.closeWith_smooth hκ hD] at h1 h3
        simp only [capSlot_capEnd] at h1
        rw [show (D.closeWith hκ hD).edge (D.closedDart hκ (Sum.inr (j, !v))) =
          D.closedDart hκ (Sum.inr (j, v)) by
            rw [show (D.closeWith hκ hD).edge = D.closedEdge hκ from rfl,
              D.closedEdge_closedDart hκ]
            simp] at h2
        simp only [hτ, Sum.map_inr, apply_capEnd hκ]
        exact h1.trans (h2.trans h3)

/-- Every circle of a closed state passes through a dart of `D` or has no crossing. -/
theorem exists_dartCircle_closeWith (s : D.State) (x : Fin (D.numCrossings + capCount κ) × ZMod 4) :
    ∃ d : D.Dart, (D.closeWith hκ hD).dartCircle (D.closedState κ s) x =
      (D.closeWith hκ hD).dartCircle (D.closedState κ s) (D.closedDart hκ (Sum.inl d)) := by
  obtain ⟨e, rfl⟩ := (D.closedDart hκ).surjective x
  rcases e with d | ⟨j, v⟩
  · exact ⟨d, rfl⟩
  · refine ⟨Sum.inr (capEnd κ (j, !v)), ?_⟩
    rw [Diagram.PD.dartCircle_eq_iff_linked]
    have h := Diagram.linked_right (D.closeWith hκ hD).edge
      ((D.closeWith hκ hD).smooth (D.closedState κ s)) (D.closedDart hκ (Sum.inr (j, v)))
    rwa [D.closeWith_smooth hκ hD] at h

end RawPD

end TangleB
