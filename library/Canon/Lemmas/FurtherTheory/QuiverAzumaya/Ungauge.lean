/-
Gauge transformations of the matrices of a quiver can be undone.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingQuiver
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Twist

/-!
# Undoing a gauge transformation

Let `S` be an exchanged family of invertible matrices whose entries commute with those of a family
`G`.  If `S G S⁻¹` satisfies the relations of a quiver, then so does `G`.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver
open scoped Kronecker

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {V : Type*}
  [DecidableEq V] {d : V → ℕ} {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}

section Pair

variable (S S') in
/-- The action of a family on two legs. -/
def legPair (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Fin (d v) × Fin (d w)) B :=
  legOne (S v) (d w) * legTwo (d v) (S w)

variable (S') in
/-- The inverse action. -/
def legPairInv (v w : V) : Matrix (Fin (d v) × Fin (d w)) (Fin (d v) × Fin (d w)) B :=
  legTwo (d v) (S' w) * legOne (S' v) (d w)

variable (hS : IsExchangeFamily d q S S')
include hS

/-- The matrices on the first leg and their inverses. -/
theorem legOne_mul_inv (v : V) (n : ℕ) :
    legOne (S v) n * legOne (S' v) n = 1 ∧ legOne (S' v) n * legOne (S v) n = 1 := by
  rw [kronecker_one_mul, kronecker_one_mul, hS.mul_inv, hS.inv_mul, one_kronecker_one]
  exact ⟨rfl, rfl⟩

/-- The matrices on the second leg and their inverses. -/
theorem legTwo_mul_inv (v : V) (n : ℕ) :
    legTwo n (S v) * legTwo n (S' v) = 1 ∧ legTwo n (S' v) * legTwo n (S v) = 1 := by
  rw [one_kronecker_mul, one_kronecker_mul, hS.mul_inv, hS.inv_mul, one_kronecker_one]
  exact ⟨rfl, rfl⟩

/-- The two actions are inverse. -/
theorem legPair_mul_inv (v w : V) :
    legPair S v w * legPairInv S' v w = 1 ∧ legPairInv S' v w * legPair S v w = 1 := by
  constructor
  · rw [legPair, legPairInv, Matrix.mul_assoc, ← Matrix.mul_assoc (legTwo _ (S w)),
      (legTwo_mul_inv hS w _).1, Matrix.one_mul, (legOne_mul_inv hS v _).1]
  · rw [legPair, legPairInv, Matrix.mul_assoc, ← Matrix.mul_assoc (legOne (S' v) _),
      (legOne_mul_inv hS v _).2, Matrix.one_mul, (legTwo_mul_inv hS w _).2]

/-- The actions can be cancelled. -/
theorem legPair_cancel {v w v' w' : V}
    {X Y : Matrix (Fin (d v) × Fin (d w)) (Fin (d v') × Fin (d w')) B}
    (h : legPair S v w * X * legPairInv S' v' w' = legPair S v w * Y * legPairInv S' v' w') :
    X = Y := by
  have e := congrArg (fun Z => legPairInv S' v w * Z * legPair S v' w') h
  simp only [Matrix.mul_assoc, (legPair_mul_inv hS v' w').2, Matrix.mul_one] at e
  simpa only [← Matrix.mul_assoc, (legPair_mul_inv hS v w).2, Matrix.one_mul] using e

/-- The braiding carries the action on one order of the legs to that on the other. -/
theorem hom_mul_legPair (v w : V) : (stdBraiding B q d).hom v w * legPair S w v =
    legPair S v w * (stdBraiding B q d).hom v w := by
  have h := congrArg (· * flipMat B (d v) (d w)) (hS.exch_eq v w)
  simp only [Matrix.mul_assoc] at h
  rw [legOne_mul_flipMat, reassoc (legTwo_mul_flipMat (S w))] at h
  simpa only [stdBraiding, legPair, Matrix.mul_assoc] using h

/-- The inverse braiding does so as well. -/
theorem inv_mul_legPair (v w : V) : (stdBraiding B q d).inv v w * legPair S w v =
    legPair S v w * (stdBraiding B q d).inv v w := by
  calc (stdBraiding B q d).inv v w * legPair S w v =
      (stdBraiding B q d).inv v w * (legPair S w v * (stdBraiding B q d).hom w v) *
        (stdBraiding B q d).inv v w := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, (stdBraiding B q d).hom_inv, Matrix.mul_one]
    _ = legPair S v w * (stdBraiding B q d).inv v w := by
        rw [← hom_mul_legPair hS w v, ← Matrix.mul_assoc ((stdBraiding B q d).inv v w),
          (stdBraiding B q d).inv_hom, Matrix.one_mul]

/-- A map that carries one action to the other carries the inverse actions likewise. -/
theorem mul_legPairInv {v w : V} {E : Matrix (Fin (d v) × Fin (d w)) (Fin (d w) × Fin (d v)) B}
    (hE : E * legPair S w v = legPair S v w * E) :
    E * legPairInv S' w v = legPairInv S' v w * E := by
  calc E * legPairInv S' w v = legPairInv S' v w * (legPair S v w * E) * legPairInv S' w v := by
        rw [← Matrix.mul_assoc (legPairInv S' v w), (legPair_mul_inv hS v w).2, Matrix.one_mul]
    _ = legPairInv S' v w * E := by
        rw [← hE, Matrix.mul_assoc, Matrix.mul_assoc, (legPair_mul_inv hS w v).1, Matrix.mul_one]

/-- **A product of transformed matrices is transformed by the actions on the pairs of legs.** -/
theorem gauge_mul {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (hP : ∀ w i j a b, Commute (P i j) (S w a b))
    (hP' : ∀ w i j a b, Commute (P' i j) (S w a b))
    {E : Matrix (Fin (d c) × Fin (d r')) (Fin (d r') × Fin (d c)) B}
    (hE : E * legPair S r' c = legPair S c r' * E) :
    legOne (S r * P * S' c) (d r') * E * legOne (S r' * P' * S' c') (d c) =
      legPair S r r' * (legOne P (d r') * E * legOne P' (d c)) * legPairInv S' c' c := by
  have cP' : ∀ w i j a b, Commute (P' i j) (S' w a b) := fun w i j a b =>
    commute_inverse_entry (hS.mul_inv w) (hS.inv_mul w) (hP' w i j) a b
  have key : legOne (S' c) (d r') * E * legOne (S r') (d c) =
      legTwo (d c) (S r') * E * legTwo (d r') (S' c) := by
    have e := congrArg (fun Z => legOne (S' c) (d r') * Z * legTwo (d r') (S' c)) hE
    simp only [legPair, Matrix.mul_assoc, (legTwo_mul_inv hS c _).1, Matrix.mul_one] at e
    rw [← Matrix.mul_assoc (legOne (S' c) (d r')) (legOne (S c) (d r')), (legOne_mul_inv hS c _).2,
      Matrix.one_mul] at e
    simpa only [Matrix.mul_assoc] using e
  calc legOne (S r * P * S' c) (d r') * E * legOne (S r' * P' * S' c') (d c) =
      legOne (S r) (d r') * (legOne P (d r') *
        (legOne (S' c) (d r') * E * legOne (S r') (d c)) * legOne P' (d c)) *
        legOne (S' c') (d c) := by
        simp only [legOne_mul, Matrix.mul_assoc]
    _ = legOne (S r) (d r') * (legOne P (d r') * legTwo (d c) (S r')) * E *
        (legTwo (d r') (S' c) * legOne P' (d c)) * legOne (S' c') (d c) := by
        rw [key]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [← leg_comm P (S r') (hP r'), leg_comm P' (S' c) (cP' c), legPair, legPairInv]
        simp only [Matrix.mul_assoc]

/-- An exchange of one matrix with itself holds if it holds for the transformed matrix. -/
theorem exch_of_gauge {r c : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    (hP : ∀ w i j a b, Commute (P i j) (S w a b))
    (h : (stdBraiding B q d).hom r r * (legOne (S r * P * S' c) (d r) *
        (stdBraiding B q d).hom c r * legOne (S r * P * S' c) (d c)) =
      legOne (S r * P * S' c) (d r) * (stdBraiding B q d).hom c r *
        legOne (S r * P * S' c) (d c) * (stdBraiding B q d).hom c c) :
    (stdBraiding B q d).hom r r *
        (legOne P (d r) * (stdBraiding B q d).hom c r * legOne P (d c)) =
      legOne P (d r) * (stdBraiding B q d).hom c r * legOne P (d c) *
        (stdBraiding B q d).hom c c := by
  rw [gauge_mul hS hP hP (hom_mul_legPair hS c r)] at h
  refine legPair_cancel hS (v := r) (w := r) (v' := c) (w' := c) ?_
  simp only [← Matrix.mul_assoc, ← hom_mul_legPair hS r r] at h ⊢
  rw [h]
  simp only [Matrix.mul_assoc, mul_legPairInv hS (hom_mul_legPair hS c c)]

/-- The relations of an arrow hold if they hold for the transformed matrices. -/
theorem isEdgePair_of_gauge {s t : V} (hst : s ≠ t) {X : Matrix (Fin (d s)) (Fin (d t)) B}
    {D : Matrix (Fin (d t)) (Fin (d s)) B} (hX : ∀ w i j a b, Commute (X i j) (S w a b))
    (hD : ∀ w i j a b, Commute (D i j) (S w a b))
    (h : IsEdgePair q (S s * X * S' t) (S t * D * S' s)) : IsEdgePair q X D := by
  refine ⟨(exch_iff_braid hst _).2 (exch_of_gauge hS hX ((exch_iff_braid hst _).1 h.xx)),
    (exch_iff_braid hst.symm _).2 (exch_of_gauge hS hD ((exch_iff_braid hst.symm _).1 h.dd)),
    (dx_iff_braid hst _ _).2 (legPair_cancel hS (v := t) (w := s) (v' := t) (w' := s) ?_)⟩
  have e := (dx_iff_braid hst _ _).1 h.dx
  rw [gauge_mul hS hD hX (inv_mul_legPair hS s s), gauge_mul hS hX hD (hom_mul_legPair hS t t)] at e
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, (legPair_mul_inv hS t s).1]
  simp only [← Matrix.mul_assoc, ← hom_mul_legPair hS t s]
  simp only [Matrix.mul_assoc, mul_legPairInv hS (hom_mul_legPair hS s t)]

/-- The relations of a loop hold if they hold for the transformed matrices. -/
theorem isLoopPair_of_gauge {v : V} {A D : Matrix (Fin (d v)) (Fin (d v)) B}
    (hA : ∀ w i j a b, Commute (A i j) (S w a b)) (hD : ∀ w i j a b, Commute (D i j) (S w a b))
    (h : IsLoopPair q (S v * A * S' v) (S v * D * S' v)) : IsLoopPair q A D := by
  obtain ⟨h₁, h₂⟩ := (loop_iff_braid v _ _).1 h
  refine (loop_iff_braid v _ _).2 ⟨?_, ?_⟩
  · rintro M (rfl | rfl)
    exacts [exch_of_gauge hS hA (h₁ _ (Or.inl rfl)), exch_of_gauge hS hD (h₁ _ (Or.inr rfl))]
  · rw [gauge_mul hS hD hA (hom_mul_legPair hS v v), gauge_mul hS hA hD (hom_mul_legPair hS v v)]
      at h₂
    refine legPair_cancel hS (v := v) (w := v) (v' := v) (w' := v) ?_
    simp only [← Matrix.mul_assoc, ← hom_mul_legPair hS v v] at h₂ ⊢
    rw [h₂]
    simp only [Matrix.mul_assoc, mul_legPairInv hS (inv_mul_legPair hS v v)]

/-- The exchange between two arrows holds if it holds for the transformed matrices. -/
theorem isBraidPair_of_gauge {r c r' c' : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d r')) (Fin (d c')) B} (hP : ∀ w i j a b, Commute (P i j) (S w a b))
    (hP' : ∀ w i j a b, Commute (P' i j) (S w a b))
    (h : IsBraidPair q d (S r * P * S' c) (S r' * P' * S' c')) : IsBraidPair q d P P' := by
  rw [isBraidPair_iff_passes, Braiding.Passes, Braiding.conj, Braiding.conj] at h ⊢
  have h' : (stdBraiding B q d).hom r r' * (legOne (S r' * P' * S' c') (d r) *
        (stdBraiding B q d).inv c' r * legOne (S r * P * S' c) (d c')) =
      legOne (S r * P * S' c) (d r') * (stdBraiding B q d).hom c r' *
        legOne (S r' * P' * S' c') (d c) * (stdBraiding B q d).inv c' c := by
    simpa only [Matrix.mul_assoc] using h
  rw [gauge_mul hS hP' hP (inv_mul_legPair hS c' r), gauge_mul hS hP hP' (hom_mul_legPair hS c r')]
    at h'
  refine legPair_cancel hS (v := r) (w := r') (v' := c) (w' := c') ?_
  simp only [← Matrix.mul_assoc, ← hom_mul_legPair hS r r'] at h' ⊢
  rw [h']
  simp only [Matrix.mul_assoc, mul_legPairInv hS (inv_mul_legPair hS c' c)]

/-- A matrix commutes with a second one that moves across `S` if its transform is exchanged with
the second one. -/
theorem commute_of_isBraidPair {r c r' c' : V} {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {P : Matrix (Fin (d r')) (Fin (d c')) B} (hP : Intertwines q S P)
    (h : IsBraidPair q d (S r * X * S' c) P) (i : Fin (d r)) (j : Fin (d c)) (a : Fin (d r'))
    (b : Fin (d c')) : Commute (X i j) (P a b) := by
  have hc : legOne (S' c) (d r') * (vertexRMatrix q d c r' * (legTwo (d c) P *
      vertexRMatrix q⁻¹ d c c')) = legTwo (d c) P * legOne (S' c) (d c') := by
    have e := congrArg (fun Z => legOne (S' c) (d r') * Z * legOne (S' c) (d c')) (hP c)
    simp only [Matrix.mul_assoc, (legOne_mul_inv hS c _).1, Matrix.mul_one] at e
    rw [← Matrix.mul_assoc (legOne (S' c) (d r')) (legOne (S c) (d r')), (legOne_mul_inv hS c _).2,
      Matrix.one_mul] at e
    exact e.symm
  have hr : ∀ {n : Type} (Z : Matrix (Fin (d r) × Fin (d c')) n B),
      vertexRMatrix q d r r' * (legTwo (d r) P * (vertexRMatrix q⁻¹ d r c' *
        (legOne (S r) (d c') * Z))) = legOne (S r) (d r') * (legTwo (d r) P * Z) := fun Z => by
    simp only [← Matrix.mul_assoc]
    rw [hP r]
  have key : legTwo (d r) P * legOne X (d c') = legOne X (d r') * legTwo (d c) P := by
    have e := h
    unfold IsBraidPair at e
    change vertexRMatrix q d r r' * legTwo (d r) P *
      (vertexRMatrix q⁻¹ d r c' * legOne (S r * X * S' c) (d c')) =
      legOne (S r * X * S' c) (d r') * vertexRMatrix q d c r' *
        (legTwo (d c) P * vertexRMatrix q⁻¹ d c c') at e
    rw [legOne_mul, legOne_mul, legOne_mul, legOne_mul] at e
    simp only [Matrix.mul_assoc] at e
    rw [hr, hc] at e
    have e' := congrArg (fun Z => legOne (S' r) (d r') * Z * legOne (S c) (d c')) e
    simp only [Matrix.mul_assoc, (legOne_mul_inv hS c _).2, Matrix.mul_one] at e'
    rwa [← Matrix.mul_assoc (legOne (S' r) _), ← Matrix.mul_assoc (legOne (S' r) _),
      (legOne_mul_inv hS r _).2, Matrix.one_mul, Matrix.one_mul] at e'
  have e := congrFun (congrFun key (i, a)) (j, b)
  rw [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] at e
  exact e.symm

end Pair

section Family

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {S S' : ∀ w, Matrix (Fin (d w)) (Fin (d w)) B}

/-- **A gauge transformation can be undone.** -/
theorem isLocalizedFamily_of_gauge (hS : IsExchangeFamily d q S S') {G : Q.MatrixFamily d B}
    (hG : ∀ x w i j a b, Commute (G x i j) (S w a b))
    {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
    {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}
    (h : IsLocalizedFamily q (gaugeFamily S S' G) Gs Gt) :
    IsLocalizedFamily q G (fun e => S' (Q.s e) * Gs e * S (Q.s e))
      fun e => S' (Q.t e) * Gt e * S (Q.t e) := by
  have hinv : ∀ (w : Q.I₀) {M M' : Matrix (Fin (d w)) (Fin (d w)) B}, S w * M * S' w * M' = 1 →
      M * (S' w * M' * S w) = 1 := fun w M M' e => by
    have e' := congrArg (fun Z => S' w * Z * S w) e
    simp only [Matrix.mul_assoc, Matrix.one_mul, hS.inv_mul] at e' ⊢
    rwa [← Matrix.mul_assoc (S' w) (S w), hS.inv_mul, Matrix.one_mul] at e'
  have hinv' : ∀ (w : Q.I₀) {M M' : Matrix (Fin (d w)) (Fin (d w)) B}, M' * (S w * M * S' w) = 1 →
      S' w * M' * S w * M = 1 := fun w M M' e => by
    have e' := congrArg (fun Z => S' w * Z * S w) e
    simp only [Matrix.mul_assoc, Matrix.mul_one, hS.inv_mul] at e' ⊢
    exact e'
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun x y hxy => ?_⟩, fun e => ?_, fun e => ?_, fun e => ?_,
    fun e => ?_⟩
  · refine isLoopPair_of_gauge hS (fun w i j a b => hG (.inl e) w _ _ a b)
      (fun w i j a b => hG (.inr e) w _ _ a b) ?_
    have h₁ := gauge_submatrix (S := S) (S' := S') (G (.inl e)) he
    have h₂ := gauge_submatrix' (S := S) (S' := S') (G (.inr e)) he
    convert h.loop e he using 1
    · exact h₁.symm
    · exact h₂.symm
  · exact isEdgePair_of_gauge hS he (hG (.inl e)) (hG (.inr e)) (h.edge e he)
  · exact isBraidPair_of_gauge hS (hG x) (hG y) (h.braid x y hxy)
  · exact hinv _ ((congrArg (· * Gs e) (sourceFactor_gauge hS _ G e)).symm.trans (h.source_mul e))
  · exact hinv' _ ((congrArg (Gs e * ·) (sourceFactor_gauge hS _ G e)).symm.trans (h.mul_source e))
  · exact hinv _ ((congrArg (· * Gt e) (targetFactor_gauge hS _ G e)).symm.trans (h.target_mul e))
  · exact hinv' _ ((congrArg (Gt e * ·) (targetFactor_gauge hS _ G e)).symm.trans (h.mul_target e))

end Family

end FurtherTheory.QuiverAzumaya

end
