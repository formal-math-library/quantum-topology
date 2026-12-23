/-
The homology over the states of the cube of the fused grid.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedKernel
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.PairedModels
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedVertex

/-!
# The vertices of the cube of the fused grid

Over a state that is through, the piece of the resolution of the fused grid has at the constant
terms the algebra of the circles without cut strands, with the squares of the circles zero
(`Grid.BraidGrid.exists_cyclic_fused`).  Over any other state it has a contracting homotopy
(`Grid.BraidGrid.exists_contractingHomotopy_fused`).

## Main declarations

* `Grid.BraidGrid.turned`, `Grid.BraidGrid.turnedState`.
* `Grid.BraidGrid.exists_cyclic_fused`, `Grid.BraidGrid.exists_contractingHomotopy_fused`.
-/

open Finset Function MvPolynomial Dowlin

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The letters that a vertex of the cube turns back, the blocks taken in the order `o`. -/
def turned (o : Equiv.Perm (Fin w.length)) (v : Fin w.length → Bool) (t : Fin w.length) : Bool :=
  v (o.symm t) != sgn w t

/-- The state of the closure diagram of the changed word at a vertex of the cube. -/
def turnedState (o : Equiv.Perm (Fin w.length)) (v : Fin w.length → Bool) :
    (Braid.closureDiagram (flipWord w)).State :=
  fun c => v (o.symm (c.cast (length_flipWord w)))

/-- At that state the letters turned back are those smoothed against the orientation. -/
theorem smoothingChoice_turnedState (o : Equiv.Perm (Fin w.length)) (v : Fin w.length → Bool)
    (t : Fin w.length) :
    smoothingChoice w (flipWord w) (length_flipWord w) (turnedState w o v) t =
      !turned w o v t := by
  have hget : ((flipWord w).get (t.cast (length_flipWord w).symm)).2 = !sgn w t := by simp [sgn]
  have hval : turnedState w o v (t.cast (length_flipWord w).symm) = v (o.symm t) :=
    congrArg (fun x => v (o.symm x)) (Fin.ext rfl)
  simp only [smoothingChoice, hget, hval, turned]
  cases v (o.symm t) <;> cases sgn w t <;> rfl

variable {w} {n : ℕ}

namespace IsCutVertex

variable {ts : List (Fin w.length)} {N Q : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}
  (h : IsCutVertex w n ts W d col row) (hN : Q + 1 + (n - 1) = N)

include h hN

omit hN in
/-- The weights of the gathered grid have the gathered degrees. -/
theorem isHomogeneous_cutWeight (p : Fin (Q + 1) × Fin (Q + 1)) :
    (cutWeight w n Q W p).IsHomogeneous (cutDegree n Q d p) :=
  IsHomogeneous.prod _ _ _ fun z _ => isHomogeneous_cutHom w (h.isHomogeneous z)

omit hN in
/-- The weights of degree zero of the gathered grid are units. -/
theorem isUnit_cutWeight (p : Fin (Q + 1) × Fin (Q + 1)) (hp : cutDegree n Q d p = 0) :
    IsUnit (cutWeight w n Q W p) :=
  IsUnit.prod_iff.2 fun z hz => (h.isUnit z (sum_eq_zero_iff.1 hp z hz)).map (cutHom w n)

variable {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = BraidGrid.pos w t)
  (s : (Braid.closureDiagram v).State)
  (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)
  {R : Fin w.length → Bool} (hR : ∀ t, t ∈ ts ↔ R t = true)

include hpos hts hR in
/-- **The homology at a through vertex**: the algebra of the circles without cut strands. -/
theorem hasPairsHomology (hthrough : IsThrough w n R) (S : SignAssignment (Q + 1)) :
    HasPairsHomology ((cutPairs w n ts).map fun p => (p.1, p.2, (1 : ℤ)))
      (weightedBoundary S (cutWeight w n Q W)) (fun _ => AddMonoidHom.id _) ⊥
      ((variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (cutCircleHom w v n s)) 0 := by
  classical
  refine (h.isWinged hN).hasPairsHomology (cutCircleHom w v n s)
    (isHomogeneous_cutCircleHom_X w v s) (cutCircleHom_surjective w v s hv hpos) _ S
    h.isHomogeneous_cutWeight h.isUnit_cutWeight (h.cutWeight_corner hN)
    (h.isSeparated hN hR hthrough)
    (fun T hT hin p hp hd => h.weight_notMem hv hpos s hts hN hT hin hp hd) ?_ ?_ ?_ ?_ 0
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨1, by omega, rfl,
      isHomogeneous_cutHom w ((((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).sub
        (isHomogeneous_X _ _)).sub (isHomogeneous_X _ _)),
      isHomogeneous_cutHom w ((((isHomogeneous_X _ _).add (isHomogeneous_X _ _)).add
        (isHomogeneous_X _ _)).add (isHomogeneous_X _ _))⟩
  · rw [List.length_map, cutPairs, List.length_map]
    have := h.add_length
    have := h.pos
    rw [card_cutVar w h.le]
    omega
  · rw [h.potential_cutWeight hN, ← map_zero (cutHom w n), ← h.potential_add, map_add,
      map_list_sum]
    simp [cutPairs, vertexPairs, comp_def, map_mul]
  · rw [← h.span_sup_wingRelationIdeal hv hpos s hts hN]
    congr 2
    ext x
    simp

include hR in
/-- **A vertex that is not through**: a contracting homotopy. -/
theorem exists_contractingHomotopy (hthrough : ¬ IsThrough w n R) (S : SignAssignment (Q + 1)) :
    ∃ H : (Equiv.Perm (Fin (Q + 1)) →₀ MvPolynomial (CutVar w n) ℚ) →ₗ[MvPolynomial (CutVar w n) ℚ]
        (Equiv.Perm (Fin (Q + 1)) →₀ MvPolynomial (CutVar w n) ℚ),
      ∀ x, weightedBoundary S (cutWeight w n Q W) (H x) +
        H (weightedBoundary S (cutWeight w n Q W) x) = x :=
  (h.isWinged hN).exists_contractingHomotopy _ S h.isUnit_cutWeight (h.cutWeight_corner hN)
    (h.exists_two_ends hN hR hthrough)

end IsCutVertex

variable (w) (hn : 0 < n) (hnm : n ≤ m) (o : Equiv.Perm (Fin w.length))
  (S : SignAssignment (size w - n + 1)) (v : Fin w.length → Bool)

/-- The piece at a vertex has a gathered merged grid as a model. -/
theorem exists_cutVertex_model (c : Fin w.length → Bool) :
    ∃ (N Q : ℕ) (_ : Q + 1 + (n - 1) = N) (W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ)
      (d : Fin N × Fin N → ℕ) (ts : List (Fin w.length)) (col row : Fin (size w) → Fin N)
      (sign : SignAssignment (Q + 1))
      (F : Family (MvPolynomial (CutVar w n) ℚ) w.length (Equiv.Perm (Fin (Q + 1)))),
      IsCutVertex w n ts W d col row ∧ (∀ t, t ∈ ts ↔ turned w o v t = true) ∧
      Family.MapsInto
        (((fusedGrid w hn hnm o).family S).pieceFamily ⅟2 (sgn w ∘ o) w.length le_rfl v)
        (cutPairs w n ts) F ∧
      (F.mat c).map constantCoeff = weightedMatrix sign (cutWeight w n Q W) := by
  obtain ⟨⟨N, q, hq, hsize, G, sign, W, d, ts, col, row, hM, hleft, htop, hwt, -, -, hts, hinto⟩⟩ :=
    nonempty_fusedModel w hn hnm o S w.length 0 (Nat.add_zero _) v
  obtain ⟨Q, rfl⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by omega⟩
  refine ⟨N, Q, hsize, W, d, ts, col, row, sign, _, ⟨hM, hn, hnm, hleft, htop⟩, fun t => ?_,
    hinto, ?_⟩
  · rw [hts]
    constructor
    · rintro ⟨_, e⟩
      simp [turned, e]
    · intro e
      exact ⟨(o.symm t).isLt, by
        revert e
        simp only [turned, Fin.eta]
        cases v (o.symm t) <;> cases sgn w t <;> simp⟩
  · rw [G.halfWeight_zero] at hwt
    rw [Family.map_constantCoeff_push]
    show (weightedMatrix sign (G.familyWeight _)).map _ = _
    rw [weightedMatrix_map, cutWeight, ← hwt]
    congr 1
    funext p
    simp [BlockGrid.familyWeight, BlockGrid.weightAt]

/-- **Over a through state** the piece of the fused grid has at the constant terms the algebra of
the circles without cut strands. -/
theorem exists_cyclic_fused (hthrough : IsThrough w n (turned w o v)) (c : Fin w.length → Bool) :
    ∃ z, LinearMap.IsCyclicHomology
      (((((fusedGrid w hn hnm o).family S).pieceFamily ⅟2 (sgn w ∘ o) w.length le_rfl v).mat
        c).map constantCoeff).vecMulLinear ⊥
      ((variableSquaresIdeal ℚ (FreeCircle w (flipWord w) n (turnedState w o v))).comap
        (cutCircleHom w (flipWord w) n (turnedState w o v))) z := by
  obtain ⟨N, Q, hN, W, d, ts, col, row, sign, F, hV, hR, hinto, hF⟩ :=
    exists_cutVertex_model w hn hnm o S v c
  have hts : ∀ t, t ∈ ts ↔
      smoothingChoice w (flipWord w) (length_flipWord w) (turnedState w o v) t = false :=
    fun t => by
    rw [hR, smoothingChoice_turnedState, Bool.not_eq_false']
  obtain ⟨E⟩ := nonempty_equivalence_weightedMatrix sign (cutWeight w n Q W)
  refine hinto.exists_cyclic_of_hasPairsHomology (c := c) (e := 0) ?_
  rw [hF]
  exact (hV.hasPairsHomology hN (length_flipWord w) (pos_flipWord w) _ hts hR hthrough
    sign).of_homotopyEquivalence E fun _ _ => rfl

/-- **Over a state that is not through** the piece of the fused grid has a contracting
homotopy at the constant terms. -/
theorem exists_contractingHomotopy_fused (hthrough : ¬ IsThrough w n (turned w o v))
    (c : Fin w.length → Bool) :
    ∃ H, ∀ x,
      (((((fusedGrid w hn hnm o).family S).pieceFamily ⅟2 (sgn w ∘ o) w.length le_rfl v).mat
        c).map constantCoeff).vecMulLinear (H x) +
      (H : _ →ₗ[MvPolynomial (CutVar w n) ℚ] _)
        ((((((fusedGrid w hn hnm o).family S).pieceFamily ⅟2 (sgn w ∘ o) w.length le_rfl v).mat
          c).map constantCoeff).vecMulLinear x) = x := by
  obtain ⟨N, Q, hN, W, d, ts, col, row, sign, F, hV, hR, hinto, hF⟩ :=
    exists_cutVertex_model w hn hnm o S v c
  obtain ⟨E⟩ := nonempty_equivalence_weightedMatrix sign (cutWeight w n Q W)
  refine hinto.exists_contractingHomotopy (c := c) ?_
  rw [hF]
  exact E.exists_contractingHomotopy (hV.exists_contractingHomotopy hN hR hthrough sign)

end Grid.BraidGrid
