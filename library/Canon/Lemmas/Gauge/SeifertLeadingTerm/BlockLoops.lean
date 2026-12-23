/-
The transports around the loops of the block cells.
-/
import Canon.Lemmas.Covering.PullbackPotential
import Canon.Lemmas.Gauge.CellTorsion.EdgeTransport
import Canon.Lemmas.Gauge.Holonomy.AdjointTrace
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.CellTorsion
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Capped
import Canon.Lemmas.Gauge.SeifertLeadingTerm.FibreData

/-!
# The transports around the loops of the block cells

The first edges along the fibre over the root node and along each boundary circle of the block
cells follow the fibre and the circle around the end.  So their transports are the inverse adjoint
matrices of the transports of these loops, the one of the circle up to conjugacy, as it starts at
another point.

* `Manifold3.SeifertBlocks.fibreTransport_block`: the fibre.
* `Manifold3.SeifertBlocks.exists_circleTransport_block`: the circles.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open Metric Set Real

set_option synthInstance.maxSize 512
set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

open Gauge Gauge.SeifertTorsion

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b)
  {n : ℕ} (hβ : ∀ i, 0 < β i) {mid : Fin (n + 1)} (hmid : 2 * (mid : ℕ) = n + 1)
  (hw : ∀ i, (B.endSlope hβ i).width ≤ ((mid : ℕ) : ℤ))

omit [T2Space M] in
/-- The two ends of an edge of the product lie below it. -/
theorem below_edgeEnds (e : ProductEdge n n) :
    (B.blockCells hβ hmid hw).Below (B.blockCellEquiv hβ hmid hw 0 (edgeHead mid e)).1
        (B.blockCellEquiv hβ hmid hw 1 e).1 ∧
      (B.blockCells hβ hmid hw).Below (B.blockCellEquiv hβ hmid hw 0 (edgeTail e)).1
        (B.blockCellEquiv hβ hmid hw 1 e).1 := by
  have hn : n ≠ 0 := by omega
  have hm : mid ≠ 0 := fun h => by rw [h, Fin.val_zero] at hmid; omega
  obtain ⟨-, hne⟩ := productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm (edgeHead mid e) e
  have hQ : edgeTwist (1 : Fin 3 → ℤ) e = 1 := by
    rcases e with ⟨⟨i, j⟩ | i, k⟩ | ⟨z, k⟩ <;> simp [edgeTwist]
  refine ⟨B.below_of_integerBoundary_ne_zero hβ hmid hw 0 _ _ ?_,
    B.below_of_integerBoundary_ne_zero hβ hmid hw 0 _ _ ?_⟩ <;>
    show productBoundaryOne (1 : Fin 3 → ℤ) mid n _ e ≠ 0 <;>
    rw [(productBoundaryOne_apply hn (1 : Fin 3 → ℤ) hn hm _ e).1]
  · simp [hne, hQ]
  · simp [Ne.symm hne]

omit [T2Space M] in
/-- The centre of a node is its point of the grid. -/
theorem cell_node_zero (p : PantsNode n × Fin (n + 1)) :
    (B.blockCells hβ hmid hw).cell (B.blockCellEquiv hβ hmid hw 0 p).1 0 =
      B.gridPoint (n + 1) p.1.1 (nodeRep p.1.2, (p.2 : ℕ)) :=
  (B.image_productNode_ball p).subset ⟨_, mem_ball_self one_pos, rfl⟩

/-- The closed step of a grid lies in the closed cell with that open step. -/
theorem gridPoint_mem_closedCell {c : BlockCell n} {i : Fin 3} {S : Set (ℝ × ℝ)}
    (hS : B.gridPoint (n + 1) i '' S ⊆ (B.blockCells hβ hmid hw).cell c '' ball 0 1)
    {x : ℝ × ℝ} (hx : x ∈ closure S) :
    B.gridPoint (n + 1) i x ∈ (B.blockCells hβ hmid hw).cell c '' closedBall 0 1 := by
  have hc : Continuous (B.gridPoint (n + 1) i) := by
    rw [funext (B.gridPoint_eq_capPoint (n + 1) i)]
    exact (B.continuous_capPoint i).comp (by fun_prop)
  exact ((B.blockCells hβ hmid hw).isClosed_image_closedBall c).closure_subset_iff.2
    (hS.trans (image_mono ball_subset_closedBall))
    (image_closure_subset_closure_image hc ⟨x, hx, rfl⟩)

variable {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {u : BlockCell n → BlockCell n → Matrix (Fin 3) (Fin 3) ℝ}
  (hpath : ∀ c c', c = c' ∨ (B.blockCells hβ hmid hw).Below c c' →
    ∀ p : Path ((B.blockCells hβ hmid hw).cell c 0) ((B.blockCells hβ hmid hw).cell c' 0),
      (∀ t, p t ∈ (B.blockCells hβ hmid hw).cell c' '' closedBall 0 1) →
        u c c' = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ))

/-- The time of the `k`-th node on a loop with `n + 1` steps. -/
def stepTime (n k : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((k : ℝ) / (n + 1 : ℕ))

/-- Its value. -/
theorem coe_stepTime {k : ℕ} (hk : k ≤ n + 1) :
    (stepTime n k : ℝ) * (n + 1 : ℕ) = k := by
  have h0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h : (k : ℝ) / (n + 1 : ℕ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one h0]; exact_mod_cast hk⟩
  rw [stepTime, projIcc_of_mem _ h, div_mul_cancel₀ _ h0.ne']

/-- The times increase. -/
theorem monotone_stepTime : Monotone (stepTime n) := fun _ _ h =>
  monotone_projIcc _ (div_le_div_of_nonneg_right (Nat.cast_le.2 h) (by positivity))

/-- A number of a node on a circle, up to whole turns. -/
theorem exists_ofNat_eq (k : ℕ) :
    ∃ p : ℤ, (((Fin.ofNat (n + 1) k : Fin (n + 1)) : ℕ) : ℝ) = k + p * (n + 1 : ℕ) := by
  refine ⟨-((k / (n + 1) : ℕ) : ℤ), ?_⟩
  have h := Nat.mod_add_div k (n + 1)
  have h' : ((k % (n + 1) : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) * (k / (n + 1) : ℕ) = k := by
    exact_mod_cast h
  rw [Fin.val_ofNat]
  generalize k % (n + 1) = r at h'
  generalize k / (n + 1) = d at h'
  push_cast at h' ⊢
  linarith

/-- The node after the `k`-th is the `k + 1`-st. -/
theorem ofNat_add_one (k : ℕ) :
    (Fin.ofNat (n + 1) k : Fin (n + 1)) + 1 = Fin.ofNat (n + 1) (k + 1) :=
  Fin.ext (by simp [Fin.val_add])

include hpath in
/-- **The transport around the fibre.**  If the fibre over the root acts trivially, so does the
transport along its edges. -/
theorem fibreTransport_block
    (hfib : ∀ (z : ℂ) (hz : z ∈ domain),
      adjointMatrix (τ.toFun (B.fibreLoop hz) : Matrix (Fin 2) (Fin 2) ℂ) = 1) :
    fibreTransport (edgeTransport (B.blockCellEquiv hβ hmid hw) u mid) ((0, 0) : PantsNode n)
      (n + 1) = 1 := by
  set x : PantsNode n := (0, 0) with hx
  set z := gridCircle (n + 1) x.1 (nodeRep x.2) with hzdef
  have hz : z ∈ domain := ring_mem_domain _ _ _
  set γ := B.fibreLoop hz with hγdef
  have hγ : ∀ s : unitInterval,
      γ s = B.gridPoint (n + 1) x.1 (nodeRep x.2, (s : ℝ) * (n + 1 : ℕ)) := by
    intro s
    show B.pants _ = B.pants _
    refine congrArg B.pants (Prod.ext ?_ rfl)
    show (s : ℝ) * (2 * π) = 2 * π * ((s : ℝ) * (n + 1 : ℕ)) / (n + 1 : ℕ)
    field_simp
  have hnode : ∀ k ≤ n + 1, γ (stepTime n k) = (B.blockCells hβ hmid hw).cell
      (B.blockCellEquiv hβ hmid hw 0 (x, Fin.ofNat (n + 1) k)).1 0 := by
    intro k hk
    obtain ⟨p, hp⟩ := exists_ofNat_eq (n := n) k
    rw [cell_node_zero, hγ, coe_stepTime hk, hp]
    simpa using (B.gridPoint_add n.succ_ne_zero x.1 ((nodeRep x.2 : ℝ), (k : ℝ)) 0 p).symm
  rw [CellTorsion.chain_eq_adjointMatrix hpath γ
    (fun k => (B.blockCellEquiv hβ hmid hw 0 (x, Fin.ofNat (n + 1) k)).1)
    (fun k => (B.blockCellEquiv hβ hmid hw 1 (.inr (x, Fin.ofNat (n + 1) k))).1)
    (stepTime n) ?_ ?_ hnode (fun k _ => monotone_stepTime (Nat.le_succ k)) ?_
    (fibreTransport (edgeTransport (B.blockCellEquiv hβ hmid hw) u mid) x) rfl ?_,
    coe_inv_specialUnitaryGroup, adjointMatrix_star, hfib z hz, Matrix.transpose_one]
  · simp [stepTime]
  · refine Subtype.ext ?_
    have h := coe_stepTime (n := n) le_rfl
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℝ) ≠ 0)
      (h.trans (by simp))
  · intro k hk
    have h := B.below_edgeEnds hβ hmid hw (.inr (x, Fin.ofNat (n + 1) k))
    refine ⟨h.2, ?_, fun s hs' => ?_⟩
    · rw [← ofNat_add_one]
      exact h.1
    obtain ⟨p, hp⟩ := exists_ofNat_eq (n := n) k
    have hlo : (k : ℝ) ≤ (s : ℝ) * (n + 1 : ℕ) := by
      rw [← coe_stepTime (n := n) hk.le]
      exact mul_le_mul_of_nonneg_right hs'.1 (by positivity)
    have hhi : (s : ℝ) * (n + 1 : ℕ) ≤ k + 1 := by
      refine (mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ _ from hs'.2) (by positivity)).trans_eq ?_
      rw [coe_stepTime (by omega : k + 1 ≤ n + 1)]
      push_cast
      rfl
    rw [hγ, ← B.gridPoint_add n.succ_ne_zero x.1 ((nodeRep x.2 : ℝ), (s : ℝ) * (n + 1 : ℕ)) 0 p]
    refine B.gridPoint_mem_closedCell hβ hmid hw
      (B.image_productFibre_ball x (Fin.ofNat (n + 1) k)).symm.subset ?_
    rw [closure_prod_eq, closure_singleton, closure_Ioo (by simp)]
    refine ⟨by simp, ?_⟩
    rw [hp]
    exact ⟨by linarith, by linarith⟩
  · intro k _
    show _ * _ = _
    simp only [edgeTransport, edgeHead, edgeTail]
    congr 4
    rw [ofNat_add_one]

include hpath in
/-- **The transports around the circles** are the inverse rotations of the ends, up to
conjugacy. -/
theorem exists_circleTransport_block (i : Fin 3) :
    ∃ K : Matrix (Fin 3) (Fin 3) ℝ, K.transpose * K = 1 ∧
      circleTransport (edgeTransport (B.blockCellEquiv hβ hmid hw) u mid) i =
        K.transpose * (adjointMatrix
          (τ.toFun (B.ringLoop (endIndex i)) : Matrix (Fin 2) (Fin 2) ℂ)).transpose * K := by
  set e := endIndex i
  set c := endShift i
  have hcont : ∀ j, Continuous fun χ : ℝ => ring j 0 χ := fun j => by
    fin_cases j <;> simp only [ring] <;> fun_prop
  let f : C(ℝ, M) := ⟨fun x => B.pants (0, ring e 0 x), continuous_iff_continuousAt.2 fun x =>
    (B.continuousAt_pants (ring_mem_domain e 0 x)).comp
      (f := fun x : ℝ => ((0 : ℝ), ring e 0 x))
      (Continuous.continuousAt (continuous_const.prodMk (hcont e)))⟩
  have hper : ∀ x, f (x + 2 * π) = f x := fun x => by
    show B.pants (0, ring e 0 (x + 2 * π)) = _
    congr 2
    have e1 := Complex.exp_int_mul_two_pi_mul_I 1
    generalize e = e'
    fin_cases e' <;> simp [ring, add_mul, Complex.exp_add, Complex.exp_neg, neg_add_rev]
  obtain ⟨v, hv⟩ := τ.exists_potential_map f
  obtain ⟨K, hK⟩ := τ.exists_forall_eq_const_mul hv ⟨fun x => x + 2 * π, by fun_prop⟩ hper
  let seg : ∀ x : ℝ, Path x (x + 2 * π) := fun x =>
    { toFun := fun s => x + (s : ℝ) * (2 * π)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let γ : Path (f c) (f c) := ((seg c).map f.continuous).cast rfl (hper c).symm
  have hring : τ.toFun (B.ringLoop e) = (v 0)⁻¹ * K * v 0 := by
    rw [mul_assoc, ← hK 0]
    show _ = (v 0)⁻¹ * v ((0 : ℝ) + 2 * π)
    rw [← hv (seg 0)]
    exact τ.toFun_congr _ _ fun s => by simp [seg, f, ringLoop]
  have hγv : τ.toFun γ = ((v 0)⁻¹ * v c)⁻¹ * τ.toFun (B.ringLoop e) * ((v 0)⁻¹ * v c) := by
    rw [hring, PathTransport.map_cast, hv]
    show _ * v (c + 2 * π) = _
    rw [show v (c + 2 * π) = K * v c from hK c]
    group
  refine ⟨adjointMatrix (((v 0)⁻¹ * v c : specialUnitaryGroup (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ), mul_eq_one_comm.1 (adjointMatrix_mul_transpose _), ?_⟩
  rw [← adjointMatrix_star, ← adjointMatrix_star, ← coe_inv_specialUnitaryGroup,
    ← coe_inv_specialUnitaryGroup, ← adjointMatrix_mul, ← adjointMatrix_mul]
  have hγ : ∀ s : unitInterval,
      γ s = B.gridPoint (n + 1) i ((s : ℝ) * (n + 1 : ℕ), ((0 : Fin (n + 1)) : ℕ)) := by
    intro s
    show B.pants _ = B.pants _
    refine congrArg B.pants (Prod.ext (by simp) (congrArg (ring e 0) ?_))
    show c + (s : ℝ) * (2 * π) = 2 * π * ((s : ℝ) * (n + 1 : ℕ)) / (n + 1 : ℕ) + c
    field_simp
    ring
  have hshift : ∀ k : ℕ, ∃ p : ℤ,
      (nodeRep (Fin.ofNat (n + 1) k : Fin (n + 1)) : ℝ) = k + p * (n + 1 : ℕ) := by
    intro k
    obtain ⟨p, hp⟩ := exists_ofNat_eq (n := n) k
    obtain ⟨-, q, hq⟩ := nodeRep_mem (Fin.ofNat (n + 1) k : Fin (n + 1))
    refine ⟨p + q, ?_⟩
    rw [hq]
    push_cast at hp ⊢
    linarith
  have hnode : ∀ k ≤ n + 1, γ (stepTime n k) = (B.blockCells hβ hmid hw).cell
      (B.blockCellEquiv hβ hmid hw 0 ((i, Fin.ofNat (n + 1) k), 0)).1 0 := by
    intro k hk
    obtain ⟨p, hp⟩ := hshift k
    rw [cell_node_zero, hγ, coe_stepTime hk, hp]
    simpa using (B.gridPoint_add n.succ_ne_zero i ((k : ℝ), (0 : ℝ)) p 0).symm
  rw [show ((v 0)⁻¹ * v c)⁻¹ * (τ.toFun (B.ringLoop e))⁻¹ * ((v 0)⁻¹ * v c) = (τ.toFun γ)⁻¹ by
    rw [hγv]; group]
  refine CellTorsion.chain_eq_adjointMatrix hpath γ
    (fun k => (B.blockCellEquiv hβ hmid hw 0 ((i, Fin.ofNat (n + 1) k), 0)).1)
    (fun k => (B.blockCellEquiv hβ hmid hw 1 (.inl (.inl (i, Fin.ofNat (n + 1) k), 0))).1)
    (stepTime n) ?_ ?_ hnode (fun k _ => monotone_stepTime (Nat.le_succ k)) ?_
    (arcTransport (edgeTransport (B.blockCellEquiv hβ hmid hw) u mid) i) rfl ?_
  · simp [stepTime]
  · refine Subtype.ext ?_
    have h := coe_stepTime (n := n) le_rfl
    exact mul_right_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero : ((n + 1 : ℕ) : ℝ) ≠ 0)
      (h.trans (by simp))
  · intro k hk
    have h := B.below_edgeEnds hβ hmid hw (.inl (.inl (i, Fin.ofNat (n + 1) k), 0))
    refine ⟨h.2, ?_, fun s hs' => ?_⟩
    · rw [← ofNat_add_one]
      exact h.1
    obtain ⟨p, hp⟩ := hshift k
    have hlo : (k : ℝ) ≤ (s : ℝ) * (n + 1 : ℕ) := by
      rw [← coe_stepTime (n := n) hk.le]
      exact mul_le_mul_of_nonneg_right hs'.1 (by positivity)
    have hhi : (s : ℝ) * (n + 1 : ℕ) ≤ k + 1 := by
      refine (mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ _ from hs'.2) (by positivity)).trans_eq ?_
      rw [coe_stepTime (by omega : k + 1 ≤ n + 1)]
      push_cast
      rfl
    rw [hγ, ← B.gridPoint_add n.succ_ne_zero i ((s : ℝ) * (n + 1 : ℕ), _) p 0]
    refine B.gridPoint_mem_closedCell hβ hmid hw
      (B.image_productArc_ball (i, Fin.ofNat (n + 1) k) 0).symm.subset ?_
    rw [closure_prod_eq, closure_singleton, closure_Ioo (by simp)]
    refine ⟨?_, by simp⟩
    rw [hp]
    exact ⟨by linarith, by linarith⟩
  · intro k _
    show _ * _ = _
    simp only [edgeTransport, edgeHead, edgeTail, pantsHead, pantsTail]
    congr 5
    rw [ofNat_add_one]

end Manifold3.SeifertBlocks
