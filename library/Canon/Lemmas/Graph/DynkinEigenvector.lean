/-
The diagrams `A`, `D`, `E` of Coxeter number `h` and the eigenvalue `2 cos (π / h)`.
-/
import Canon.Lemmas.Graph.PositiveEigenvector
import Canon.Lemmas.Graph.SmallNorm.Dynkin
import Canon.Lemmas.Subfactor.ADE.ArmCount
import Canon.PrincipalGraph.ADE

/-!
# Simply laced diagrams and their positive eigenvectors

* `PointedGraph.IsADEDiagram.exists_pos_eigenvector`: a diagram of Coxeter number `h` has a
  positive eigenvector of eigenvalue `2 cos (π / h)`.
* `PointedGraph.IsADEDiagram.adj_self`, `PointedGraph.IsADEDiagram.isConnected`,
  `PointedGraph.IsADEDiagram.finite`: it is loopless, connected and finite.
* `PointedGraph.isADEDiagram_of_pos_eigenvector`: conversely a connected loopless graph with such
  an eigenvector is a diagram of Coxeter number `h`.
-/

open Real

universe u

namespace PointedGraph

variable {V : Type u} {W : Type*} {G : PointedGraph V} {H : PointedGraph W}

/-- A tree with three arms with a fitting angle has a positive eigenvector. -/
theorem exists_pos_eigenvector_threeArm {p q r : ℕ} (A : Subfactor.ArmAngle p q r) :
    ∃ v : Fin (p + q + r + 1) → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j, ((threeArmTree p q r).adj i j : ℝ) * v j = 2 * cos A.x * v i := by
  refine ⟨fun i => A.weight i, fun i => A.weight_pos i.isLt, fun i => ?_⟩
  rw [← A.sum_weight i.isLt, ← Fin.sum_univ_eq_sum_range
    (fun b => if Subfactor.ArmRel p q i b then A.weight b else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Subfactor.threeArmTree_adj]
  split_ifs <;> simp

/-- A positive eigenvector is carried along an isomorphism of the underlying graphs. -/
theorem UnderlyingIsomorphic.exists_pos_eigenvector [Fintype V] [Fintype W] {c : ℝ}
    (h : G.UnderlyingIsomorphic H)
    (hH : ∃ w : W → ℝ, (∀ i, 0 < w i) ∧ ∀ i, ∑ j, (H.adj i j : ℝ) * w j = c * w i) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ ∀ i, ∑ j, (G.adj i j : ℝ) * v j = c * v i := by
  obtain ⟨e, he⟩ := h
  obtain ⟨w, hw, hHw⟩ := hH
  refine ⟨fun i => w (e i), fun i => hw _, fun i => ?_⟩
  rw [← hHw (e i), ← e.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [he]

/-- The path `A_n` has an eigenvector of eigenvalue `2 cos (π / (n + 1))`. -/
theorem exists_pos_eigenvector_dynkinTypeA {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : Fin (n - 1 + 1) → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j, ((dynkinTypeA n).adj i j : ℝ) * v j = 2 * cos (π / (n + 1 : ℕ)) * v i := by
  obtain ⟨e, -, he⟩ := Subfactor.dynkinTypeA_isomorphic_threeArm n
  refine UnderlyingIsomorphic.exists_pos_eigenvector ⟨e, he⟩ ?_
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain _ | m := n
  · refine ⟨fun _ => 1, fun _ => one_pos, fun i => ?_⟩
    norm_num [Subfactor.threeArmTree_adj, Subfactor.ArmRel, cos_pi_div_two]
  · have h := exists_pos_eigenvector_threeArm (Subfactor.ArmAngle.typeA m)
    simp only [Subfactor.ArmAngle.typeA] at h
    simpa [add_assoc, one_add_one_eq_two, two_add_one_eq_three] using h

/-- The fork `D_n` has an eigenvector of eigenvalue `2 cos (π / (2n - 2))`. -/
theorem exists_pos_eigenvector_dynkinTypeD {n : ℕ} (hn : 4 ≤ n) :
    ∃ v : Fin (n - 3 + 1 + 1 + 1) → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j, ((dynkinTypeD n).adj i j : ℝ) * v j = 2 * cos (π / (2 * n - 2 : ℕ)) * v i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := exists_pos_eigenvector_threeArm (Subfactor.ArmAngle.typeD m)
  rw [show ((2 * (m + 4) - 2 : ℕ) : ℝ) = 2 * m + 6 by
    rw [show 2 * (m + 4) - 2 = 2 * m + 6 by omega]; push_cast; rfl]
  exact h

variable {h : ℕ}

/-- **A diagram of Coxeter number `h` has a positive eigenvector of eigenvalue
`2 cos (π / h)`.** -/
theorem IsADEDiagram.exists_pos_eigenvector [Fintype V] (hG : G.IsADEDiagram h) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, ∑ j, (G.adj i j : ℝ) * v j = 2 * cos (π / h) * v i := by
  rcases hG with ⟨n, hn, rfl, e⟩ | ⟨n, hn, rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  · exact e.exists_pos_eigenvector (exists_pos_eigenvector_dynkinTypeA hn)
  · exact e.exists_pos_eigenvector (exists_pos_eigenvector_dynkinTypeD hn)
  · exact e.exists_pos_eigenvector (exists_pos_eigenvector_threeArm Subfactor.ArmAngle.typeE6)
  · exact e.exists_pos_eigenvector (exists_pos_eigenvector_threeArm Subfactor.ArmAngle.typeE7)
  · exact e.exists_pos_eigenvector (exists_pos_eigenvector_threeArm Subfactor.ArmAngle.typeE8)

/-- A diagram has finitely many vertices. -/
theorem IsADEDiagram.finite (hG : G.IsADEDiagram h) : Finite V := by
  rcases hG with ⟨n, -, -, e, -⟩ | ⟨n, -, -, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ <;>
    exact Finite.of_equiv _ e.symm

/-- A diagram has no loop. -/
theorem IsADEDiagram.adj_self (hG : G.IsADEDiagram h) (v : V) : G.adj v v = 0 := by
  rcases hG with ⟨n, -, -, e, he⟩ | ⟨n, -, -, e, he⟩ | ⟨-, e, he⟩ | ⟨-, e, he⟩ | ⟨-, e, he⟩ <;>
    simp [← he v v, dynkinTypeA, dynkinTypeD, dynkinTypeE, threeArmTree, ofSimpleGraph]

/-- The Coxeter number of a diagram is at least `2`. -/
theorem IsADEDiagram.two_le (hG : G.IsADEDiagram h) : 2 ≤ h := by
  rcases hG with ⟨n, _, _, -⟩ | ⟨n, _, _, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ | ⟨_, -⟩ <;> omega

/-- A tree with three arms is connected. -/
theorem isConnected_threeArmTree (p q r : ℕ) : (threeArmTree p q r).IsConnected := by
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨0, by omega⟩, ?_⟩
  suffices key : ∀ m (a : Fin (p + q + r + 1)), Subfactor.armHeight p q a = m →
      (SimpleGraph.fromRel fun v w => (threeArmTree p q r).adj v w ≠ 0).Reachable ⟨0, by omega⟩ a
    from fun a => key _ a rfl
  intro m
  induction m with
  | zero =>
    intro a ha
    rw [show a = ⟨0, by omega⟩ from Fin.ext (by
      have := a.isLt
      unfold Subfactor.armHeight at ha
      split_ifs at ha <;> simp only <;> omega)]
  | succ m ih =>
    intro a ha
    have := a.isLt
    let b : Fin (p + q + r + 1) :=
      ⟨if a.val = p + q + 1 then p else a.val - 1, by split_ifs <;> omega⟩
    have hb : Subfactor.armHeight p q b.val = m ∧ Subfactor.ArmRel p q b.val a.val ∧
        b.val ≠ a.val := by
      simp only [b]
      unfold Subfactor.armHeight Subfactor.ArmRel
      unfold Subfactor.armHeight at ha
      split_ifs at ha ⊢ <;> omega
    refine (ih b hb.1).trans (SimpleGraph.Adj.reachable ?_)
    exact (SimpleGraph.fromRel_adj _ _ _).2
      ⟨fun e => hb.2.2 (congrArg Fin.val e), .inl (by simp [Subfactor.threeArmTree_adj, hb.2.1])⟩

/-- Connectedness is carried along an isomorphism of the underlying graphs. -/
theorem UnderlyingIsomorphic.isConnected (e : G.UnderlyingIsomorphic H) (hH : H.IsConnected) :
    G.IsConnected := by
  obtain ⟨e, he⟩ := e
  let f : (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0) ≃g
      (SimpleGraph.fromRel fun v w => H.adj v w ≠ 0) :=
    ⟨e, by simp [SimpleGraph.fromRel_adj, he]⟩
  exact f.connected_iff.2 hH

/-- A diagram is connected. -/
theorem IsADEDiagram.isConnected (hG : G.IsADEDiagram h) : G.IsConnected := by
  rcases hG with ⟨n, -, -, e⟩ | ⟨n, -, -, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · obtain ⟨f, -, hf⟩ := Subfactor.dynkinTypeA_isomorphic_threeArm n
    exact e.isConnected (UnderlyingIsomorphic.isConnected ⟨f, hf⟩ (isConnected_threeArmTree _ _ _))
  all_goals exact e.isConnected (isConnected_threeArmTree _ _ _)

/-- **A connected loopless graph with a positive eigenvector of eigenvalue `2 cos (π / h)` is a
diagram of Coxeter number `h`.** -/
theorem isADEDiagram_of_pos_eigenvector [Fintype V] (loopless : ∀ v, G.adj v v = 0)
    (conn : G.IsConnected) {v : V → ℝ} (hv : ∀ i, 0 < v i) (hh : 2 ≤ h)
    (hGv : ∀ i, ∑ j, (G.adj i j : ℝ) * v j = 2 * cos (π / h) * v i) : G.IsADEDiagram h := by
  have hmem : ∀ {n : ℕ}, 2 ≤ n → π / (n : ℝ) ∈ Set.Icc (0 : ℝ) π := fun {n} hn =>
    ⟨by positivity, div_le_self pi_pos.le (by norm_cast; omega)⟩
  have hlt : 2 * cos (π / h) < 2 := by
    have hpos : (0 : ℝ) < π / h := by positivity
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (hmem hh).2 hpos
    rw [cos_zero] at this
    linarith
  have hfin := PositiveEigenvector.finite_of_loopless G.adj_comm conn hv hGv hlt loopless
  obtain ⟨h', hG⟩ : ∃ h', G.IsADEDiagram h' := by
    rcases hfin.underlyingIsomorphic with ⟨n, hn, e⟩ | ⟨n, hn, e⟩ | e | e | e
    exacts [⟨_, .inl ⟨n, hn, rfl, e⟩⟩, ⟨_, .inr (.inl ⟨n, hn, rfl, e⟩)⟩,
      ⟨_, .inr (.inr (.inl ⟨rfl, e⟩))⟩, ⟨_, .inr (.inr (.inr (.inl ⟨rfl, e⟩)))⟩,
      ⟨_, .inr (.inr (.inr (.inr ⟨rfl, e⟩)))⟩]
  obtain ⟨w, hw, hGw⟩ := hG.exists_pos_eigenvector
  have : Nonempty V := ⟨G.base⟩
  have hc := PositiveEigenvector.eigenvalue_eq G.adj_comm hv hGv hw hGw
  have heq := injOn_cos (hmem hG.two_le) (hmem hh) (by linarith)
  rw [div_eq_mul_inv, div_eq_mul_inv] at heq
  have : (h' : ℝ) = h := inv_inj.1 (mul_left_cancel₀ pi_ne_zero heq)
  exact (Nat.cast_injective this) ▸ hG

end PointedGraph
