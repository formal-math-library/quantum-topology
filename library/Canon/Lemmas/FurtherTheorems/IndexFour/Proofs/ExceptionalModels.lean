import Canon.Lemmas.FurtherTheorems.IndexFour.ExceptionalGraph
import Canon.Lemmas.FurtherTheorems.IndexFour.ExceptionalTables
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Recognition
import Canon.Subfactor.ADE.Proofs.Existence

/-!
# Subfactors of index four with the extended diagrams `E₆`, `E₇` and `E₈`

The connection of the imaginary unit on an extended diagram of type `E` has as many flat fields into
its powers as there are closed walks at the end of a longest arm, up to one step beyond the branch.
So the subfactor of the connection, which has index `4`, has this diagram as principal graph.

## Main results

* `FurtherTheorems.IndexFour.exists_isPrincipalGraph_affineDynkinE6`,
  `exists_isPrincipalGraph_affineDynkinE7`, `exists_isPrincipalGraph_affineDynkinE8`: a subfactor of
  index `4` in every hyperfinite factor of type II₁.
-/

open PointedGraph Subfactor

universe u

namespace FurtherTheorems.IndexFour

namespace ArmWeight

variable {p q r : ℕ} (A : ArmWeight p q r)

/-- The flat fields are as many as the closed walks, up to one step beyond the branch, when a
cap-free function separates two of the climbs. -/
theorem finrank_flat {k : ℕ} [NeZero (2 * k)] (hk : k ≤ p + 1)
    {x y : Fin (p + q + r + 1)}
    (htips : ∀ v : Fin (p + q + r + 1), armHeight p q v.val = k → v = x ∨ v = y)
    {g : (ZMod (2 * k) → Fin (p + q + r + 1)) → ℂ} {η : ℂ}
    (hg : CupInsertion.IsCapFree (fun a b : Fin (p + q + r + 1) => ArmRel p q a.val b.val) g η)
    (hηn : η ^ (2 * k) = 1) (hη : η * (-1) ^ (k + 1) = -1)
    (hx : g (StringGraph.climb (K := A.graph) k (fun i => ⟨min i (p + q + r), by omega⟩) x) = 1)
    (hy : g (StringGraph.climb (K := A.graph) k (fun i => ⟨min i (p + q + r), by omega⟩) y) = -1)
    {j : ℕ} (hj : j ≤ k) :
    Module.finrank ℂ (Connection.Flat (Connection.one A.graph) (A.epsilon.power j)) =
      (A.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  refine A.epsilon.finrank_flat_power_of_capFree A.isConnected (A.height k hk)
    (u := fun i => ⟨min i (p + q + r), by omega⟩) ?_ (x := x) (y := y) htips (g := g) hg hηn ?_
    (by rw [hx]; exact one_ne_zero) (by rw [hx, hy]) hj
  · intro i hi
    change armHeight p q (min i (p + q + r)) = i
    unfold armHeight
    split_ifs <;> omega
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
    change η * (Complex.I ^ 2) ^ (k + 1) = -1
    rwa [Complex.I_sq]

/-- **The subfactor of the connection.**  When the flat fields are as many as the closed walks up to
one step beyond the branch, every hyperfinite factor of type II₁ has a subfactor of index `4` whose
principal graph branches at the same distance. -/
theorem exists_branchesAt (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hflat : ∀ j ≤ p + 1,
      Module.finrank ℂ (Connection.Flat (Connection.one A.graph) (A.epsilon.power j)) =
        (A.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
      M.IsHyperfiniteB ∧ VonNeumannAlgebra.IsPrincipalGraph N M Γ ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧ BranchesAt Γ p := by
  have := A.nonempty_start
  have ho : (A.graph.adjMatrix ^ 2) (⟨0, by omega⟩ : A.graph.V) ⟨0, by omega⟩ ≤ 1 := by
    rw [A.adjMatrix_pow_eq_walkCount, show (2 : ℕ) = 2 * 1 from rfl,
      walkCount_threeArm_two_mul hp]
    decide
  obtain ⟨H, _, _, _, N, M, hNM, hN, hM, hyp, hidx, hwalk⟩ :=
    A.epsilon.exists_subfactor_walkCount.{0} A.isConnected
      (show (1 : ℝ) < 2 by norm_num) ho
  have h4 : VonNeumannAlgebra.jonesIndex N M = 4 := by
    rw [hidx]
    change ENNReal.ofReal (2 * 2) = 4
    norm_num
  obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hM hNM
    (by rw [h4]; exact ENNReal.ofNat_ne_top)
  have hcount : ∀ j ≤ p + 1, Γ.walkCount (2 * j) Γ.base =
      (threeArmTree p q r).walkCount (2 * j) (threeArmTree p q r).base := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [mul_zero, walkCount_zero_base, walkCount_zero_base]
    · rw [hwalk V Γ hΓ.2.2.2.2 j h0, hflat j hj, A.adjMatrix_pow_eq_walkCount]
  have hb := branchesAt_threeArm (p := p) hq hr
  exact ⟨H, _, _, _, N, M, V, Γ, hyp, hΓ, h4, fun j hj => (hcount j (by omega)).trans (hb.1 j hj),
    by rw [hcount _ le_rfl]; exact hb.2⟩

/-- The flat fields of the extended diagram of `E₆`. -/
theorem finrank_flat_weightE6 {j : ℕ} (hj : j ≤ 3) :
    Module.finrank ℂ (Connection.Flat (Connection.one weightE6.graph) (weightE6.epsilon.power j)) =
      (weightE6.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero (2 * 3) := ⟨by omega⟩
  have hclimb : ∀ z : Fin (2 + 2 + 2 + 1), StringGraph.climb (K := weightE6.graph) 3
      (fun i => ⟨min i (2 + 2 + 2), by omega⟩) z = ![0, 1, 2, z, 2, 1] := by
    intro z
    funext i
    fin_cases i <;> rfl
  refine weightE6.finrank_flat (k := 3) (by omega) (x := ⟨3, by decide⟩) (y := ⟨5, by decide⟩) (by decide)
    (g := fieldE6) (η := -1) isCapFree_fieldE6 (by norm_num) (by norm_num) ?_ ?_ hj
  · rw [hclimb]
    exact fieldE6_climb.1
  · rw [hclimb]
    exact fieldE6_climb.2

/-- The flat fields of the extended diagram of `E₇`. -/
theorem finrank_flat_weightE7 {j : ℕ} (hj : j ≤ 4) :
    Module.finrank ℂ (Connection.Flat (Connection.one weightE7.graph) (weightE7.epsilon.power j)) =
      (weightE7.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero (2 * 4) := ⟨by omega⟩
  have hclimb : ∀ z : Fin (3 + 3 + 1 + 1), StringGraph.climb (K := weightE7.graph) 4
      (fun i => ⟨min i (3 + 3 + 1), by omega⟩) z = ![0, 1, 2, 3, z, 3, 2, 1] := by
    intro z
    funext i
    fin_cases i <;> rfl
  refine weightE7.finrank_flat (k := 4) (by omega) (x := ⟨4, by decide⟩) (y := ⟨7, by decide⟩) (by decide)
    (g := fieldE7) (η := 1) isCapFree_fieldE7 (by norm_num) (by norm_num) ?_ ?_ hj
  · rw [hclimb]
    exact fieldE7_climb.1
  · rw [hclimb]
    exact fieldE7_climb.2

/-- The flat fields of the extended diagram of `E₈`. -/
theorem finrank_flat_weightE8 {j : ℕ} (hj : j ≤ 6) :
    Module.finrank ℂ (Connection.Flat (Connection.one weightE8.graph) (weightE8.epsilon.power j)) =
      (weightE8.graph.adjMatrix ^ (2 * j)) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  have : NeZero (2 * 6) := ⟨by omega⟩
  have hclimb : ∀ z : Fin (5 + 2 + 1 + 1), StringGraph.climb (K := weightE8.graph) 6
      (fun i => ⟨min i (5 + 2 + 1), by omega⟩) z = ![0, 1, 2, 3, 4, 5, z, 5, 4, 3, 2, 1] := by
    intro z
    funext i
    fin_cases i <;> rfl
  refine weightE8.finrank_flat (k := 6) (by omega) (x := ⟨6, by decide⟩) (y := ⟨8, by decide⟩) (by decide)
    (g := fieldE8) (η := 1) isCapFree_fieldE8 (by norm_num) (by norm_num) ?_ ?_ hj
  · rw [hclimb]
    exact fieldE8_climb.1
  · rw [hclimb]
    exact fieldE8_climb.2

end ArmWeight

universe v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- A subfactor of index `4` of a hyperfinite factor gives one in every hyperfinite factor, with an
isomorphic principal graph. -/
theorem exists_isPrincipalGraph_of_isomorphic (hΓ : N.IsPrincipalGraph M Γ)
    (h4 : VonNeumannAlgebra.jonesIndex N M = 4) (hyp : M.IsHyperfiniteB) {W : Type*}
    {D : PointedGraph W} (hD : Γ.Isomorphic D) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (R : VonNeumannAlgebra K) (hR : R.IsIIOneFactor)
    (hypR : R.IsHyperfiniteB) :
    ∃ P, VonNeumannAlgebra.jonesIndex P R = 4 ∧ VonNeumannAlgebra.IsPrincipalGraph P R D := by
  obtain ⟨P, ⟨θ, hθ⟩, hP⟩ := (isPrincipalGraph_of_isomorphic hΓ hD).exists_of_isHyperfiniteB hyp R
    hR hypR
  exact ⟨P, (VonNeumannAlgebra.jonesIndex_eq_of_starAlgEquiv hΓ.2.1 hR θ hΓ.2.2.1 hP.2.2.1 hθ
    hΓ.1).trans h4, hP⟩

/-- **Existence for the extended diagram `E₆`.** -/
theorem exists_isPrincipalGraph_affineDynkinE6 (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hypR : R.IsHyperfiniteB) :
    ∃ P, VonNeumannAlgebra.jonesIndex P R = 4 ∧
      VonNeumannAlgebra.IsPrincipalGraph P R affineDynkinE6 := by
  obtain ⟨_, _, _, _, N, M, V, Γ, hyp, hΓ, h4, hb⟩ := weightE6.exists_branchesAt (by omega)
    (by omega) (by omega) fun j hj => ArmWeight.finrank_flat_weightE6 hj
  rcases (isMarkedDiagram_of_isPrincipalGraph hΓ h4).cases_of_branchesAt hb with
    h | h | h | h | h
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact exists_isPrincipalGraph_of_isomorphic hΓ h4 hyp h.2 R hR hypR
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)

/-- **Existence for the extended diagram `E₇`.** -/
theorem exists_isPrincipalGraph_affineDynkinE7 (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hypR : R.IsHyperfiniteB) :
    ∃ P, VonNeumannAlgebra.jonesIndex P R = 4 ∧
      VonNeumannAlgebra.IsPrincipalGraph P R affineDynkinE7 := by
  obtain ⟨_, _, _, _, N, M, V, Γ, hyp, hΓ, h4, hb⟩ := weightE7.exists_branchesAt (by omega)
    (by omega) (by omega) fun j hj => ArmWeight.finrank_flat_weightE7 hj
  rcases (isMarkedDiagram_of_isPrincipalGraph hΓ h4).cases_of_branchesAt hb with
    h | h | h | h | h
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact exists_isPrincipalGraph_of_isomorphic hΓ h4 hyp h.2 R hR hypR
  · exact absurd h.1 (by omega)

/-- **Existence for the extended diagram `E₈`.** -/
theorem exists_isPrincipalGraph_affineDynkinE8 (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor)
    (hypR : R.IsHyperfiniteB) :
    ∃ P, VonNeumannAlgebra.jonesIndex P R = 4 ∧
      VonNeumannAlgebra.IsPrincipalGraph P R affineDynkinE8 := by
  obtain ⟨_, _, _, _, N, M, V, Γ, hyp, hΓ, h4, hb⟩ := weightE8.exists_branchesAt (by omega)
    (by omega) (by omega) fun j hj => ArmWeight.finrank_flat_weightE8 hj
  rcases (isMarkedDiagram_of_isPrincipalGraph hΓ h4).cases_of_branchesAt hb with
    h | h | h | h | h
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · exact exists_isPrincipalGraph_of_isomorphic hΓ h4 hyp h.2 R hR hypR

end FurtherTheorems.IndexFour
