/-
What a string of charges of the toric code costs.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.ToricString

/-!
# The energy of a string of charges

A flip made from a ground state of the toric code spoils the vertex terms of the nodes where its
labelling is open and the plaquette terms of the squares whose loops visit such a node, and no
other term. A straight string is open at its two ends only, and the squares that visit a node are
moved along with it by the translations of the half space, so the number of spoiled terms does not
depend on the length of the string.

## Main results

* `apply_flipOp_vertexTerm_flipOp` and `apply_flipOp_plaquetteTerm_flipOp`: the values of the terms
  after a flip.
* `ncard_visits_shiftNode`: the number of squares that visit a node is unchanged by translation.
* `exists_card_visits_pathFlip`: the number of squares that visit an end of a straight string.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang HalfSpaceLattice LatticeConjectures LatticeConjectures.SignModel
  Quantum.Lattice

/-! ### Translations -/

/-- Translation of the nodes of the half space along its boundary plane. -/
def shiftNode (a b : ℤ) (x : Node) : Node := ⟨(x.1.1 + a, x.1.2.1 + b, x.1.2.2), x.2⟩

/-- Translation of the squares of the half space along its boundary plane. -/
def shiftPlaquette (a b : ℤ) (P : Plaquette) : Plaquette :=
  ((P.1.1 + a, P.1.2.1 + b, P.1.2.2), P.2)

/-- Steps along an axis are compatible with translation. -/
theorem step_shift (a b : ℤ) (p : Point) (i : Fin 3) :
    step (p.1 + a, p.2.1 + b, p.2.2) i =
      ((step p i).1 + a, (step p i).2.1 + b, (step p i).2.2) := by
  fin_cases i <;> simp [step, add_right_comm]

/-- The corner at a translated vertex is the translate of the corner. -/
theorem cornerVisits_shift (S : HalfSpaceLattice) (a b : ℤ) (p : Point) (u w : Fin 3 × Bool) :
    S.cornerVisits (p.1 + a, p.2.1 + b, p.2.2) u w =
      (S.cornerVisits p u w).map fun v => (shiftNode a b v.1, v.2) := by
  unfold cornerVisits
  rw [List.map_map]
  rfl

/-- The loop of a translated square is the translate of the loop. -/
theorem visits_shiftPlaquette (S : HalfSpaceLattice) (a b : ℤ) (P : Plaquette) :
    S.visits (shiftPlaquette a b P) = (S.visits P).map fun v => (shiftNode a b v.1, v.2) := by
  simp only [shiftPlaquette, visits, step_shift, cornerVisits_shift, List.map_append]

/-- A loop visits a node if one of its visits is there. -/
theorem exists_visit_iff (S : HalfSpaceLattice) (P : Plaquette) (x : Node) :
    (∃ i, (visit S P i).node = x) ↔ ∃ v ∈ S.visits P, v.node = x :=
  ⟨fun ⟨i, hi⟩ => ⟨_, List.get_mem _ i, hi⟩, fun ⟨v, hv, hx⟩ => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hv
    exact ⟨i, (congrArg Visit.node hi).trans hx⟩⟩

/-- Nodes are told apart by their points and positions. -/
theorem node_eq_iff {x y : Node} : x = y ↔ x.1 = y.1 ∧ (x.2 : ℕ) = y.2 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  obtain ⟨p, k⟩ := x
  obtain ⟨q, l⟩ := y
  obtain rfl : p = q := h₁
  rw [Fin.ext (show (k : ℕ) = l from h₂)]

/-- Translations are injective on nodes. -/
theorem shiftNode_injective (a b : ℤ) : Function.Injective (shiftNode a b) := fun x y h => by
  obtain ⟨h₁, h₂⟩ := node_eq_iff.1 h
  simp only [shiftNode, Prod.mk.injEq, add_left_inj] at h₁
  exact node_eq_iff.2 ⟨Prod.ext h₁.1 (Prod.ext h₁.2.1 h₁.2.2), h₂⟩

/-- A translated square visits the translates of the nodes that the square visits. -/
theorem exists_visit_shift_iff (S : HalfSpaceLattice) (a b : ℤ) (P : Plaquette) (x : Node) :
    (∃ i, (visit S (shiftPlaquette a b P) i).node = shiftNode a b x) ↔
      ∃ i, (visit S P i).node = x := by
  rw [exists_visit_iff, exists_visit_iff, visits_shiftPlaquette]
  constructor
  · rintro ⟨v, hv, hx⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact ⟨w, hw, shiftNode_injective a b hx⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, List.mem_map_of_mem hw, rfl⟩

/-- **The number of squares that visit a node is unchanged by translation.** -/
theorem ncard_visits_shiftNode (S : HalfSpaceLattice) (a b : ℤ) (x : Node) :
    {P | ∃ i, (visit S P i).node = shiftNode a b x}.ncard =
      {P | ∃ i, (visit S P i).node = x}.ncard := by
  have hinj : Function.Injective (shiftPlaquette a b) := by
    rintro ⟨⟨x, y, z⟩, k⟩ ⟨⟨x', y', z'⟩, k'⟩ h
    simpa [shiftPlaquette] using h
  rw [← Set.ncard_image_of_injective {P | ∃ i, (visit S P i).node = x} hinj]
  refine congrArg _ (Set.ext fun P => ⟨fun h => ?_, ?_⟩)
  · have hP : shiftPlaquette a b (shiftPlaquette (-a) (-b) P) = P := by simp [shiftPlaquette]
    refine ⟨shiftPlaquette (-a) (-b) P, ?_, hP⟩
    rw [← hP] at h
    exact (exists_visit_shift_iff S a b _ x).1 h
  · rintro ⟨Q, hQ, rfl⟩
    exact (exists_visit_shift_iff S a b Q x).2 hQ

/-- A node is visited by finitely many squares. -/
theorem finite_visits (S : HalfSpaceLattice) (x : Node) :
    {P | ∃ i, (visit S P i).node = x}.Finite := by
  obtain ⟨⟨a, b, c⟩, k⟩ := x
  refine (Finset.finite_toSet (Finset.Icc ((a - 1, b - 1, 0) : Point) (a + 1, b + 1, c + 1) ×ˢ
    Finset.univ)).subset fun P ⟨i, hi⟩ => ?_
  obtain ⟨k₁, k₂, k₃⟩ := (visits_near S P).2 _ (List.get_mem (S.visits P) i)
  have h : (S.visits P).get i = visit S P i := rfl
  rw [h, show (visit S P i).1 = _ from hi] at k₁ k₂ k₃
  simp only [abs_le] at k₁ k₂ k₃
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc, Finset.mem_univ,
    and_true, Prod.le_def]
  omega

/-- **The number of squares that visit an end of a straight string does not depend on its length**,
if this is at least three. -/
theorem exists_card_visits_pathFlip : ∃ n : ℕ, ∀ N : ℕ, 3 ≤ N → ∃ Q : Finset Plaquette,
    Q.card = n ∧ ∀ P, P ∈ Q ↔ ∃ i, ¬ IsClosedAt (pathFlip N) (visit exampleLattice P i).node := by
  classical
  let x₁ : Node := ⟨(0, 0, 0), ⟨1, Nat.one_lt_succ_succ 1⟩⟩
  let x₀ : Node := ⟨(0, 0, 0), ⟨0, Nat.succ_pos 2⟩⟩
  refine ⟨{P | ∃ i, (visit exampleLattice P i).node = x₁}.ncard +
    {P | ∃ i, (visit exampleLattice P i).node = x₀}.ncard, fun N hN => ?_⟩
  have hf₁ := finite_visits exampleLattice x₁
  have hf₀ := finite_visits exampleLattice (shiftNode N 0 x₀)
  refine ⟨hf₁.toFinset ∪ hf₀.toFinset, ?_, fun P => ?_⟩
  · rw [Finset.card_union_of_disjoint, ← Set.ncard_eq_toFinset_card _ hf₁,
      ← Set.ncard_eq_toFinset_card _ hf₀, ncard_visits_shiftNode]
    refine Finset.disjoint_left.2 fun P h₁ h₀ => ?_
    obtain ⟨i, hi⟩ := hf₁.mem_toFinset.1 h₁
    obtain ⟨j, hj⟩ := hf₀.mem_toFinset.1 h₀
    have k₁ := ((visits_near exampleLattice P).2 _ (List.get_mem _ i)).1
    have k₂ := ((visits_near exampleLattice P).2 _ (List.get_mem _ j)).1
    rw [show ((exampleLattice.visits P).get i).1 = x₁ from hi] at k₁
    rw [show ((exampleLattice.visits P).get j).1 = shiftNode N 0 x₀ from hj] at k₂
    simp only [x₁, x₀, shiftNode, abs_le] at k₁ k₂
    omega
  · rw [Finset.mem_union, hf₁.mem_toFinset, hf₀.mem_toFinset]
    refine exists_or.symm.trans (exists_congr fun i => ?_)
    rw [isClosedAt_pathFlip (by omega), not_and_or, not_not, not_not, node_eq_iff, node_eq_iff]
    simp [x₁, x₀, shiftNode]

/-! ### The terms after a flip -/

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim (signTheory false)) X →⋆ₐ[ℂ] A} {Λ X : Finset Site}

/-- A flip is the same in every volume that holds its signs. -/
theorem apply_flipOp_eq (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι)
    {f : Edge → ℤˣ} (hf : ∀ y ∉ Λ, IsTrivialAt f y) (h : Λ ⊆ X) :
    ι Λ (flipOp f Λ) = ι X (flipOp f X) := by
  rw [← hι.apply_includeOp h, includeOp_flipOp h fun y hy => hf y hy]

/-- The term of a plaquette vanishes off the configurations admissible at the nodes of its loop. -/
theorem plaquetteTerm_mul_vertexTerm {P : Plaquette} (hP : plaquetteSites exampleLattice P ⊆ Λ)
    (i : Fin (loopLength exampleLattice P)) :
    includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) *
        includeOp ((nodeSites_visit_subset P i).trans hP)
          (vertexTerm exampleLattice (signTheory false) (visit exampleLattice P i).node) =
      includeOp hP (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have hmul : ∀ a b : VolumeOp (localDim (signTheory false)) Λ,
      opMatrix (a * b) = opMatrix a * opMatrix b := map_mul _
  have hx := (nodeSites_visit_subset P i).trans hP
  rw [hmul, Matrix.mul_apply, Finset.sum_eq_single v]
  · by_cases hv : IsAdmissibleAt exampleLattice (signTheory false) v
        (visit exampleLattice P i).node
    · rw [(opMatrix_includeOp_vertexTerm_toric hx v v).1 hv rfl, mul_one]
    · rw [opMatrix_includeOp_plaquetteTerm_toric, if_neg fun h => hv (h i), zero_mul]
  · intro w _ hw
    rw [(opMatrix_includeOp_vertexTerm_toric hx w v).2 fun h => hw h.2, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

open scoped Classical in
/-- **The values of the vertex terms after a flip**: one where the labelling is closed, zero where
it is open. -/
theorem apply_flipOp_vertexTerm_flipOp
    (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω)
    (hA : ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1)
    {f : Edge → ℤˣ} (hf : ∀ y ∉ Λ, IsTrivialAt f y) (x : Node) :
    ω (ι Λ (flipOp f Λ) * ι _ (vertexTerm exampleLattice (signTheory false) x) *
      ι Λ (flipOp f Λ)) = if IsClosedAt f x then 1 else 0 := by
  have hΛ : Λ ⊆ Λ ∪ nodeSites exampleLattice x := Finset.subset_union_left
  have hx : nodeSites exampleLattice x ⊆ Λ ∪ nodeSites exampleLattice x :=
    Finset.subset_union_right
  rw [apply_flipOp_eq hι hf hΛ, ← hι.apply_includeOp hx (vertexTerm _ _ x), ← map_mul, ← map_mul]
  split_ifs with h
  · rw [(commute_flipOp_vertexTerm hx h).eq, mul_assoc, (flipOp_involution f).1, mul_one,
      hι.apply_includeOp]
    exact hA x
  · rw [← (hω.apply_compress ((isStarProjection_vertexTerm _ _ x).map (ι _)) (hA x) _).2,
      ← hι.apply_includeOp hx (vertexTerm _ _ x), ← map_mul, flipOp_vertexTerm_flipOp hx h,
      map_zero, map_zero]

open scoped Classical in
/-- **The values of the plaquette terms after a flip**: one where the labelling is closed at all
nodes of the loop, zero where it is open at one of them. -/
theorem apply_flipOp_plaquetteTerm_flipOp
    (hι : IsQuasiLocalAlgebra (localDim (signTheory false)) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω)
    (hA : ∀ x, ω (ι _ (vertexTerm exampleLattice (signTheory false) x)) = 1)
    (hB : ∀ P, ω (ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P)) = 1)
    {f : Edge → ℤˣ} (hf : ∀ y ∉ Λ, IsTrivialAt f y) (P : Plaquette) :
    ω (ι Λ (flipOp f Λ) *
        ι _ (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) *
      ι Λ (flipOp f Λ)) =
        if ∀ i, IsClosedAt f (visit exampleLattice P i).node then 1 else 0 := by
  have hΛ : Λ ⊆ Λ ∪ plaquetteSites exampleLattice P := Finset.subset_union_left
  have hP : plaquetteSites exampleLattice P ⊆ Λ ∪ plaquetteSites exampleLattice P :=
    Finset.subset_union_right
  rw [apply_flipOp_eq hι hf hΛ, ← hι.apply_includeOp hP (plaquetteTerm _ _ _ P), ← map_mul,
    ← map_mul]
  split_ifs with h
  · rw [(commute_flipOp_plaquetteTerm hP h).eq, mul_assoc, (flipOp_involution f).1, mul_one,
      hι.apply_includeOp]
    exact hB P
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hx := (nodeSites_visit_subset P i).trans hP
    set W := flipOp f (Λ ∪ plaquetteSites exampleLattice P) with hW
    set B := includeOp hP
      (plaquetteTerm exampleLattice (signTheory false) (signBraiding false) P) with hB'
    set V := includeOp hx
      (vertexTerm exampleLattice (signTheory false) (visit exampleLattice P i).node) with hV
    have hBV : B * V = B := plaquetteTerm_mul_vertexTerm hP i
    have hWW : W * W = 1 := (flipOp_involution f).1
    have h0 : W * V * W * V = 0 := flipOp_vertexTerm_flipOp hx hi
    rw [← (hω.apply_compress ((isStarProjection_vertexTerm _ _ _).map (ι _))
        (hA (visit exampleLattice P i).node) _).2, ← hι.apply_includeOp hx (vertexTerm _ _ _),
      ← map_mul, ← hV, ← hBV]
    have : W * (B * V) * W * V = W * B * W * (W * V * W * V) := by
      simp only [mul_assoc]
      rw [← mul_assoc W W, hWW, one_mul]
    rw [this, h0, mul_zero, map_zero, map_zero]

end FurtherTheory.WalkerWang
