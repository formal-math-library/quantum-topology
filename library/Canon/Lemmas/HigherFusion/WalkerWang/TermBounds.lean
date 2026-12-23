/-
Bounds on the terms of the half space and on how many of them are near a node.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.SpoiledState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm

/-!
# The terms near a node

The entries of every plaquette term are at most one in modulus and its sites are boundedly many,
so its norm is bounded independently of the plaquette. Only boundedly many terms share a site
with a given node.

## Main results

* `HigherFusion.WalkerWang.exists_norm_plaquetteTerm_le`: one bound for all plaquettes.
* `HigherFusion.WalkerWang.exists_nearby_terms`: boundedly many terms near a node.
-/

open Quantum.Lattice LatticeConjectures

namespace HigherFusion.WalkerWang

/-- An element whose square `e* e` is a projection has norm at most one. -/
theorem norm_le_one_of_isStarProjection {A : Type*} [NonUnitalCStarAlgebra A] {e : A}
    (h : IsStarProjection (star e * e)) : ‖e‖ ≤ 1 := by
  have h' := h.norm_le
  rw [CStarRing.norm_star_mul_self] at h'
  nlinarith [norm_nonneg e]

/-- A single-entry operator has norm at most one. -/
theorem norm_matrixUnit_le {V : Type*} [DecidableEq V] {d : V → ℕ} {X : Finset V}
    (u v : ∀ x : X, Fin (d x)) : ‖matrixUnit X u v‖ ≤ 1 := by
  refine norm_le_one_of_isStarProjection ?_
  rw [star_matrixUnit, matrixUnit_mul, if_pos rfl]
  exact ⟨by rw [IsIdempotentElem, matrixUnit_mul, if_pos rfl], star_matrixUnit _ _⟩

/-- An operator of a volume is bounded by the moduli of its entries. -/
theorem norm_le_sum_entries {V : Type*} [DecidableEq V] {d : V → ℕ} {X : Finset V}
    (a : VolumeOp d X) : ‖a‖ ≤ ∑ u, ∑ v, ‖opMatrix a u v‖ := by
  conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_matrixUnit_le u v)

variable (S : HalfSpaceLattice)

/-- A loop has at most sixteen visits, and the nodes of its visits belong to the corners of its
plaquette. -/
theorem visits_near (P : Plaquette) :
    (S.visits P).length ≤ 16 ∧ ∀ v ∈ S.visits P,
      |v.1.1.1 - P.1.1| ≤ 1 ∧ |v.1.1.2.1 - P.1.2.1| ≤ 1 ∧ |(v.1.1.2.2 : ℤ) - P.1.2.2| ≤ 1 := by
  have hlen : ∀ p u w, (S.cornerVisits p u w).length ≤ 4 := fun p u w => by
    simp only [HalfSpaceLattice.cornerVisits, List.length_map, List.length_range]
    have h₁ := (S.nodeOf p u).isLt
    have h₂ := (S.nodeOf p w).isLt
    have h₃ : nodeCount p ≤ 4 := by unfold nodeCount; split_ifs <;> omega
    omega
  have hmem : ∀ p u w, ∀ v ∈ S.cornerVisits p u w, v.1.1 = p := fun p u w v hv => by
    simp only [HalfSpaceLattice.cornerVisits, List.mem_map] at hv
    obtain ⟨t, -, rfl⟩ := hv
    rfl
  obtain ⟨⟨a, b, c⟩, i⟩ := P
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [HalfSpaceLattice.visits, List.length_append]
    exact le_trans (add_le_add (add_le_add (add_le_add (hlen _ _ _) (hlen _ _ _)) (hlen _ _ _))
      (hlen _ _ _)) le_rfl
  · simp only [HalfSpaceLattice.visits, List.mem_append] at hv
    rcases hv with ((hv | hv) | hv) | hv <;> rw [hmem _ _ _ v hv] <;>
      fin_cases i <;> simp [HalfSpaceLattice.step]

/-- The sites of a plaquette are based within two steps of its least corner. -/
theorem sitePoint_plaquetteSites (P : Plaquette) {s : Site} (hs : s ∈ plaquetteSites S P) :
    |(sitePoint s).1 - P.1.1| ≤ 2 ∧ |(sitePoint s).2.1 - P.1.2.1| ≤ 2 ∧
      |((sitePoint s).2.2 : ℤ) - P.1.2.2| ≤ 2 := by
  obtain ⟨i, -, hs⟩ := Finset.mem_biUnion.1 hs
  obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S _ hs
  obtain ⟨k₁, k₂, k₃⟩ := (visits_near S P).2 _ (List.get_mem (S.visits P) i)
  simp only [visit, Visit.node, abs_le] at h₁ h₂ h₃ k₁ k₂ k₃ ⊢
  omega

/-- Boundedly many nodes and plaquettes share a site with the node `x`. -/
theorem exists_nearby_terms (x : Node) :
    ∃ (N : Finset Node) (Q : Finset Plaquette), N.card ≤ 500 ∧ Q.card ≤ 1029 ∧
      (∀ y ∉ N, Disjoint (nodeSites S x) (nodeSites S y)) ∧
      ∀ P ∉ Q, Disjoint (nodeSites S x) (plaquetteSites S P) := by
  obtain ⟨⟨a, b, c⟩, k⟩ := x
  refine ⟨(Finset.Icc ((a - 2, b - 2, c - 2) : Point) (a + 2, b + 2, c + 2)).sigma
      fun _ => Finset.univ,
    Finset.Icc ((a - 3, b - 3, c - 3) : Point) (a + 3, b + 3, c + 3) ×ˢ Finset.univ,
    ?_, ?_, fun y hy => ?_, fun P hP => ?_⟩
  · rw [Finset.card_sigma]
    refine (Finset.sum_le_card_nsmul _ _ 4 fun p _ => ?_).trans ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      unfold nodeCount
      split_ifs <;> omega
    · simp only [Finset.card_Icc_prod, Int.card_Icc, Nat.card_Icc, smul_eq_mul]
      have h₁ : (a + 2 + 1 - (a - 2)).toNat = 5 := by omega
      have h₂ : (b + 2 + 1 - (b - 2)).toNat = 5 := by omega
      rw [h₁, h₂]
      omega
  · simp only [Finset.card_product, Finset.card_Icc_prod, Int.card_Icc, Nat.card_Icc,
      Finset.card_univ, Fintype.card_fin]
    have h₁ : (a + 3 + 1 - (a - 3)).toNat = 7 := by omega
    have h₂ : (b + 3 + 1 - (b - 3)).toNat = 7 := by omega
    rw [h₁, h₂]
    omega
  · refine Finset.disjoint_left.2 fun s hs hs' => hy ?_
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S _ hs
    obtain ⟨k₁, k₂, k₃⟩ := sitePoint_nodeSites S _ hs'
    simp only [abs_le] at h₁ h₂ h₃ k₁ k₂ k₃
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_Icc, Prod.le_def]
    omega
  · refine Finset.disjoint_left.2 fun s hs hs' => hP ?_
    obtain ⟨h₁, h₂, h₃⟩ := sitePoint_nodeSites S _ hs
    obtain ⟨k₁, k₂, k₃⟩ := sitePoint_plaquetteSites S P hs'
    simp only [abs_le] at h₁ h₂ h₃ k₁ k₂ k₃
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_Icc, Prod.le_def]
    omega

variable {M : Type} [Fintype M] [DecidableEq M] (T : FusionTheory M) (B : T.Braiding)

/-- **One bound for the norms of all plaquette terms.** -/
theorem exists_norm_plaquetteTerm_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ P, ‖plaquetteTerm S T B P‖ ≤ C := by
  classical
  let m := Fintype.card M + Fintype.card (Σ a b c, T.V a b c)
  have hm : ∀ s, localDim T s ≤ m := fun s => by
    cases s with
    | inl e => exact Nat.le_add_right _ _
    | inr x => exact Nat.le_add_left _ _
  have hm1 : 1 ≤ m := (one_le_localDim T (Sum.inl (Sum.inl ((0, 0, 0), 0)))).trans (hm _)
  obtain ⟨N, hN⟩ : ∃ N, N = 16 * 9 := ⟨_, rfl⟩
  refine ⟨((m ^ N * m ^ N : ℕ) : ℝ), Nat.cast_nonneg _, fun P => ?_⟩
  have hentry : ∀ u v, ‖opMatrix (plaquetteTerm S T B P) u v‖ ≤ 1 := fun u v => by
    rw [opMatrix, plaquetteTerm, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
    split_ifs with h
    · set op := (plaquetteLoop S P).plaquetteOp T (mirrorBraiding B) (patchBranching S P) ()
      set a := patchConfig S T P u
      set b := patchConfig S T P v
      have he : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm op a b =
          op (EuclideanSpace.single b 1) a := by
        conv_rhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply op]
        rw [Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single, Matrix.mulVec_single_one]
        rfl
      rw [he]
      refine (PiLp.norm_apply_le _ _).trans
        ((PlaquetteCurves.norm_plaquetteOp_apply_le (plaquetteLoop S P) (mirrorBraiding B)
          (patchBranching S P) () _).trans ?_)
      simp
    · simp
  refine (norm_le_sum_entries _).trans ?_
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry u v).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ← Nat.cast_mul]
  have hcard : Fintype.card (∀ s : plaquetteSites S P, Fin (localDim T s)) ≤ m ^ N := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    refine (Finset.prod_le_pow_card Finset.univ (fun s : plaquetteSites S P => localDim T s.1) m
      fun s _ => hm s.1).trans ?_
    refine Nat.pow_le_pow_right hm1 ?_
    rw [hN, Finset.card_univ, Fintype.card_coe, plaquetteSites]
    refine (Finset.card_biUnion_le_card_mul _ _ 9 fun i _ => ?_).trans ?_
    · rw [nodeSites]
      refine (Finset.card_insert_le _ _).trans ?_
      have h : ((S.ends (visit S P i).node).image fun e =>
          (Sum.inl (endEdge (visit S P i).node e) : Site)).card ≤ Fintype.card End :=
        Finset.card_image_le.trans (Finset.card_le_univ _)
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
      omega
    · rw [Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right 9 (visits_near S P).1
  exact_mod_cast Nat.mul_le_mul hcard hcard

end HigherFusion.WalkerWang
