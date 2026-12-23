import Canon.Lemmas.PDG.Morita.DualPair
import Canon.Published3.PDG.DualPair

/-!
# Dual bases of dual p-complexes

Dual p-complexes have dual bases of homogeneous vectors
(`Published3.PDG.DualPair.exists_dualBases`), and dual bases give a duality.
-/

noncomputable section

open Module

namespace Published3.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} {P Q : PDG.Mod (ground k p δ)}

namespace DualPair

/-- A vector of `Q` that is orthogonal to all pieces of `P` but that of degree `-n` has degree
`n`. -/
theorem mem_grading (D : DualPair P Q) {n : ℤ} {y : Q.carrier}
    (h : ∀ i, i + n ≠ 0 → ∀ x ∈ P.grading i, D.pairing x y = 0) : y ∈ Q.grading n := by
  classical
  have := D.isPerfPair
  let : DirectSum.Decomposition Q.grading := Q.isInternal.chooseDecomposition
  suffices hy : y = (DirectSum.decompose Q.grading y n : Q.carrier) by
    rw [hy]
    exact SetLike.coe_mem _
  refine (LinearMap.IsPerfPair.bijective_right D.pairing).1 (LinearMap.ext fun x => ?_)
  have hx : x ∈ ⨆ i, P.grading i := P.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  refine Submodule.iSup_induction (motive := fun x => D.pairing x y = D.pairing x _) _ hx
    (fun i x hx => ?_) (by simp) fun x x' hx hx' => by simpa using congrArg₂ (· + ·) hx hx'
  by_cases hi : i + n = 0
  · conv_lhs => rw [← DirectSum.sum_support_decompose Q.grading y]
    rw [map_sum]
    refine Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_
    · exact D.pairing_degree i m (by omega) x hx _ (SetLike.coe_mem _)
    · rw [DFinsupp.notMem_support_iff.1 hn]
      exact map_zero _
  · rw [h i hi x hx, D.pairing_degree i n hi x hx _ (SetLike.coe_mem _)]

/-- Dual p-complexes have dual bases of homogeneous vectors. -/
theorem exists_dualBases (D : DualPair P Q) :
    ∃ D' : PDG.Mod.DualPair P Q, D'.pairing = D.pairing := by
  classical
  have := D.isPerfPair
  have : IsReflexive k P.carrier := .of_isPerfPair D.pairing
  let : DirectSum.Decomposition P.grading := P.isInternal.chooseDecomposition
  obtain ⟨b, deg, hb⟩ := PComplex.exists_homogeneous_basis P.grading
  let c (i : Fin (finrank k P.carrier)) : Q.carrier := D.pairing.flip.toPerfPair.symm (b.coord i)
  have hc (x : P.carrier) (i) : D.pairing x (c i) = b.coord i x :=
    D.pairing.apply_toPerfPair_flip (b.coord i) x
  refine ⟨{ ι := Fin (finrank k P.carrier)
            left := b
            right := c
            deg := deg
            pairing := D.pairing
            left_mem := hb
            right_mem := fun i => D.mem_grading fun j hj x hx => ?_
            sum_left := fun x => ?_
            sum_right := fun y => ?_
            pairing_d := fun x y => by rw [D.pairing_d, neg_add_cancel]
            pairing_degree := D.pairing_degree }, rfl⟩
  · rw [hc]
    rw [PComplex.piece_eq_span b deg hb j] at hx
    refine (Submodule.span_le (p := LinearMap.ker (b.coord i))).2 ?_ hx
    rintro _ ⟨l, hl, rfl⟩
    have hli : l ≠ i := by
      rintro rfl
      exact hj (by rw [← (show deg l = j from hl), add_neg_cancel])
    simp [hli]
  · simp only [hc]
    exact b.sum_repr x
  · refine (LinearMap.IsPerfPair.bijective_right D.pairing).1 (LinearMap.ext fun x => ?_)
    show D.pairing x _ = D.pairing x y
    have h := congrArg (fun x => D.pairing x y) (b.sum_repr x)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
    rw [← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, hc, smul_eq_mul, smul_eq_mul, mul_comm, Basis.coord_apply]

end DualPair

end Published3.PDG
