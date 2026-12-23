import Canon.Published2.CurveMap

/-!
# The boundary of a 2-chain at a crossing

At the crossing of two circles there are four corners.  The boundary of a 2-chain, as far as it runs
along the circle of the first family, ends there with a coefficient that is the alternating sum of
the coefficients of these corners.

## Main results

* `Published2.CurveMap.vert_eq_iff_four`: the four darts at a crossing.
* `Published2.CurveMap.firstBoundary_vert`: the alternating sum.
* `Published2.CurveMap.isBalancedAt_vert`: balanced crossings.
-/

namespace Published2.CurveMap

variable {D V E F : Type*} [Finite D] (M : CurveMap D V E F)

/-- The four darts at a vertex. -/
theorem vert_eq_iff_four (d d' : D) : M.vert d' = M.vert d ↔
    d' = d ∨ d' = M.rot d ∨ d' = M.rot (M.rot d) ∨ d' = M.rot (M.rot (M.rot d)) := by
  rw [eq_comm, M.vert_eq_iff]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have h4 : M.rot ^ 4 = 1 := by
      ext x
      exact M.rot_four x
    have h : M.rot ^ n = M.rot ^ (n % 4) := pow_eq_pow_mod n h4
    have : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [h]
    obtain h | h | h | h := this <;> simp [h, pow_succ]
  · rintro (rfl | rfl | rfl | rfl)
    · exact .refl _ _
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp [zpow_ofNat, pow_succ]⟩
    · exact ⟨3, by simp [zpow_ofNat, pow_succ]⟩

/-- The dart before `d` is the third one after it. -/
theorem rot_symm_apply (d : D) : M.rot.symm d = M.rot (M.rot (M.rot d)) := by
  rw [Equiv.symm_apply_eq, M.rot_four]

/-- At a crossing with the dart `d` of the first family the boundary of the 2-chain ends as often as
the alternating sum of the coefficients of the corners says. -/
theorem firstBoundary_vert (f : D → ℤ) {d : D} (hd : M.edge d ∈ M.first) :
    M.firstBoundary f (M.vert d) =
      f (M.rot d) + f (M.rot (M.rot (M.rot d))) - f d - f (M.rot (M.rot d)) := by
  classical
  have h : {d' | M.vert d' = M.vert d ∧ M.edge d' ∈ M.first} =
      ↑({d, M.rot (M.rot d)} : Finset D) := by
    ext d'
    rw [Set.mem_ofPred_eq, vert_eq_iff_four, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h⟩
      · exact .inl rfl
      · exact absurd hd ((M.edge_rot_mem_iff d).1 h)
      · exact .inr rfl
      · rw [M.edge_rot_mem_iff, M.edge_rot_mem_iff, M.edge_rot_mem_iff, not_not] at h
        exact absurd hd h
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, hd⟩
      · exact ⟨.inr (.inr (.inl rfl)), by rwa [M.edge_rot_mem_iff, M.edge_rot_mem_iff, not_not]⟩
  refine (finsum_mem_congr h fun _ _ => rfl).trans ?_
  rw [finsum_mem_coe_finset, Finset.sum_pair (M.rot_two_ne d).symm, rot_symm_apply, rot_symm_apply,
    M.rot_four]
  ring

/-- A crossing is balanced when the sums over the two pairs of opposite corners are equal. -/
theorem isBalancedAt_vert (f : D → ℤ) (d : D) : M.IsBalancedAt f (M.vert d) ↔
    f d + f (M.rot (M.rot d)) = f (M.rot d) + f (M.rot (M.rot (M.rot d))) := by
  rw [IsBalancedAt]
  by_cases hd : M.edge d ∈ M.first
  · rw [firstBoundary_vert M f hd]
    omega
  · have h := (M.vert_eq_iff_four d (M.rot d)).2 (.inr (.inl rfl))
    rw [← h, firstBoundary_vert M f ((M.edge_rot_mem_iff d).2 hd), M.rot_four]
    omega

end Published2.CurveMap
