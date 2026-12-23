import Canon.Lemmas.FurtherNotions.SingularManifold.Coords

/-!
# Coordinates of the point beneath

Near a deeper stratum the coordinates of that stratum are those of the point beneath.
-/

open Bundle HigherBord Set Function Real

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- Every coordinate from `k` on is in a block. -/
theorem exists_isBlock {k q : ℕ} (h : k ≤ q) : ∃ c, IsBlock k c q := by
  obtain ⟨c, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd (n := q - k + 1) (by omega)
  obtain ⟨t, rfl⟩ := hm
  exact ⟨c, t, by omega⟩

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem) {i i' : Fin k} {j : Fin (k + 1)}

/-- The point of a deeper stratum beneath the point beneath is the point beneath. -/
theorem foot_foot (h : (j : ℕ) ≤ i') (hi : i' < i) (hne : Nonempty (S.Stratum i.succ))
    (hne' : Nonempty (S.Stratum i'.succ)) {y : S.Stratum j} (hy : C.height i j y < 4 * C.a)
    (hy' : C.height i' j y < 4 * C.a) :
    C.foot i i'.succ hne (C.foot i' j hne' y) = C.foot i j hne y := by
  have h' : (j : ℕ) ≤ i := h.trans hi.le
  obtain ⟨x, hx, e⟩ := C.exists_cone i j h' y hy
  obtain ⟨h2, h3⟩ := C.height_link i i' j h hi x hx _ (C.height_pos i j y) hy y e
  have h4 : x.1.1 (radialCoord i i') < 4 * C.a := by
    rw [h2] at hy'
    exact (min_lt_iff.1 hy').resolve_right (lt_irrefl _)
  obtain ⟨h5, h6⟩ := (h3 h4).2 hne'
  rw [(C.apply_cone i j h' hne x hx _ (C.height_pos i j y) hy y e).2.1,
    (C.apply_cone i i'.succ hi hne _ (indicator_mem_openLinkPoints
      (j' := linkIdx (i := i) (j := i'.succ) hi) (Fin.le_def.2 (h.trans (Nat.le_succ _))) hx h5) _
      (C.height_pos i j y) hy _ h6).2.1]

variable {C} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ} (B : C.IsBody r β)

include B

/-- The coordinates in the blocks of codimensions greater than `k` vanish. -/
theorem IsBody.profile_eq_zero_of_lt {q c : ℕ} (h : IsBlock k c q) (hc : k < c) (y : S.Stratum j) :
    C.profile β j y q = 0 := by
  rw [profile, Pi.add_apply, B.eq_zero fun h' => by have := h.unique h'; omega, zero_add,
    Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [Pi.add_apply, B.part_eq_zero fun h' => by have := h.unique h'; omega, add_zero,
      Pi.single_eq_of_ne (h.ne_radialCoord i)]
  · rfl

/-- **The point beneath in coordinates.**  Near a deeper stratum the coordinates of that stratum are
those of the point beneath. -/
theorem IsBody.profile_foot (h : (j : ℕ) ≤ i) (hne : Nonempty (S.Stratum i.succ)) {y : S.Stratum j}
    (hy : C.height i j y ≤ C.a) {q : ℕ} (hq : q ∈ stratumCoords k ((i : ℕ) + 1)) :
    C.profile β j y q = C.profile β i.succ (C.foot i j hne y) q := by
  have ha := C.pos
  have hy4 : C.height i j y < 4 * C.a := by linarith
  rcases lt_or_ge q k with hk | hk
  · obtain ⟨i', rfl⟩ : ∃ i' : Fin k, q = radialCoord k i' :=
      ⟨⟨k - 1 - q, by omega⟩, by simp only [radialCoord]; omega⟩
    have hi : i < i' := (ConeSpace.radialCoord_mem_stratumCoords_iff i' _).1 hq
    rw [B.profile_radial (h.trans hi.le), B.profile_radial (j := i.succ) hi,
      C.height_foot i' i j h hi hne y hy4]
  · obtain ⟨c, hc⟩ := exists_isBlock hk
    have hic : (i : ℕ) + 1 ≤ c := hc.mem_stratumCoords_iff.1 hq
    rcases lt_or_ge k c with hck | hck
    · rw [B.profile_eq_zero_of_lt hc hck, B.profile_eq_zero_of_lt hc hck]
    · rcases hic.eq_or_lt with rfl | hic
      · rw [B.profile_block h hc, B.profile_self (j := i.succ) hc, part, dif_pos hne,
          cutOff_of_le ha hy, one_smul]
      · obtain ⟨i', rfl⟩ : ∃ i' : Fin k, c = (i' : ℕ) + 1 :=
          ⟨⟨c - 1, by omega⟩, by simp only; omega⟩
        have hi : i < i' := Fin.lt_def.2 (by omega)
        rw [B.profile_block (h.trans hi.le) hc, B.profile_block (j := i.succ) hi hc]
        unfold part
        split_ifs with hne'
        · rw [C.height_foot i' i j h hi hne y hy4]
          rcases lt_or_ge (C.height i' j y) (2 * C.a) with h2 | h2
          · rw [C.foot_foot h hi hne' hne (by linarith) hy4]
          · rw [cutOff_of_two_mul_le ha h2, zero_smul, zero_smul]
        · rfl

end ConeMaps.CollarSystem

end CobordismSingularities
