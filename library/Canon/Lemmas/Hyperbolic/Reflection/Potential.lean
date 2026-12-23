/-
Potentials of cocycles on the Cayley graph of a right-angled reflection group.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Group

/-!
# Potentials on a reflection group

A labelling of the steps `u → s u` of a right-angled reflection group, for `s` a reflection of
the family, is a coboundary as soon as going back undoes a step and two commuting steps commute:
an element is nearer to the chamber after the reflection in any plane separating its translate of
the base point from it, and two such planes are orthogonal.

## Main results

* `Hyperbolic.RightAngledWalls.exists_potential`: the potential.
-/

open Set

noncomputable section

namespace Hyperbolic

namespace RightAngledWalls

variable {ι : Type*} (P : RightAngledWalls ι)

/-- The least length of a word for an element of the group (zero outside the group). -/
def wordLength (u : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ℕ :=
  sInf {n | RightAngledChamber.HasWord (fun i => (P.wall i).refl) u n}

/-- A plane with the translate of the base point on its negative side shortens the element. -/
theorem wordLength_refl_mul {u : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hu : u ∈ P.group) {k : ι}
    (hk : (P.wall k).value (u P.base) < 0) :
    P.wordLength u = P.wordLength ((P.wall k).refl * u) + 1 := by
  have hmin : RightAngledChamber.HasWord (fun i => (P.wall i).refl) u (P.wordLength u) :=
    Nat.sInf_mem (P.isFamily_open.exists_hasWord hu)
  have hsu : (P.wall k).refl * u ∈ P.group :=
    mul_mem (Subgroup.subset_closure (mem_range_self k)) hu
  rcases P.isFamily_open.smul_mem_or _ u hmin k with h | ⟨hl, hpos, -⟩
  · exact absurd (h _ P.value_base_pos : 0 < (P.wall k).value (u P.base)) hk.not_gt
  have h1 : P.wordLength ((P.wall k).refl * u) ≤ P.wordLength u - 1 := Nat.sInf_le hl
  have h2 : P.wordLength u ≤ P.wordLength ((P.wall k).refl * u) + 1 := by
    have := RightAngledChamber.HasWord.cons k (Nat.sInf_mem (P.isFamily_open.exists_hasWord hsu))
    rw [← mul_assoc, Wall.refl_mul_refl, one_mul] at this
    exact Nat.sInf_le this
  omega

/-- The translate of the base point is on a side of every plane. -/
theorem value_apply_base_ne_zero {u : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hu : u ∈ P.group)
    (k : ι) : (P.wall k).value (u P.base) ≠ 0 := by
  obtain ⟨n, hn⟩ := P.isFamily_open.exists_hasWord hu
  rcases P.isFamily_open.smul_mem_or n u hn k with h | ⟨-, -, h⟩
  · exact (h _ P.value_base_pos : 0 < (P.wall k).value (u P.base)).ne'
  · have h : 0 < (P.wall k).value ((P.wall k).refl (u P.base)) := h _ P.value_base_pos
    rw [Wall.value_refl_self] at h
    linarith

/-- **Potentials.** A labelling of the steps of the group that is undone by stepping back and
commutes on orthogonal planes is a coboundary. -/
theorem exists_potential {H : Type*} [Group H]
    (δ : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → ι → H)
    (hinv : ∀ u ∈ P.group, ∀ k, δ u k * δ ((P.wall k).refl * u) k = 1)
    (hcomm : ∀ u ∈ P.group, ∀ k l, (P.wall k).inner (P.wall l) = 0 →
      δ u k * δ ((P.wall k).refl * u) l = δ u l * δ ((P.wall l).refl * u) k) :
    ∃ F : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → H,
      ∀ u ∈ P.group, ∀ k, δ u k = (F u)⁻¹ * F ((P.wall k).refl * u) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨fun _ => 1, fun u _ k => isEmptyElim k⟩
  classical
  let down : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → ι := fun u =>
    Classical.epsilon fun k => (P.wall k).value (u P.base) < 0
  let Fn : ℕ → (UpperHalfSpace ≃ᵢ UpperHalfSpace) → H := fun n =>
    Nat.rec (motive := fun _ => (UpperHalfSpace ≃ᵢ UpperHalfSpace) → H) (fun _ => 1)
      (fun _ ih u => ih ((P.wall (down u)).refl * u) * (δ u (down u))⁻¹) n
  let F : (UpperHalfSpace ≃ᵢ UpperHalfSpace) → H := fun u => Fn (P.wordLength u) u
  have hstep : ∀ u ∈ P.group, ∀ n, P.wordLength u = n →
      ∀ k, (P.wall k).value (u P.base) < 0 → δ u k = (F u)⁻¹ * F ((P.wall k).refl * u) := by
    intro u hu n
    induction n using Nat.strong_induction_on generalizing u with
    | h n ih =>
      intro hn k hk
      set j := down u
      have hj : (P.wall j).value (u P.base) < 0 := Classical.epsilon_spec
        (p := fun k => (P.wall k).value (u P.base) < 0) ⟨k, hk⟩
      have hFu : F u = F ((P.wall j).refl * u) * (δ u j)⁻¹ := by
        show Fn (P.wordLength u) u = _
        rw [P.wordLength_refl_mul hu hj]
      have hfirst : δ u j = (F u)⁻¹ * F ((P.wall j).refl * u) := by
        rw [hFu, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rcases eq_or_ne k j with rfl | hne
      · exact hfirst
      have horth : (P.wall k).inner (P.wall j) = 0 :=
        (P.inner_eq_zero_or_le k j hne).resolve_right fun h => by
          linarith [P.value_add_pos h (u P.base)]
      have hsk : (P.wall k).refl * u ∈ P.group :=
        mul_mem (Subgroup.subset_closure (mem_range_self k)) hu
      have hsj : (P.wall j).refl * u ∈ P.group :=
        mul_mem (Subgroup.subset_closure (mem_range_self j)) hu
      have hjk : (P.wall j).value (((P.wall k).refl * u) P.base) < 0 := by
        rw [IsometryEquiv.mul_apply, Wall.value_refl, horth]
        linarith
      have hkj : (P.wall k).value (((P.wall j).refl * u) P.base) < 0 := by
        rw [IsometryEquiv.mul_apply, Wall.value_refl, Wall.inner_comm, horth]
        linarith
      have h1 := ih _ (by have := P.wordLength_refl_mul hu hk; omega) _ hsk rfl j hjk
      have h2 := ih _ (by have := P.wordLength_refl_mul hu hj; omega) _ hsj rfl k hkj
      rw [← mul_assoc] at h1 h2
      rw [Wall.refl_comm horth] at h2
      have h3 := hcomm u hu k j horth
      rw [h1, h2, hfirst] at h3
      calc δ u k = (F u)⁻¹ * F ((P.wall j).refl * u) * ((F ((P.wall j).refl * u))⁻¹ *
            F ((P.wall j).refl * (P.wall k).refl * u)) *
            ((F ((P.wall k).refl * u))⁻¹ * F ((P.wall j).refl * (P.wall k).refl * u))⁻¹ := by
            rw [← h3]; group
        _ = (F u)⁻¹ * F ((P.wall k).refl * u) := by group
  refine ⟨F, fun u hu k => ?_⟩
  rcases (P.value_apply_base_ne_zero hu k).lt_or_gt with hk | hk
  · exact hstep u hu _ rfl k hk
  have hsu : (P.wall k).refl * u ∈ P.group :=
    mul_mem (Subgroup.subset_closure (mem_range_self k)) hu
  have h := hstep _ hsu _ rfl k (by
    rw [IsometryEquiv.mul_apply, Wall.value_refl_self]; linarith)
  rw [← mul_assoc, Wall.refl_mul_refl, one_mul] at h
  rw [eq_inv_of_mul_eq_one_left (hinv u hu k), h, mul_inv_rev, inv_inv]

end RightAngledWalls

end Hyperbolic
