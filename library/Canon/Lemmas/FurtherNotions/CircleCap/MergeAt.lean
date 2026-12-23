/-
The merge at the edge of a pairing is a linear map on chains.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationPeel
import Canon.Lemmas.FurtherNotions.CircleCap.Lift
import Canon.Lemmas.FurtherNotions.CircleCap.ListPairing
import Canon.Lemmas.FurtherNotions.CircleCap.Merge

/-!
# Merging two discs at the edge of a pairing

## Main definitions

* `FurtherNotions.CircleCap.mergeAt`: the merge, `0` if there is no such edge.

## Main results

* `FurtherNotions.CircleCap.IsPairing.exists_mergeMap`: the linear map.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Signs act on chains as units. -/
theorem chains_unit_smul (u : ℤˣ) (x : SurfaceChains K d α β) : ((u : ℤ) : K) • x = u • x :=
  Int.cast_smul_eq_zsmul K (u : ℤ) x

/-- The chain of a list has the signs of changes of representative. -/
theorem isKoszul_chainClass (n : ℕ) : IsKoszul d n (chainClass K d (α := α) (β := β)) where
  exchange pre post x y _ :=
    (chainClass_exchange pre post x y).trans (chains_unit_smul _ _)
  rotate pre post q t _ := (chainClass_rotate pre post q t).trans (chains_unit_smul _ _)
  reverse pre post a b _ := (chainClass_reverse pre post a b).trans (chains_unit_smul _ _)

/-- The next slot after renaming. -/
theorem next_map (l : CellList α β) (f : Perm ℕ) (a : ℕ) :
    CellList.next (l.map (mapSlots f)) (f a) = f (l.next a) := by
  have := prod_formPerm_map_apply f.injective (l.map fun x => x.word.map Prod.fst) a
  rw [CellList.next_eq, CellList.next_eq, ← this]
  congr 3
  simp [word_mapSlots, Function.comp_def]

/-- The opposite slot after renaming. -/
theorem opposite_map (l : CellList α β) (f : Perm ℕ) (a : ℕ) :
    CellList.opposite (l.map (mapSlots f)) (f a) = f (l.opposite a) := by
  have := prod_formPerm_map_apply f.injective (l.map ends) a
  rw [CellList.opposite_eq, CellList.opposite_eq, ← this]
  congr 3
  simp [ends_mapSlots, Function.comp_def]

variable {S : Type*} {M : CellList α β → S → Prop} {E : CellList α β → S → ℕ → Prop}

open Classical in
variable (K d M E) in
/-- Merge the two discs at the edge of the pairing. -/
def mergeAt (l : CellList α β) : SurfaceChains K d α β :=
  if h : ∃ r s, M l s ∧ E l s r then
    merge d h.choose (l.opposite h.choose) (chainClass K d) l
  else 0

namespace IsPairing

variable [SMul (Perm ℕ) S] {V : CellList α β → S → ℕ → ℕ → Prop} {W : Type*} [LT W]
  {rank : CellList α β → S → W} (h : IsPairing K d M E V rank) {l l' : CellList α β} {s : S} {r : ℕ}

include h

/-- The value at a surface with the edge of the pairing. -/
theorem mergeAt_eq (hl : M l s) (hr : E l s r) :
    mergeAt K d M E l = merge d r (l.opposite r) (chainClass K d) l := by
  have h' : ∃ r s, M l s ∧ E l s r := ⟨r, s, hl, hr⟩
  obtain ⟨s', hl', hr'⟩ := h'.choose_spec
  obtain rfl := h.marking_unique hl hl'
  rw [mergeAt, dif_pos h', h.edge_unique hl hr hr']

/-- The value at a surface without the edge of the pairing. -/
theorem mergeAt_eq_zero (hl : M l s) (hr : ∀ r, ¬ E l s r) : mergeAt K d M E l = 0 := by
  refine dif_neg fun ⟨r, s', hl', hr'⟩ => hr r ?_
  rwa [h.marking_unique hl hl']

/-- The two discs at the edge of the pairing in front. -/
theorem exists_isSame (hβ : β.numClosed = 0) (hl : M l s) (hr : E l s r) :
    ∃ lr lq x x' y y' A B, ∃ R : CellList α β,
      IsSame K d l (joined r (l.opposite r) lr lq (x :: x' :: A) (y :: y' :: B) R) :=
  exists_isSame_edge (h.isNodal hl) (h.isStable hl) hβ (h.not_sameCycle hl hr)

/-- The value changes by the sign of a change of representative. -/
theorem mergeAt_eq_smul (hβ : β.numClosed = 0) (h₁ : l.IsNodal → IsSame K d l l')
    (h₂ : l'.IsNodal → IsSame K d l' l) {u : ℤˣ} (hu : 3 ≤ l.length → ∀ r q,
      merge d r q (chainClass K d) l = u • merge d r q (chainClass K d) l') :
    mergeAt K d M E l = u • mergeAt K d M E l' := by
  by_cases hc : ∃ r s, M l s ∧ E l s r
  · obtain ⟨r, s, hl, hr⟩ := hc
    have h₃ := h₁ (h.isNodal hl)
    obtain ⟨_, _, _, _, _, _, _, _, R, h₄⟩ := h.exists_isSame hβ hl hr
    rw [h.mergeAt_eq hl hr, h.mergeAt_eq (h.of_isSame h₃ hl) (h.edge_of_isSame h₃ hl hr),
      h₃.opposite_eq]
    exact hu (by rw [← h₄.length_eq]; simp) r _
  · rw [mergeAt, mergeAt, dif_neg hc, dif_neg, smul_zero]
    rintro ⟨r, s, hl, hr⟩
    have h₃ := h₂ (h.isNodal hl)
    exact hc ⟨r, s, h.of_isSame h₃ hl, h.edge_of_isSame h₃ hl hr⟩

/-- **The merge at the edge of the pairing** has the signs of changes of representative. -/
theorem isKoszul_mergeAt (hβ : β.numClosed = 0) (n : ℕ) : IsKoszul d n (mergeAt K d M E) where
  exchange pre post x y hn :=
    h.mergeAt_eq_smul hβ (fun h => .perm h ((List.Perm.swap _ _ _).append_left pre))
      (fun h => .perm h ((List.Perm.swap _ _ _).append_left pre)) fun h r q => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp at h; omega⟩
        exact (isKoszul_merge r q (isKoszul_chainClass (m + 1))).exchange pre post x y hn
  rotate pre post x t hn :=
    h.mergeAt_eq_smul hβ (fun h => .rotate (v := [x]) h) (fun h => .rotate (v' := [x]) h)
      fun h r q => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp at h; omega⟩
        exact (isKoszul_merge r q (isKoszul_chainClass (m + 1))).rotate pre post x t hn
  reverse pre post a b hn :=
    h.mergeAt_eq_smul hβ (fun h => .reverse h) (fun h => .reverse h) fun h r q => by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by simp at h; omega⟩
        exact (isKoszul_merge r q (isKoszul_chainClass (m + 1))).reverse pre post a b hn

/-- The value does not depend on the names of the slots. -/
theorem mergeAt_rename (f : Perm ℕ) :
    mergeAt K d M E (l.map (mapSlots f)) = mergeAt K d M E l := by
  by_cases hc : ∃ r s, M l s ∧ E l s r
  · obtain ⟨r, s, hl, hr⟩ := hc
    rw [h.mergeAt_eq hl hr, h.mergeAt_eq (h.rename f hl) (h.edge_rename f hl hr), opposite_map,
      merge_rename]
    simp only [chainClass_map_mapSlots]
  · rw [mergeAt, mergeAt, dif_neg hc, dif_neg]
    rintro ⟨r, s, hl, hr⟩
    have e := map_mapSlots_symm f l
    exact hc ⟨_, _, e ▸ h.rename f.symm hl, e ▸ h.edge_rename f.symm hl hr⟩

/-- **The merge at the edge of the pairing** as a linear map on chains. -/
theorem exists_mergeMap (hβ : β.numClosed = 0) :
    ∃ κ : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β, ∀ (l : CellList α β) (s : S),
      M l s → κ (chainClass K d l) = mergeAt K d M E l := by
  obtain ⟨κ, hκ⟩ := exists_linearMap (K := K) (h.isKoszul_mergeAt hβ) fun l f => h.mergeAt_rename f
  exact ⟨κ, fun l s hl => hκ l (h.isNodal hl) (h.isStable hl)⟩

end IsPairing

end FurtherNotions.CircleCap

end
