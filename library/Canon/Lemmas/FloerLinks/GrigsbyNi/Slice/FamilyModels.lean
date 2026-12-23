/-
Models of families up to equivalence, with pairs, and the cone at a block, without gradings.
-/
import Canon.Lemmas.Dowlin.Family.PairsInto
import Canon.Lemmas.Dowlin.GridConeDelete

/-!
# Models of pieces without gradings

`Dowlin.Family.MapsInto T l F` says that `F`, extended by the pairs of `l`, the first innermost,
is equivalent to `T`.  It is kept by the three steps to the piece of one more block, and cyclic
homology of the extension at the constant terms passes to `T`.  For a grid with interior blocks
the cone at a block is equivalent to the grid with the block deleted, extended by the pair of the
block (`Dowlin.BlockGrid.exists_equivalence_cone`).  Nothing here needs a grading, so the grids
need not have rows and columns of total degree two.

## Main declarations

* `Dowlin.Family.MapsInto` and its three steps, `Dowlin.Family.PairsCyclic`,
  `Dowlin.Family.MapsInto.exists_cyclic`.
* `Dowlin.BlockGrid.exists_equivalence_cone`.
-/

open MvPolynomial Function Matrix LinearMap

namespace Dowlin

namespace Family

variable {R : Type} [CommRing R] {m : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]

/-- `F`, extended by the pairs of `l`, is equivalent to `T`. -/
def MapsInto (T : Family R m τ) :
    List (R × R) → ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Family R m ι → Prop
  | [], _, _, _, F => Nonempty (Equivalence F T)
  | p :: l, _, _, _, F => MapsInto T l (F.pair p.1 p.2)

variable {T : Family R m τ} {l : List (R × R)} {ι ι' : Type} [Fintype ι] [DecidableEq ι]
  [Fintype ι'] [DecidableEq ι'] {F : Family R m ι}

/-- A model can be preceded by an equivalence. -/
theorem MapsInto.comp {F' : Family R m ι'} (E : Equivalence F F') (h : MapsInto T l F') :
    MapsInto T l F := by
  induction l generalizing ι ι' with
  | nil =>
    obtain ⟨E'⟩ := h
    exact ⟨E.trans E'⟩
  | cons p l ih => exact ih (E.pair p.1 p.2) h

/-- The extension of a cone by a pair is equivalent to the cone of the extension. -/
theorem nonempty_equivalence_pair_cone (F : Family R m ι) (κ f f' : R) (j : Fin m) :
    Nonempty (Equivalence ((F.cone κ j).pair f f') ((F.pair f f').cone κ j)) := by
  have hback : (((F.cone κ j).pair f f').twist pairSign pairSign_mul_self).reindex
      (Equiv.sumSumSumComm ι ι ι ι).symm = (F.pair f f').cone κ j := by
    rw [← cone_pair]
    refine eq_of_data (fun c x y => ?_) rfl rfl fun i x => ?_
    · simp only [Family.reindex, Family.twist, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
      set z := Equiv.sumSumSumComm ι ι ι ι
      have hp : ∀ w : (ι ⊕ ι) ⊕ (ι ⊕ ι),
          (C (pairSign w : R) : MvPolynomial (Fin m) R) * C (pairSign w) = 1 := fun w => by
        rw [← C_mul, pairSign_mul_self, C_1]
      linear_combination (((F.pair f f').cone κ j).mat c x y *
        (C (pairSign (z y)) * C (pairSign (z y)))) * hp (z x) +
          ((F.pair f f').cone κ j).mat c x y * hp (z y)
    · rcases x with (x | x) | (x | x) <;> simp [Family.reindex, Family.twist]
  rw [← hback]
  exact ⟨(((F.cone κ j).pair f f').equivalenceTwist pairSign pairSign_mul_self).trans
    (equivalenceReindex _ _)⟩

section Step

variable {G : Family R m τ} {κ : R} {crossing : Fin m → Bool} {k : ℕ} (hk : k + 1 ≤ m)
  {v : Fin (k + 1) → Bool}
  (h : MapsInto (G.pieceFamily κ crossing k (Nat.le_of_succ_le hk) (v ∘ Fin.castSucc)) l F)

include h

/-- A model of the next piece at a block with the bit of the crossing. -/
theorem MapsInto.succ_evalAt (hv : v (Fin.last k) = crossing ⟨k, hk⟩) :
    MapsInto (G.pieceFamily κ crossing (k + 1) hk v) l
      (F.evalAt κ ⟨k, hk⟩ (!crossing ⟨k, hk⟩)) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    obtain ⟨a, key⟩ : ∃ a, ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = a := by
      rw [hv]
      cases crossing ⟨k, hk⟩
      · exact ⟨0, fun d => by fin_cases d <;> simp [slotBit]⟩
      · exact ⟨2, fun d => by fin_cases d <;> simp [slotBit]⟩
    rw [G.pieceFamily_succ_evalAt κ crossing hk v a hv key]
    exact ⟨(E.evalAt κ _ _).trans (equivalenceReindex _ _)⟩
  | cons p l ih =>
    have hp := ih h
    rwa [evalAt_pair] at hp

/-- A model of the next piece at a negative block with the bit zero. -/
theorem MapsInto.succ_cone (hs : crossing ⟨k, hk⟩ = true) (hv : v (Fin.last k) = false) :
    MapsInto (G.pieceFamily κ crossing (k + 1) hk v) l (F.cone κ ⟨k, hk⟩) := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 0 ∨ d = 1 := by
      intro d
      rw [hs, hv]
      fin_cases d <;> simp [slotBit]
    rw [G.pieceFamily_succ_cone κ crossing hk v hs key]
    exact ⟨(E.cone κ _).trans (equivalenceReindex _ _)⟩
  | cons p l ih =>
    obtain ⟨E⟩ := F.nonempty_equivalence_pair_cone κ p.1 p.2 ⟨k, hk⟩
    exact MapsInto.comp (l := l) E (ih h)

/-- A model of the next piece at a positive block with the bit one. -/
theorem MapsInto.succ_negFamily_cone (hs : crossing ⟨k, hk⟩ = false)
    (hv : v (Fin.last k) = true) :
    MapsInto (G.pieceFamily κ crossing (k + 1) hk v) l
      ((F.cone κ ⟨k, hk⟩).twist (Sum.elim (fun _ => 1) fun _ => -1)
        halfSign_mul_self).negFamily := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    have key : ∀ d, slotBit (crossing ⟨k, hk⟩) d = v (Fin.last k) ↔ d = 2 ∨ d = 1 := by
      intro d
      rw [hs, hv]
      fin_cases d <;> simp [slotBit]
    rw [G.pieceFamily_succ_negFamily_cone κ crossing hk v hs key]
    exact ⟨((E.cone κ _).twist _ halfSign_mul_self _ halfSign_mul_self).negFamily.trans
      (equivalenceReindex _ _)⟩
  | cons p l ih =>
    obtain ⟨E⟩ := F.nonempty_equivalence_pair_cone κ p.1 p.2 ⟨k, hk⟩
    have hu : ∀ x : ι ⊕ ι, Sum.elim (fun _ => 1) (fun _ => -1) x *
        Sum.elim (fun _ => 1) (fun _ => -1) x = (1 : R) := halfSign_mul_self
    have E' := (E.twist _ (sumSign_mul_self hu) _ halfSign_mul_self).negFamily
    rw [negFamily_twist_pair _ _ _ hu] at E'
    exact MapsInto.comp (l := l) E' (ih h)

end Step

/-- The homology at the constant terms of `F` extended by the pairs is cyclic. -/
def PairsCyclic (K : Ideal R) (c : Fin m → Bool) :
    List (R × R) → ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Family R m ι → Prop
  | [], _, _, _, F => ∃ z, IsCyclicHomology ((F.mat c).map constantCoeff).vecMulLinear ⊥ K z
  | p :: l, _, _, _, F => PairsCyclic K c l (F.pair p.1 p.2)

/-- **Cyclic homology of a model passes to the target.** -/
theorem MapsInto.exists_cyclic {K : Ideal R} {c : Fin m → Bool} (h : MapsInto T l F)
    (hF : PairsCyclic K c l F) :
    ∃ z, IsCyclicHomology ((T.mat c).map constantCoeff).vecMulLinear ⊥ K z := by
  induction l generalizing ι with
  | nil =>
    obtain ⟨E⟩ := h
    obtain ⟨z, hz⟩ := hF
    exact ⟨_, hz.of_homotopyEquivalence (E.homotopyEquivalence c)⟩
  | cons p l ih => exact ih h hF

end Family

namespace BlockGrid

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k m : ℕ}
  {G : BlockGrid A (n + 1) (k + 1)} {a b : Fin n} {j : Fin (k + 1)}

/-- **The cone at a block** is the grid without the block, extended by its pair. -/
theorem exists_equivalence_cone (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior)
    (hn : 2 ≤ n) (S' : Grid.SignAssignment (n + 1)) {e : Fin (k + 1) → Fin m} (he : Injective e) :
    ∃ S : Grid.SignAssignment n, Nonempty (Family.Equivalence
      ((((G.delete hj hG hn).family S).push (e ∘ j.succAbove)
        (he.comp Fin.succAbove_right_injective)).pair (G.blockDefect j) (G.blockTotal j))
      (((G.family S').push e he).cone ⅟2 (e j))) := by
  obtain ⟨S, T, F, hu, heq, htwist⟩ := exists_reducedCone_eq hj hG hn S' he
  refine ⟨S, ?_⟩
  have hback : (((((G.delete hj hG hn).family S).push (e ∘ j.succAbove)
      (he.comp Fin.succAbove_right_injective)).pair (G.blockDefect j) (G.blockTotal j))).reindex
      (Grid.smoothingEquiv hj) = G.reducedCone he T j := by
    rw [← heq]
    exact Family.eq_of_data (fun c x y => by simp [Family.reindex]) rfl rfl
      fun i x => by simp [Family.reindex]
  have E₁ := Family.equivalenceReindex ((((G.delete hj hG hn).family S).push (e ∘ j.succAbove)
      (he.comp Fin.succAbove_right_injective)).pair (G.blockDefect j) (G.blockTotal j))
    (Grid.smoothingEquiv hj)
  rw [hback] at E₁
  have E₃ := (((G.family T).push e he).equivalenceTwist _ hu).cone ⅟2 (e j)
  rw [htwist] at E₃
  exact ⟨(E₁.trans (Family.retractEquivalence _ (G.isRetraction_cone he T j))).trans E₃⟩

end BlockGrid

end Dowlin
