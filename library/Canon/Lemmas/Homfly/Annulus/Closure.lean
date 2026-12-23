/-
Closures of braids in the thickened annulus.
-/
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Braid.ClosedBraid.WordMoves
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm
import Canon.Lemmas.Braid.ConfLoop.Jump
import Canon.Lemmas.Braid.WordInvariant

/-!
# Closures of braids in the thickened annulus

The closed braid of a word, squashed into the thickened annulus and carrying the vertical field,
has an isotopy class there (`Homfly.AnnulusLoop.wordClass`).  It depends only on the braid of the
word (`Homfly.AnnulusLoop.braidClass`), and only on its conjugacy class.  The main criterion is
`Homfly.AnnulusLoop.loopClass_eq_of_holonomy`: every loop of configurations has the class of the
closure of its holonomy over a full turn.

## Main definitions

* `Homfly.AnnulusLoop.wordClass`: the class of the closed braid of a word.
* `Homfly.AnnulusLoop.braidClass`: the class of the closure of a braid.

## Main results

* `Homfly.AnnulusLoop.braidClass_mk`: it is the class of every word of the braid.
* `Homfly.AnnulusLoop.braidClass_mul_comm`, `Homfly.AnnulusLoop.braidClass_conj`.
* `Homfly.AnnulusLoop.loopClass_eq_of_readsOn`, `Homfly.AnnulusLoop.loopClass_eq_of_holonomy`.
-/

noncomputable section

namespace Homfly

namespace AnnulusLoop

open Set Braid Braid.ClosedBraid
open scoped ContDiff

variable {n : ℕ} {F : Set ℂ} (hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior F)

/-- The isotopy class in the thickened surface of the closed braid of a word, squashed into the
annulus and carrying the vertical field. -/
def wordClass (w : List (Fin (n - 1) × Bool)) :
    Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  loopClass hF (isConfLoop_strandPos w)

/-- The class is unchanged by a change of the end of the word between two layered words with the
same permutation. -/
theorem wordClass_append (u : List (Fin (n - 1) × Bool)) {x y : List (Fin (n - 1) × Bool)}
    {ρ : Fin n → ℤ} (hx : StrictLayered x ρ) (hy : StrictLayered y ρ)
    (hperm : strandPerm x = strandPerm y) : wordClass hF (u ++ x) = wordClass hF (u ++ y) := by
  have hσ : strandPerm (u ++ y) = strandPerm (u ++ x) := by
    rw [strandPerm_append, strandPerm_append, hperm]
  have hy' := isConfLoop_strandPos (u ++ y)
  rw [hσ] at hy'
  exact (loopClass_eq_of_confHomotopic (confHomotopic_strandPos_append u hx hy hperm)
    (isConfLoop_strandPos (u ++ x)) hy').trans (loopClass_congr _ _ rfl)

/-- The class is unchanged when the first letter of the word is moved to the end. -/
theorem wordClass_rotate (x : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) :
    wordClass hF (x :: w) = wordClass hF (w ++ [x]) := by
  have hφ : ContDiff ℝ ∞ fun θ : ℝ => θ + 2 * Real.pi / (w.length + 1) :=
    contDiff_id.add contDiff_const
  have hh := ConfHomotopic.comp_reparam (isConfLoop_strandPos (x :: w)) hφ (fun θ => by ring)
  refine (loopClass_eq_of_confHomotopic hh (isConfLoop_strandPos (x :: w))
    hh.isConfLoop_right).trans (loopClass_congr _ _ ?_)
  rw [← loopPoints_relabel _ _ (BraidGroup.adjSwap n x.1)]
  congr 1 <;> funext k θ <;>
    rw [strandPos_append_singleton x w, show (BraidGroup.adjSwap n x.1).symm k =
      BraidGroup.adjSwap n x.1 k from by rw [Equiv.symm_apply_eq, adjSwap_adjSwap]]

/-- The class depends only on the braid of the word. -/
theorem wordClass_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (hw : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    wordClass hF w = wordClass hF w' := by
  refine BraidGroup.wordInvariant (wordClass hF) (wordClass_rotate hF)
    (fun u i b => ?_) (fun u i j hij => ?_) (fun u i j hij => ?_) hw
  · have h := wordClass_append hF u (strictLayered_cancel i b) (strictLayered_nil _)
      (strandPerm_cancel i b)
    rwa [List.append_nil] at h
  · exact wordClass_append hF u (strictLayered_far hij) (strictLayered_far' hij)
      (strandPerm_far hij)
  · exact wordClass_append hF u (strictLayered_braid hij) (strictLayered_braid' hij)
      (strandPerm_braid hij)

/-- Every braid is the braid of a word. -/
theorem exists_word (β : BraidGroup n) :
    ∃ w : List (Fin (n - 1) × Bool), BraidGroup.mk n (FreeGroup.mk w) = β := by
  obtain ⟨x, rfl⟩ := BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- The isotopy class in the thickened surface of the closure of a braid in the annulus. -/
def braidClass (β : BraidGroup n) : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) :=
  wordClass hF (exists_word β).choose

/-- The closure of the braid of a word is the closed braid of the word. -/
theorem braidClass_mk (w : List (Fin (n - 1) × Bool)) :
    braidClass hF (BraidGroup.mk n (FreeGroup.mk w)) = wordClass hF w :=
  wordClass_eq_of_mk_eq hF (exists_word _).choose_spec

/-- The closure of a product does not depend on the order of the two factors. -/
theorem braidClass_mul_comm (α β : BraidGroup n) :
    braidClass hF (α * β) = braidClass hF (β * α) := by
  obtain ⟨u, rfl⟩ := exists_word α
  obtain ⟨v, rfl⟩ := exists_word β
  rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk, braidClass_mk, braidClass_mk]
  exact BraidGroup.wordInvariant_rotate (wordClass hF) (wordClass_rotate hF) u v

/-- Conjugate braids have the same closure in the annulus. -/
theorem braidClass_conj {α β : BraidGroup n} (h : IsConj α β) :
    braidClass hF α = braidClass hF β := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  rw [braidClass_mul_comm hF (c * α) c⁻¹, inv_mul_cancel_left]

/-- **A loop homotopic to one that reads a word has the class of the word.** -/
theorem loopClass_eq_of_readsOn {m : ℕ} {π : Equiv.Perm (Fin m)} {r z r' z' : Fin m → ℝ → ℝ}
    (h : IsConfLoop π r z) (hh : ConfHomotopic π r z r' z') {w : List (Fin (n - 1) × Bool)}
    {ι : Fin m ≃ Fin n} (hread : ReadsOn r' z' w ι 0 (2 * Real.pi)) :
    loopClass hF h = wordClass hF w := by
  have hread₁ := hread.relabel ι
  rw [Equiv.symm_trans_self] at hread₁
  have hc₁ := hh.isConfLoop_right.relabel ι
  rw [ReadsOn.trans_trans_eq_strandPerm hh hread] at hc₁
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ :=
    ReadsOn.confHomotopic hc₁ (isConfLoop_strandPos w) hread₁ (readsOn_strandPos w)
  have hhom' := hhom.trans
    (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  exact (loopClass_eq_of_confHomotopic hh h hh.isConfLoop_right).trans
    ((loopClass_relabel hh.isConfLoop_right ι hc₁).symm.trans
      (loopClass_eq_of_confHomotopic hhom' hc₁ (isConfLoop_strandPos w)))

/-- **A loop of configurations has the class of the closure of its holonomy.** -/
theorem loopClass_eq_of_holonomy {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {r z : Fin (m + 1) → ℝ → ℝ} (h : IsConfLoop π r z) {g : BraidGroup (m + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) : loopClass hF h = braidClass hF g := by
  obtain ⟨e, w, r', z', hh, hread⟩ := h.exists_confHomotopic_readsOn (Equiv.refl (Fin (m + 1)))
  rw [loopClass_eq_of_readsOn hF h hh hread, ← braidClass_mk]
  obtain ⟨R, Z, hR, hZ, hRZ, rfl, rfl, rfl, rfl⟩ := hh
  refine (braidClass_conj hF (Holonomy.isConj_of_family (π := π) (fun a => (hR a).continuous)
    (fun a => (hZ a).continuous) (fun u hu θ _ a b hab => (hRZ u hu).ne_or_ne θ hab)
    (fun u hu a => ?_) (fun u hu a => ?_) hg hread.holonomy)).symm
  · have := (hRZ u hu).shift_r a 0
    rwa [zero_add] at this
  · have := (hRZ u hu).shift_z a 0
    rwa [zero_add] at this

end AnnulusLoop

end Homfly
