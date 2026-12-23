/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellShifts
import Mathlib.Data.Sign.Basic

/-!
# Extensions by zero that keep the signs of the coordinates

An open embedding of the coordinate space in itself that keeps the sign of each coordinate, as a
squeeze onto a ball does, maps each coordinate subspace and half space into itself with
preimage itself.  So extension by zero along it commutes with the shifts of degree from the
origin.

## Main definitions

* `KTheory.IsSignSet`: a set of reals given by signs.
* `KTheory.CompactOperatorBundle.IsBundleMap.signPush`: the extension by zero on such a box.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.signPush_shiftsDown`: it commutes with the shifts.
-/

open Topology Set Function

noncomputable section

namespace KTheory

/-- A set of reals that depends only on the sign. -/
def IsSignSet (s : Set ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, SignType.sign a = SignType.sign b → a ∈ s → b ∈ s

theorem isSignSet_univ : IsSignSet univ := fun _ _ _ _ => trivial

theorem isSignSet_zero : IsSignSet {0} := fun a b h ha => by
  simp only [mem_singleton_iff] at ha ⊢
  rw [ha, sign_zero, eq_comm, sign_eq_zero_iff] at h
  exact h

theorem isSignSet_Ioi : IsSignSet (Ioi 0) := fun a b h ha => by
  rw [mem_Ioi] at ha ⊢
  rw [sign_pos ha, eq_comm, sign_eq_one_iff] at h
  exact h

theorem isSignSet_Ici : IsSignSet (Ici 0) := fun a b h ha => by
  rcases eq_or_lt_of_le (mem_Ici.1 ha) with ha | ha
  · rw [← ha, sign_zero, eq_comm, sign_eq_zero_iff] at h
    exact le_of_eq h.symm
  · exact le_of_lt (mem_Ioi.1 (isSignSet_Ioi h ha))

theorem isSignSet_axisBox {ι : Type*} [DecidableEq ι] (Z : Finset ι) (i : ι) :
    IsSignSet (axisBox Z univ i) := by
  by_cases hi : i ∈ Z <;> simp [axisBox, hi, isSignSet_univ, isSignSet_zero]

theorem isSignSet_update {ι : Type*} [DecidableEq ι] {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    (k : ι) {A : Set ℝ} (hA : IsSignSet A) (i : ι) : IsSignSet (update s k A i) := by
  rcases eq_or_ne i k with rfl | hi
  · simpa using hA
  · simpa [hi] using hs i

namespace CompactOperatorBundle.IsBundleMap

variable {G ι H Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q'] [MulAction G Q']
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {σ' : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q'}
  {h : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {F : Q' → Q}
  (hb : IsBundleMap σ' σ h F) (ho : IsOpenEmbedding h)
  (hsign : ∀ y i, SignType.sign ((h y).out i) = SignType.sign (y.out i))
include hb ho hsign

omit hb ho [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι]
  [Fintype ι] in
/-- Only a box maps to itself. -/
theorem mem_coordBox_iff_of_sign {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    (y : WithTrivialAction G (ι → ℝ)) : h y ∈ coordBox (G := G) s ↔ y ∈ coordBox (G := G) s :=
  ⟨fun hy i => hs i (hsign y i) (hy i), fun hy i => hs i (hsign y i).symm (hy i)⟩

omit hb [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [DecidableEq ι]
  [Fintype ι] in
/-- The map restricts to an open embedding of a box. -/
theorem isOpenEmbedding_sign {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    (hm : MapsTo h (coordBox (G := G) s : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) s)) :
    IsOpenEmbedding (hm.restrict h _ _) := by
  refine ⟨(ho.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ fun y => hm y.2, ?_⟩
  rw [show range (hm.restrict h _ _) = Subtype.val ⁻¹' range h from Set.ext fun z => ?_]
  · exact ho.isOpen_range.preimage continuous_subtype_val
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨y, (mem_coordBox_iff_of_sign hsign hs y).1 (hy ▸ z.2)⟩, Subtype.ext hy⟩

/-- **Extension by zero on a box given by signs.** -/
def signPush {s : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i)) (j : ℕ) :
    σ'.PartK (coordBox s) j →+ σ.PartK (coordBox s) j :=
  hb.pushK (fun y hy => (mem_coordBox_iff_of_sign hsign hs y).2 hy)
    (isOpenEmbedding_sign ho hsign hs _) j

omit [DecidableEq ι] in
/-- It commutes with extensions between boxes. -/
theorem signPush_boxPush {s s' : ι → Set ℝ} (hs : ∀ i, IsSignSet (s i))
    (hs' : ∀ i, IsSignSet (s' i)) (hss : ∀ i, s i ⊆ s' i)
    (hso : ∀ i, ∃ U, IsOpen U ∧ s i = s' i ∩ U) (j : ℕ) (x : σ'.PartK (coordBox s) j) :
    hb.signPush ho hsign hs' j (σ'.boxPush hss hso j x) =
      σ.boxPush hss hso j (hb.signPush ho hsign hs j x) := by
  have h₁ := fun y hy => (mem_coordBox_iff_of_sign hsign hs y).2 hy
  have h₂ := fun y hy => (mem_coordBox_iff_of_sign hsign hs' y).2 hy
  have e₁ := hb.pushK_pushK σ'.isBundleMap_id (S := coordBox s') (S' := coordBox s')
    (S'' := coordBox s) h₂ (isOpenEmbedding_sign ho hsign hs' h₂) (coordBox_mono hss)
    (isOpenEmbedding_coordBox hss hso)
    ((isOpenEmbedding_sign ho hsign hs' h₂).comp (isOpenEmbedding_coordBox hss hso)) j x
  have e₂ := σ.isBundleMap_id.pushK_pushK hb (S := coordBox s') (S' := coordBox s)
    (S'' := coordBox s) (coordBox_mono hss) (isOpenEmbedding_coordBox hss hso) h₁
    (isOpenEmbedding_sign ho hsign hs h₁)
    ((isOpenEmbedding_coordBox hss hso).comp (isOpenEmbedding_sign ho hsign hs h₁)) j x
  delta signPush boxPush
  exact e₁.trans e₂.symm

/-- It commutes with the shift from the origin of a line. -/
theorem signPush_upperBoundary {s : ι → Set ℝ} {k : ι} (hc : ∀ i, i ≠ k → IsCellCoord (s i))
    (hs : ∀ i, IsSignSet (s i)) (j : ℕ) (x : σ'.PartK (coordBox (update s k {0})) (j + 1)) :
    hb.signPush ho hsign (isSignSet_update hs k isSignSet_univ) j
        (σ'.upperBoundary hc 0 j x) =
      σ.upperBoundary hc 0 j
        (hb.signPush ho hsign (isSignSet_update hs k isSignSet_zero) (j + 1) x) := by
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hc (B := Ici (0 : ℝ)) isClosed_Ici.isLocallyClosed)
  simp only [upperBoundary, AddMonoidHom.comp_apply]
  rw [hb.signPush_boxPush ho hsign (isSignSet_update hs k isSignSet_Ioi)]
  refine congrArg _ ((isCut_Ioi (0 : ℝ)).boundary_pushK (isCut_Ioi (0 : ℝ)) hb
    (fun y hy => (mem_coordBox_iff_of_sign hsign (isSignSet_update hs k isSignSet_Ici) y).2 hy)
    _ _ (isOpenEmbedding_sign ho hsign (isSignSet_update hs k isSignSet_Ici) _) _ _ j x)

/-- It commutes with the shift of degree. -/
theorem signPush_shiftDown {Z : Finset ι} {i : ι} (hi : i ∉ Z) (j : ℕ)
    (x : σ'.PartK (coordBox (axisBox (insert i Z) univ)) (j + 1)) :
    hb.signPush ho hsign (isSignSet_axisBox Z) j (shiftDown hi j x) =
      shiftDown hi j (hb.signPush ho hsign (isSignSet_axisBox (insert i Z)) (j + 1) x) := by
  simp only [shiftDown, boxCast, AddMonoidHom.comp_apply]
  rw [hb.signPush_boxPush ho hsign (isSignSet_update (isSignSet_axisBox Z) i isSignSet_univ),
    hb.signPush_upperBoundary ho hsign _ (isSignSet_axisBox Z),
    hb.signPush_boxPush ho hsign (isSignSet_axisBox (insert i Z))]

/-- **It commutes with the shifts from the origin.** -/
theorem signPush_shiftsDown :
    ∀ (l : List ι) (hl : l.Nodup) (j : ℕ)
      (x : σ'.PartK (coordBox (axisBox l.toFinset univ)) (j + l.length)),
      hb.signPush ho hsign (isSignSet_axisBox ∅) j (σ'.shiftsDown l hl j x) =
        σ.shiftsDown l hl j (hb.signPush ho hsign (isSignSet_axisBox l.toFinset) _ x)
  | [], _, _, x => by
    simp only [shiftsDown, boxCast]
    exact hb.signPush_boxPush ho hsign _ _ _ _ _ x
  | a :: l, hl, j, x => by
    simp only [shiftsDown, boxCast, AddMonoidHom.comp_apply]
    exact (signPush_shiftsDown l _ j _).trans (congrArg (σ.shiftsDown l _ j)
      ((hb.signPush_shiftDown ho hsign _ _ _).trans
        (congrArg (shiftDown _ (j + l.length)) (hb.signPush_boxPush ho hsign _ _ _ _ _ x))))

end CompactOperatorBundle.IsBundleMap

end KTheory
