/-
Pairings modulo four from weights modulo two, and their behaviour under relabellings.
-/
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Khovanov.Torsion.Pairing
import Mathlib.Data.ZMod.Basic

/-!
# Pairings modulo four from weights modulo two

A pairing that witnesses a class of order two (`KhovanovB.HasTwoTorsionPairing`) asks for chains
in one bidegree.  Constructions often give chains `ξ`, `η` with `d ξ = 2 η`, in several bidegrees
at once, and a weight modulo two that vanishes on the boundaries and is `1` on `η`; one bidegree
of them is then a pairing.

## Main results

* `KhovanovB.exists_hasTwoTorsionPairing_of_weight`: a pairing in some bidegree from such chains
  and weights;
* `KhovanovB.HasTwoTorsionPairing.exists_weight`: conversely;
* `KhovanovB.HasTwoTorsionPairing.of_iso`: a pairing passes to a relabelled code.
-/

namespace KhovanovB

open Diagram Finset

/-- The part of a chain in one height and degree. -/
def bidegreePart {R : Type*} [CommRing R] {D : PD} (i j : ℤ) (f : EnhancedState D → R) :
    EnhancedState D → R :=
  fun x => if x.height = i ∧ x.qDegree = j then f x else 0

/-- The part of a chain in one height and degree lies in the piece of this height and degree. -/
theorem bidegreePart_mem_bracketPiece {R : Type*} [CommRing R] {D : PD} (i j : ℤ)
    (f : EnhancedState D → R) : bidegreePart i j f ∈ bracketPiece R D i j := by
  intro x hx
  by_contra h
  exact hx (if_neg h)

/-- The differential of a planar code carries the part of a chain in height `i - 1` and degree
`j` to the part of its differential in height `i` and degree `j`. -/
theorem differential_bidegreePart {R : Type*} [CommRing R] {D : PD} (hD : D.IsPlanar) (i j : ℤ)
    (f : EnhancedState D → R) :
    differential R D (bidegreePart (i - 1) j f) = bidegreePart i j (differential R D f) := by
  funext y
  rw [differential_apply, bidegreePart, differential_apply]
  by_cases hy : y.height = i ∧ y.qDegree = j
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hinc : incidence D x y = 0
    · rw [hinc, Int.cast_zero, mul_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := incidence_ne_zero hD hinc
      rw [bidegreePart, if_pos ⟨by omega, by omega⟩]
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hinc : incidence D x y = 0
    · rw [hinc, Int.cast_zero, mul_zero]
    · obtain ⟨h1, h2⟩ := incidence_ne_zero hD hinc
      rw [bidegreePart, if_neg (fun hx => hy ⟨by omega, by omega⟩), zero_mul]

/-- Chains `ξ`, `η` with `d ξ = 2 η` and a weight modulo two that vanishes on boundaries and is
`1` on `η` give a pairing modulo four in some bidegree. -/
theorem exists_hasTwoTorsionPairing_of_weight {D : PD} (ξ η : EnhancedState D → ℤ)
    (w : EnhancedState D → ZMod 2) (hξ : ∀ y, differential ℤ D ξ y = 2 * η y)
    (hw : ∀ x, ∑ y, (incidence D x y : ZMod 2) * w y = 0)
    (hη : ∑ y, (η y : ZMod 2) * w y = 1) : ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  classical
  have hD := D.isPlanar
  obtain ⟨p, hp⟩ : ∃ p : ℤ × ℤ,
      ∑ y, ((bidegreePart p.1 p.2 η y : ℤ) : ZMod 2) * w y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ p ∈ Finset.univ.image fun y : EnhancedState D => (y.height, y.qDegree),
        ∑ y, ((bidegreePart p.1 p.2 η y : ℤ) : ZMod 2) * w y = 1 := by
      rw [Finset.sum_comm, ← hη]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (y.height, y.qDegree)]
      · simp [bidegreePart]
      · intro b _ hb
        have : ¬ (y.height = b.1 ∧ y.qDegree = b.2) := fun hh => hb (Prod.ext hh.1.symm hh.2.symm)
        simp [bidegreePart, this]
      · intro hh
        exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ y)) hh
    rw [Finset.sum_eq_zero fun p _ => hall p] at hsum
    exact zero_ne_one hsum
  obtain ⟨i, j⟩ := p
  simp only at hp
  set u : EnhancedState D → ℤ := bidegreePart i j fun y => ((w y).val : ℤ) with hu
  have hd : ∀ t, differential ℤ D (bidegreePart (i - 1) j ξ) t = 2 * bidegreePart i j η t := by
    intro t
    rw [differential_bidegreePart hD]
    simp only [bidegreePart, hξ t]
    split_ifs <;> simp
  refine ⟨i, j, bidegreePart (i - 1) j ξ, bidegreePart_mem_bracketPiece _ _ _, u,
    bidegreePart_mem_bracketPiece _ _ _, fun t => ⟨_, hd t⟩, fun x => ?_, ?_⟩
  · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    rw [Int.cast_sum]
    by_cases hx : x.height = i - 1 ∧ x.qDegree = j
    · rw [← hw x]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hinc : incidence D x y = 0
      · simp [hinc]
      · obtain ⟨h1, h2⟩ := incidence_ne_zero hD hinc
        rw [hu, bidegreePart, if_pos ⟨by omega, by omega⟩, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]
    · refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hinc : incidence D x y = 0
      · simp [hinc]
      · obtain ⟨h1, h2⟩ := incidence_ne_zero hD hinc
        rw [hu, bidegreePart, if_neg (fun hy => hx ⟨by omega, by omega⟩), mul_zero, Int.cast_zero]
  · intro h4
    apply hp
    simp only [hd, mul_assoc, ← Finset.mul_sum] at h4
    have h2 : (2 : ℤ) ∣ ∑ t, bidegreePart i j η t * u t := by omega
    replace h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2
    rw [Int.cast_sum] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Int.cast_mul, hu]
    by_cases hy : y.height = i ∧ y.qDegree = j
    · simp only [bidegreePart, if_pos hy, Int.cast_natCast, ZMod.natCast_zmod_val]
    · simp [bidegreePart, hy]

/-- A pairing modulo four gives chains `ξ`, `η` with `d ξ = 2 η` and a weight modulo two that
vanishes on boundaries and is `1` on `η`. -/
theorem HasTwoTorsionPairing.exists_weight {D : PD} {i j : ℤ} (h : HasTwoTorsionPairing D i j) :
    ∃ (ξ η : EnhancedState D → ℤ) (w : EnhancedState D → ZMod 2),
      (∀ y, differential ℤ D ξ y = 2 * η y) ∧
        (∀ x, ∑ y, (incidence D x y : ZMod 2) * w y = 0) ∧ ∑ y, (η y : ZMod 2) * w y = 1 := by
  obtain ⟨y, -, u, -, hev, hu, hodd⟩ := h
  choose η hη using hev
  refine ⟨y, η, fun t => (u t : ZMod 2), hη, fun x => ?_, ?_⟩
  · have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (hu x)
    rw [← h2, Int.cast_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [Int.cast_mul]
  · have hne : ((∑ t, η t * u t : ℤ) : ZMod 2) ≠ 0 := by
      intro h0
      apply hodd
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
      refine ⟨k, ?_⟩
      simp only [hη, mul_assoc, ← Finset.mul_sum, hk]
      push_cast
      ring
    rw [Int.cast_sum] at hne
    simp only [Int.cast_mul] at hne
    exact ((by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ hne)

/-- Relabelling the crossings and darts of a code carries a pairing modulo four along. -/
theorem HasTwoTorsionPairing.of_iso {D D' : PD} {i j : ℤ} (h : HasTwoTorsionPairing D i j)
    (hiso : D.Iso D') : ∃ i' j' : ℤ, HasTwoTorsionPairing D' i' j' := by
  classical
  obtain ⟨e, r, hvia⟩ := (PD.iso_iff D D').1 hiso
  have hD := D.isPlanar
  obtain ⟨ξ, η, w, hξ, hw, hη⟩ := h.exists_weight
  set β := EnhancedState.isoEquiv hvia with hβ
  set σ : EnhancedState D → ℤ := fun x => CubeRelabel.reorderSign e x.state with hσ
  have hσσ : ∀ x, σ x * σ x = 1 := fun x => CubeRelabel.reorderSign_mul_self e x.state
  have hσ2 : ∀ x, ((σ x : ℤ) : ZMod 2) = 1 := by
    intro x
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (hσσ x) with hx | hx <;> rw [hx] <;> decide
  have hinc : ∀ x y, incidence D' (β x) (β y) = σ x * σ y * incidence D x y := by
    intro x y
    rw [incidence_eq_planarCube D'.isPlanar, incidence_eq_planarCube hD]
    simp only [hβ, EnhancedState.isoEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact PlanarCube.incidence_isoEquiv hvia hD _ _
  refine exists_hasTwoTorsionPairing_of_weight (fun z => σ (β.symm z) * ξ (β.symm z))
    (fun z => σ (β.symm z) * η (β.symm z)) (fun z => w (β.symm z)) (fun z => ?_) (fun z => ?_) ?_
  · obtain ⟨y, rfl⟩ := β.surjective z
    rw [differential_apply, ← β.sum_comp]
    simp only [Equiv.symm_apply_apply, hinc, Int.cast_id]
    have := hξ y
    rw [differential_apply] at this
    simp only [Int.cast_id] at this
    calc ∑ x, σ x * ξ x * (σ x * σ y * incidence D x y)
        = σ y * ∑ x, ξ x * incidence D x y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          linear_combination (ξ x * σ y * incidence D x y) * hσσ x
      _ = 2 * (σ y * η y) := by rw [this]; ring
  · obtain ⟨x, rfl⟩ := β.surjective z
    rw [← β.sum_comp]
    simp only [Equiv.symm_apply_apply, hinc, Int.cast_mul, hσ2, one_mul]
    exact hw x
  · rw [← β.sum_comp]
    simp only [Equiv.symm_apply_apply, Int.cast_mul, hσ2, one_mul]
    exact hη

end KhovanovB
