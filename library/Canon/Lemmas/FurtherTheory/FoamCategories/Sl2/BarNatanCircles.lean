/-
The circles labelled `1` of ladders, with vanishing parameter.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanFoamZero
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.DigonValues
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.RungSphere

/-!
# Spheres and necks of the circles of ladders

A digon on uprights labelled `0` and `2`, and a rung labelled `2` that opens into two rungs, are
circles labelled `1` with a facet labelled `2` attached. With vanishing parameter a sphere that such
a circle sweeps is `1` with a dot on its right half, `-1` with a dot on its left half, and `0` with
no dots or with several, and a neck is cut with dots on its right half.

* `FurtherTheory.BarNatan.digon_sphere_mem`, `FurtherTheory.BarNatan.rung_sphere_mem`: the spheres.
* `FurtherTheory.BarNatan.neck_rightDot`: the neck between two rungs.
-/

open PresentedBicategory FoamCat.Sl2

noncomputable section

namespace FurtherTheory.BarNatan

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {a : Step m} {ℓ : Labels m}

/-- Powers of foams from a ladder to itself are such foams. -/
theorem pow_mem_foamCells {c : Cell m} (hc : c ∈ foamCells x u u) (n : ℕ) :
    c ^ n ∈ foamCells x u u := by
  induction n with
  | zero => exact one_mem_cells x u
  | succ n ih => exact mul_mem_cells ih hc

/-- The spheres of a circle with birth `b` and death `d`, and with dots `R` and `L` on the halves of
its spheres. -/
theorem sphere_mem_of_relations {b d R L : Cell m} (hb : b ∈ foamCells x u v)
    (hd : d ∈ foamCells x v u) (hR : R ∈ foamCells x v v) (hL : L ∈ foamCells x v v)
    (h₀ : b * d ∈ zeroIdeal x u u) (h₁ : b * R * d - 1 ∈ zeroIdeal x u u)
    (h₂ : R * R ∈ zeroIdeal x v v) (h₃ : L + R ∈ zeroIdeal x v v) (α β : ℕ) :
    b * (R ^ α * L ^ β) * d - (if α + β = 1 then (-1) ^ β else 0 : ℤ) • 1 ∈ zeroIdeal x u u := by
  have hpow : ∀ β : ℕ, R ^ α * L ^ β - (-1 : ℤ) ^ β • R ^ (α + β) ∈ zeroIdeal x v v := by
    intro β
    induction β with
    | zero => simp
    | succ β ih =>
      refine (congrArg (· ∈ zeroIdeal x v v) ?_).mp (sub_mem (mul_mem_ideal_of_mem_cells'
        (mul_mem_cells (pow_mem_foamCells hR α) (pow_mem_foamCells hL β)) h₃)
        (mul_mem_ideal_of_mem_cells ih hR))
      simp only [pow_succ, mul_add, sub_mul, smul_mul_assoc, ← add_assoc, mul_assoc]
      module
  have h := mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hb (hpow β)) hd
  suffices b * R ^ (α + β) * d - (if α + β = 1 then 1 else 0 : ℤ) • 1 ∈ zeroIdeal x u u by
    refine (congrArg (· ∈ zeroIdeal x u u) ?_).mp
      (add_mem h (Submodule.smul_mem _ ((-1 : ℤ) ^ β) this))
    split_ifs <;> simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc] <;> module
  rcases Nat.lt_trichotomy (α + β) 1 with h | h | h
  · simpa [Nat.lt_one_iff.1 h] using h₀
  · simpa [h] using h₁
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' h
    rw [if_neg (by omega), zero_smul, sub_zero, hn, pow_add, pow_two]
    exact mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hb
      (mul_mem_ideal_of_mem_cells' (pow_mem_foamCells hR n) h₂)) hd

/-- Two dots on an upright vanish with the parameter, between any rungs. -/
theorem dot_sq_mem_zeroIdeal (x : Option (Labels m)) (u v : List (Rung m)) (j : Fin m) :
    foamCell x u (.dot j) v * foamCell x u (.dot j) v ∈ zeroIdeal x (u ++ v) (u ++ v) := by
  have h : ∀ y : Option (Labels m),
      foamCell y [] (.dot j) [] * foamCell y [] (.dot j) [] ∈ zeroIdeal y [] [] := by
    rintro (_ | ℓ)
    · simp [foamCell]
    · by_cases hj : ℓ j = 1
      · have h := add_mem (foamIdeal_le_zeroIdeal (dot_sq j rfl hj)) param_mem_zeroIdeal
        rwa [sub_add_cancel] at h
      · have : foamCell (some ℓ) [] (.dot j) [] = 0 := dif_neg fun h => hj h.2.2
        simp [this]
  have h' := whisk_mem_ideal u v (h (wordAct Rung.act v x))
  rwa [map_mul, whisk_foamCell, List.append_nil, List.nil_append] at h'

/-- **The spheres of a digon** between uprights labelled `0` and `2`, with `α` dots on the right and
`β` dots on the left half. -/
theorem digon_sphere_mem (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) (α β : ℕ) :
    foamCell (some ℓ) [] (.create a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a.reverse] ^ α *
          foamCell (some ℓ) [.single a] (.dot a.left) [.single a.reverse] ^ β) *
        foamCell (some ℓ) [] (.annihilate a) [] -
      (if α + β = 1 then (-1) ^ β else 0 : ℤ) • 1 ∈ zeroIdeal (some ℓ) [] [] := by
  have hb : foamCell (some ℓ) [] (.create a) [] ∈
      foamCells (some ℓ) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hd : foamCell (some ℓ) [] (.annihilate a) [] ∈
      foamCells (some ℓ) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  exact sphere_mem_of_relations hb hd (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
    (mem_ideal_of_mem (Or.inl (Or.inr (Or.inl (.bubble_two a ℓ rfl hs ht)))) (mul_mem_cells hb hd))
    (foamIdeal_le_zeroIdeal (dottedDigon_right hs ht))
    (dot_sq_mem_zeroIdeal _ [.single a] [.single a.reverse] _)
    (foamIdeal_le_zeroIdeal (leftDot_add_rightDot hs ht)) α β

/-- **The spheres of a rung** labelled `2` that opens into two rungs and is closed by minus `merge`,
with `α` dots on the right and `β` dots on the left half. -/
theorem rung_sphere_mem (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) (α β : ℕ) :
    foamCell (some ℓ) [] (.split a) [] *
        (foamCell (some ℓ) [.single a] (.dot a.right) [.single a] ^ α *
          foamCell (some ℓ) [.single a] (.dot a.left) [.single a] ^ β) *
        -foamCell (some ℓ) [] (.merge a) [] -
      (if α + β = 1 then (-1) ^ β else 0 : ℤ) • 1 ∈
        zeroIdeal (some ℓ) [.double a] [.double a] := by
  have hb : foamCell (some ℓ) [] (.split a) [] ∈
      foamCells (some ℓ) [.double a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have hd : foamCell (some ℓ) [] (.merge a) [] ∈
      foamCells (some ℓ) [.single a, .single a] [.double a] := foamCell_mem_of_eq rfl rfl
  have hR : foamCell (some ℓ) [.single a] (.dot a.right) [.single a] ∈
      foamCells (some ℓ) [.single a, .single a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have hLR := leftDot_add_rightDot_rung hs ht
  refine sphere_mem_of_relations hb (neg_mem hd) hR (foamCell_mem_of_eq rfl rfl) ?_ ?_
    (dot_sq_mem_zeroIdeal _ [.single a] [.single a] _) (foamIdeal_le_zeroIdeal hLR) α β
  · rw [mul_neg]
    exact neg_mem (mem_ideal_of_mem (Or.inl (Or.inr (Or.inl (.split_merge a))))
      (mul_mem_cells hb hd))
  · refine foamIdeal_le_zeroIdeal ((congrArg (· ∈ foamIdeal (some ℓ) [.double a] [.double a]) ?_).mp
      (sub_mem (leftDottedRungSphere hs ht)
        (mul_mem_ideal_of_mem_cells (mul_mem_ideal_of_mem_cells' hb hLR) hd)))
    noncomm_ring

/-- The neck between two rungs is cut with dots on its right half. -/
theorem neck_rightDot (hs : ℓ a.source = 2) (ht : ℓ a.target = 0) :
    foamCell (some ℓ) [.single a] (.dot a.right) [.single a] *
          -foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] +
        -foamCell (some ℓ) [] (.merge a) [] * foamCell (some ℓ) [] (.split a) [] *
          foamCell (some ℓ) [.single a] (.dot a.right) [.single a] - 1 ∈
      foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] := by
  have hms : mergeSplit (some ℓ) [] a [] ∈
      foamCells (some ℓ) [.single a, .single a] [.single a, .single a] :=
    mul_mem_cells (y := [Rung.double a]) (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)
  have h : _ ∈ foamIdeal (some ℓ) [.single a, .single a] [.single a, .single a] :=
    add_mem (mul_mem_ideal_of_mem_cells' hms (leftDot_add_rightDot_rung hs ht))
      (mul_mem_ideal_of_mem_cells (leftDot_add_rightDot_rung hs ht) hms)
  simp only [mergeSplit] at h
  convert sub_mem (neck_leftDot hs ht) h using 1
  noncomm_ring

end FurtherTheory.BarNatan

end
