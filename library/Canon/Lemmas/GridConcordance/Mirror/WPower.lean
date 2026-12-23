/-
Shifts and powers of the two-dimensional complex `W`.
-/
import Canon.GridConcordance.FilteredComplex

/-!
# Shifts and powers of `W`

`W` is the complex without differential on two generators of gradings and levels `(0, 0)` and
`(-1, -1)`, the factor by which the tilde complex of a grid diagram exceeds the hat complex.  Its
`k`-th power is self-dual up to the shift by `-k` in both gradings.

## Main definitions

* `GridConcordance.shiftComplex`, `GridConcordance.wPower`.

## Main results

* `GridConcordance.dual_tensor_wPower_entry`: the dual of `C ⊗ W^k`, shifted by `-k`, has the
  gradings, levels and differential of the dual of `C` tensored with `W^k`, generators being
  matched by `GridConcordance.wFlip`.
-/

namespace GridConcordance

open FilteredComplex

/-- The complex with the Maslov grading shifted by `s` and the level shifted by `t`. -/
def shiftComplex (C : FilteredComplex) (s t : ℤ) : FilteredComplex where
  Generator := C.Generator
  finite_generator := C.finite_generator
  maslov x := C.maslov x + s
  level x := C.level x + t
  d := C.d
  d_comp_d := C.d_comp_d
  maslov_of_mem_support x y hy := by rw [C.maslov_of_mem_support x y hy]; ring
  level_le_of_mem_support x y hy := add_le_add (C.level_le_of_mem_support x y hy) le_rfl

/-- The number of factors of a generator of `W^k` at the lower generator. -/
def lowCount {k : ℕ} (b : Fin k → Bool) : ℕ := (Finset.univ.filter fun j => b j = true).card

/-- Exchanging the generators in every factor takes `t` lower ones to `k - t`. -/
theorem lowCount_not {k : ℕ} (b : Fin k → Bool) :
    (lowCount (fun j => !b j) : ℤ) = k - lowCount b := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun j => b j = true)
  rw [Finset.card_univ, Fintype.card_fin] at h
  have e : (Finset.univ.filter fun j => (!b j) = true) =
      Finset.univ.filter fun j => ¬ b j = true := Finset.filter_congr fun j _ => by simp
  unfold lowCount
  rw [e]
  omega

/-- The `k`-th tensor power of `W`. -/
noncomputable def wPower (k : ℕ) : FilteredComplex where
  Generator := Fin k → Bool
  finite_generator := inferInstance
  maslov b := -(lowCount b : ℤ)
  level b := -(lowCount b : ℤ)
  d := 0
  d_comp_d := by simp
  maslov_of_mem_support x y hy := by simp at hy
  level_le_of_mem_support x y hy := by simp at hy

/-- The matching of the generators of the shifted dual of `C ⊗ W^k` with those of
`C.dual ⊗ W^k`. -/
def wFlip (C : FilteredComplex) (k : ℕ) :
    C.Generator × (Fin k → Bool) ≃ C.Generator × (Fin k → Bool) :=
  Equiv.prodCongr (Equiv.refl C.Generator)
    ⟨fun b j => !b j, fun b j => !b j, fun b => by funext j; simp, fun b => by funext j; simp⟩

/-- The matching keeps the Maslov grading. -/
theorem maslov_wFlip (C : FilteredComplex) (k : ℕ) (p : C.Generator × (Fin k → Bool)) :
    (C.dual.tensor (wPower k)).maslov (wFlip C k p) =
      (shiftComplex (C.tensor (wPower k)).dual (-k) (-k)).maslov p := by
  change -C.maslov p.1 + -(lowCount (fun j => !p.2 j) : ℤ) =
    -(C.maslov p.1 + -(lowCount p.2 : ℤ)) + -k
  rw [lowCount_not]
  ring

/-- The matching keeps the levels. -/
theorem level_wFlip (C : FilteredComplex) (k : ℕ) (p : C.Generator × (Fin k → Bool)) :
    (C.dual.tensor (wPower k)).level (wFlip C k p) =
      (shiftComplex (C.tensor (wPower k)).dual (-k) (-k)).level p := by
  change -C.level p.1 + -(lowCount (fun j => !p.2 j) : ℤ) =
    -(C.level p.1 + -(lowCount p.2 : ℤ)) + -k
  rw [lowCount_not]
  ring

/-- The transposed differential at a generator. -/
theorem dualD_single_apply (C : FilteredComplex) (y x : C.Generator) :
    C.dualD (Finsupp.single y 1) x = C.d (Finsupp.single x 1) y := by
  rw [dualD_apply, Finsupp.sum_single_index (by simp), one_mul]

/-- A coefficient of the differential of `C ⊗ W^k`. -/
theorem tensor_wPower_entry (C : FilteredComplex) (k : ℕ) (p q : C.Generator × (Fin k → Bool))
    [DecidableEq (Fin k → Bool)] :
    (C.tensor (wPower k)).d (Finsupp.single p 1) q =
      if p.2 = q.2 then C.d (Finsupp.single p.1 1) q.1 else 0 := by
  refine (DFunLike.congr_fun (tensorD_single C (wPower k) p) q).trans ?_
  obtain ⟨x, b⟩ := p
  obtain ⟨z, c⟩ := q
  rw [show (wPower k).d = 0 from rfl, LinearMap.zero_apply, map_zero, add_zero,
    Finsupp.lmapDomain_apply]
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (f := fun x : C.Generator => (x, b))
      (fun u v h => (Prod.ext_iff.1 h).1) _ z
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨u, hu⟩ => h (Prod.ext_iff.1 hu).2

/-- The matching carries the differential of the shifted dual of `C ⊗ W^k` to that of
`C.dual ⊗ W^k`. -/
theorem dual_tensor_wPower_entry (C : FilteredComplex) (k : ℕ)
    (p q : C.Generator × (Fin k → Bool)) :
    (C.dual.tensor (wPower k)).d (Finsupp.single (wFlip C k p) 1) (wFlip C k q) =
      (shiftComplex (C.tensor (wPower k)).dual (-k) (-k)).d (Finsupp.single p 1) q := by
  classical
  rw [tensor_wPower_entry C.dual k (wFlip C k p) (wFlip C k q)]
  refine Eq.trans ?_ ((dualD_single_apply (C.tensor (wPower k)) p q).trans
    (tensor_wPower_entry C k q p)).symm
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ (dualD_single_apply C p.1 q.1) rfl
  · funext j
    have := congrFun h j
    simpa [wFlip] using this.symm
  · funext j
    simp [wFlip, h]

end GridConcordance
