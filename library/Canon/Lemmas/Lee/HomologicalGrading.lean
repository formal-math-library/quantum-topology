/-
The homological grading of the homology of Lee's complex.
-/
import Canon.Khovanov.Lee
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The homological grading of Lee homology

Lee's differential sends a generator to a combination of generators with one more crossing
smoothed by `1`: it is homogeneous of degree one for the homological grading.  Hence the homology
of Lee's complex is the direct sum of its parts in the homological degrees.

## Main definitions

* `KhovanovB.heightPart`: the part of a chain on the generators of a given height.
* `KhovanovB.leeHomologyPart`: the projection of the homology of Lee's complex onto its part of a
  given height.

## Main results

* `KhovanovB.leeDifferential_heightPart`: `d′` is homogeneous of degree one.
* `KhovanovB.mem_leeHomologyDegree_iff`: the classes of a homological degree.
* `KhovanovB.isInternal_leeHomologyDegree`: the homology of Lee's complex is the direct sum of its
  parts in the homological degrees.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- A nonzero entry of the matrix of the differential of the cube of smoothings joins an
enhanced state to one with one more crossing smoothed by `1`. -/
theorem EnhancedState.height_of_cubeIncidence_ne_zero {m Δ : Bool → Bool → Bool → ℤ}
    {x y : EnhancedState D} (h : cubeIncidence m Δ D x y ≠ 0) : y.height = x.height + 1 := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hc' : edgeIncidence m Δ D c x y ≠ 0 := right_ne_zero_of_mul hc
  have hcond : x.state c = false ∧ y.state = Function.update x.state c true := by
    by_contra hn
    apply hc'
    unfold edgeIncidence
    rw [if_neg fun hh => hn ⟨hh.1, hh.2.1⟩]
  have hset : (Finset.univ.filter fun k => y.state k = true) =
      insert c (Finset.univ.filter fun k => x.state k = true) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [hcond.2]
    by_cases hk : k = c
    · subst hk
      simp
    · simp [hk]
  unfold EnhancedState.height
  rw [hset, Finset.card_insert_of_notMem (by simp [hcond.1])]
  push_cast
  ring

/-- The part of a chain of Lee's complex on the generators of height `h`: its coefficients on the
enhanced states with `h` crossings smoothed by `1`, and zero elsewhere. -/
def heightPart (D : PD) (h : ℤ) : (EnhancedState D → ℚ) →ₗ[ℚ] (EnhancedState D → ℚ) where
  toFun v x := if x.height = h then v x else 0
  map_add' v w := by
    funext x
    by_cases hx : x.height = h <;> simp [hx]
  map_smul' r v := by
    funext x
    by_cases hx : x.height = h <;> simp [hx]

theorem heightPart_apply (h : ℤ) (v : EnhancedState D → ℚ) (x : EnhancedState D) :
    heightPart D h v x = if x.height = h then v x else 0 :=
  rfl

/-- A chain supported on the generators of height `h` is its own part of height `h`. -/
theorem heightPart_eq_self {h : ℤ} {v : EnhancedState D → ℚ}
    (hv : ∀ x, v x ≠ 0 → x.height = h) : heightPart D h v = v := by
  funext x
  rw [heightPart_apply]
  by_cases hx : x.height = h
  · rw [if_pos hx]
  · rw [if_neg hx]
    by_contra hne
    exact hx (hv x fun h0 => hne h0.symm)

/-- A chain supported on the generators of height `h` has no part of another height. -/
theorem heightPart_eq_zero {h k : ℤ} (hk : k ≠ h) {v : EnhancedState D → ℚ}
    (hv : ∀ x, v x ≠ 0 → x.height = h) : heightPart D k v = 0 := by
  funext x
  rw [heightPart_apply]
  by_cases hx : x.height = k
  · rw [if_pos hx]
    by_contra hne
    exact hk (hx.symm.trans (hv x hne))
  · rw [if_neg hx]
    rfl

/-- Every chain is the sum of its parts of the heights of the generators. -/
theorem sum_heightPart (v : EnhancedState D → ℚ) :
    ∑ h ∈ Finset.univ.image (fun x : EnhancedState D => x.height), heightPart D h v = v := by
  classical
  funext x
  rw [Finset.sum_apply]
  simp only [heightPart_apply]
  rw [Finset.sum_ite_eq (Finset.univ.image fun x : EnhancedState D => x.height) x.height
    fun _ => v x, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ x))]

/-- **Lee's differential is homogeneous of degree one for the homological grading**: the
differential of the part of a chain of height `h` is the part of height `h + 1` of its
differential. -/
theorem leeDifferential_heightPart (h : ℤ) (v : EnhancedState D → ℚ) :
    leeDifferential D (heightPart D h v) = heightPart D (h + 1) (leeDifferential D v) := by
  funext y
  show ∑ x, heightPart D h v x * (leeIncidence D x y : ℚ) =
    if y.height = h + 1 then ∑ x, v x * (leeIncidence D x y : ℚ) else 0
  have hinc : ∀ x : EnhancedState D, leeIncidence D x y ≠ 0 → y.height = x.height + 1 :=
    fun x hx => EnhancedState.height_of_cubeIncidence_ne_zero hx
  by_cases hy : y.height = h + 1
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [heightPart_apply]
    by_cases hx : x.height = h
    · rw [if_pos hx]
    · have h0 : leeIncidence D x y = 0 := by
        by_contra hne
        have := hinc x hne
        omega
      rw [h0]
      norm_num
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [heightPart_apply]
    by_cases hx : x.height = h
    · have h0 : leeIncidence D x y = 0 := by
        by_contra hne
        exact hy (hx ▸ hinc x hne)
      rw [h0]
      norm_num
    · rw [if_neg hx, zero_mul]

/-- The parts of a cycle of Lee's complex are cycles. -/
theorem heightPart_mem_ker (h : ℤ) {v : EnhancedState D → ℚ}
    (hv : v ∈ LinearMap.ker (leeDifferential D)) :
    heightPart D h v ∈ LinearMap.ker (leeDifferential D) := by
  rw [LinearMap.mem_ker] at hv ⊢
  rw [leeDifferential_heightPart, hv, map_zero]

/-- The part of height `h` of the cycles of Lee's complex. -/
def heightPartKer (D : PD) (h : ℤ) :
    LinearMap.ker (leeDifferential D) →ₗ[ℚ] LinearMap.ker (leeDifferential D) :=
  ((heightPart D h).comp (LinearMap.ker (leeDifferential D)).subtype).codRestrict
    (LinearMap.ker (leeDifferential D)) fun z => heightPart_mem_ker h z.2

/-- The projection of the homology of Lee's complex onto its part of height `h`: the class of a
cycle goes to the class of its part of height `h`. -/
def leeHomologyPart (D : PD) (h : ℤ) : LeeHomology D →ₗ[ℚ] LeeHomology D :=
  Submodule.mapQ _ _ (heightPartKer D h) (by
    rintro ⟨z, hz⟩ hb
    obtain ⟨w, hw⟩ := hb
    refine ⟨heightPart D (h - 1) w, ?_⟩
    rw [leeDifferential_heightPart, sub_add_cancel]
    exact congrArg (heightPart D h) hw)

theorem leeHomologyPart_mk (h : ℤ) (z : LinearMap.ker (leeDifferential D)) :
    leeHomologyPart D h (Submodule.Quotient.mk z : LeeHomology D) =
      (Submodule.Quotient.mk (heightPartKer D h z) : LeeHomology D) :=
  rfl

/-- A class of the homology of Lee's complex has homological degree `i` exactly when it is the
class of a cycle supported on the generators `v` with `|v| - n₋ = i`. -/
theorem mem_leeHomologyDegree_iff (o : D.Orientation) (i : ℤ) (x : LeeHomology D) :
    x ∈ leeHomologyDegree D o i ↔ ∃ z : LinearMap.ker (leeDifferential D),
      (∀ y, (z : EnhancedState D → ℚ) y ≠ 0 →
        y.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = x := by
  have key : x ∈ leeHomologyDegree D o i ↔ ∃ z : LinearMap.ker (leeDifferential D),
      z ∈ (Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) '' {y | y.height -
        ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i})).submoduleOf
          (LinearMap.ker (leeDifferential D)) ∧
      (Submodule.Quotient.mk z : LeeHomology D) = x :=
    Submodule.mem_map
  rw [key]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  show (z : EnhancedState D → ℚ) ∈ Submodule.span ℚ (Pi.basisFun ℚ (EnhancedState D) ''
    {y | y.height - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) = i}) ↔ _
  rw [Module.Basis.mem_span_image]
  constructor
  · intro hz y hy
    exact hz (by simpa [Finsupp.mem_support_iff] using hy)
  · intro hz y hy
    exact hz y (by simpa [Finsupp.mem_support_iff] using hy)

/-- The projection onto the part of height `h` takes its values in the classes of homological
degree `h - n₋`. -/
theorem leeHomologyPart_mem (o : D.Orientation) (h : ℤ) (x : LeeHomology D) :
    leeHomologyPart D h x ∈ leeHomologyDegree D o
      (h - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [mem_leeHomologyDegree_iff]
  refine ⟨heightPartKer D h z, fun y hy => ?_, rfl⟩
  have hy' : heightPart D h (z : EnhancedState D → ℚ) y ≠ 0 := hy
  rw [heightPart_apply] at hy'
  by_cases hh : y.height = h
  · rw [hh]
  · rw [if_neg hh] at hy'
    exact absurd rfl hy'

/-- The projection onto the part of height `i + n₋` fixes the classes of homological degree
`i`. -/
theorem leeHomologyPart_of_mem (o : D.Orientation) {i : ℤ} {x : LeeHomology D}
    (hx : x ∈ leeHomologyDegree D o i) :
    leeHomologyPart D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) x = x := by
  obtain ⟨z, hz, rfl⟩ := (mem_leeHomologyDegree_iff o i x).1 hx
  rw [leeHomologyPart_mk]
  congr 1
  exact Subtype.ext (heightPart_eq_self fun y hy => by have := hz y hy; omega)

/-- The projection onto the part of another height kills the classes of homological degree
`i`. -/
theorem leeHomologyPart_of_mem_of_ne (o : D.Orientation) {i h : ℤ}
    (hh : h ≠ i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)) {x : LeeHomology D}
    (hx : x ∈ leeHomologyDegree D o i) : leeHomologyPart D h x = 0 := by
  obtain ⟨z, hz, rfl⟩ := (mem_leeHomologyDegree_iff o i x).1 hx
  rw [leeHomologyPart_mk]
  have h0 : heightPartKer D h z = 0 :=
    Subtype.ext (heightPart_eq_zero hh fun y hy => by have := hz y hy; omega)
  rw [h0]
  rfl

/-- Every class of the homology of Lee's complex is the sum of its parts of the heights of the
generators. -/
theorem sum_leeHomologyPart (x : LeeHomology D) :
    ∑ h ∈ Finset.univ.image (fun y : EnhancedState D => y.height), leeHomologyPart D h x = x := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [leeHomologyPart_mk]
  have hsum : ∑ h ∈ Finset.univ.image (fun y : EnhancedState D => y.height),
      heightPartKer D h z = z := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact sum_heightPart (z : EnhancedState D → ℚ)
  conv_rhs => rw [← hsum]
  exact (map_sum (Submodule.mkQ _) _ _).symm

/-- **The homological grading of Lee homology.**  The homology of Lee's complex of an oriented
diagram is the direct sum of its parts in the homological degrees. -/
theorem isInternal_leeHomologyDegree (D : PD) (o : D.Orientation) :
    DirectSum.IsInternal (leeHomologyDegree D o) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hker : (⨆ j, ⨆ (_ : j ≠ i), leeHomologyDegree D o j) ≤ LinearMap.ker
        (leeHomologyPart D (i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))) := by
      refine iSup_le fun j => iSup_le fun hj y hy => ?_
      rw [LinearMap.mem_ker]
      exact leeHomologyPart_of_mem_of_ne o (fun e => hj (by omega)) hy
    rw [← leeHomologyPart_of_mem o hx]
    exact LinearMap.mem_ker.1 (hker hx')
  · rw [eq_top_iff]
    intro x _
    rw [← sum_leeHomologyPart x]
    exact Submodule.sum_mem _ fun h _ => Submodule.mem_iSup_of_mem _ (leeHomologyPart_mem o h x)

end KhovanovB
