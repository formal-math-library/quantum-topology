/-
The knot complex with the roles of the two levels exchanged.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap

/-!
# Exchanging the two levels of a knot complex

When the basis element `[x, a]` at the level `(a, a + A x)` is renamed `[x, a + A x]`, the full
knot complex becomes that of a knot complex with the Maslov grading `M - 2 A` and the Alexander
grading `-A`, whose first level is the second one of the old complex.  For a doubly pointed
diagram this exchanges the basepoints.

## Main results

* `KnotFloer.KnotComplex.swap`: the exchanged complex.
* `KnotFloer.levelShift_comp_infinityDifferential`: the renaming is a chain map.
-/

noncomputable section

namespace KnotFloer

open Finsupp

variable {G : Type*}

/-- The renaming `[x, a] ↦ [x, a + A x]` of the basis of the full complex. -/
def levelShift (A : G → ℤ) : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
  lmapDomain (ZMod 2) (ZMod 2) fun p => (p.1, p.2 + A p.1)

/-- The renaming of a basis element. -/
theorem levelShift_single (A : G → ℤ) (p : G × ℤ) (c : ZMod 2) :
    levelShift A (single p c) = single (p.1, p.2 + A p.1) c := by
  simp [levelShift]

/-- Renamings by opposite gradings are inverse to each other. -/
theorem levelShift_comp_neg (A B : G → ℤ) (h : ∀ x, B x = -A x) :
    levelShift A ∘ₗ levelShift B = LinearMap.id := by
  refine lhom_ext_one fun p => ?_
  simp [levelShift, h]

/-- Renaming commutes with the powers of `U`. -/
theorem infinityShift_comp_levelShift (A : G → ℤ) (s : ℤ) :
    infinityShift G s ∘ₗ levelShift A = levelShift A ∘ₗ infinityShift G s := by
  refine lhom_ext_one fun p => ?_
  simp [levelShift, infinityShift, sub_add_eq_add_sub]

namespace KnotComplex

variable (C : KnotComplex G)

/-- The differential over `F₂[U]` of the exchanged complex: a term `U ^ k · y` of the differential
of `x` becomes `U ^ (k + A x - A y) · y`. -/
def swapDifferential : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
  linearCombination _ fun x => (C.differential (single x 1)).sum fun y f =>
    f.support.sum fun m => single y (MvPolynomial.monomial
      (single 0 ((m 0 : ℤ) + C.alexander x - C.alexander y).toNat) (f.coeff m))

/-- The monomials of the exchanged differential. -/
theorem exists_of_mem_support_swapDifferential {x y : G} {m : Fin 1 →₀ ℕ}
    (h : m ∈ (C.swapDifferential (single x 1) y).support) :
    ∃ m' ∈ (C.differential (single x 1) y).support,
      (m 0 : ℤ) = (m' 0 : ℤ) + C.alexander x - C.alexander y := by
  classical
  simp only [swapDifferential, linearCombination_single, one_smul, Finsupp.sum] at h
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨z, -, h⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum h)
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨m', hm', h⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum h)
  by_cases hz : z = y
  · subst hz
    rw [single_eq_same] at h
    obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset h)
    refine ⟨m', hm', ?_⟩
    have := C.alexander_differential x z m' hm'
    simp only [single_eq_same]
    omega
  · rw [single_eq_of_ne (Ne.symm hz)] at h
    simp at h

/-- The renaming carries the differential of the full complex to the exchanged one. -/
theorem levelShift_comp_infinityDifferential' :
    levelShift C.alexander ∘ₗ infinityDifferential C.differential =
      infinityDifferential C.swapDifferential ∘ₗ levelShift C.alexander := by
  classical
  refine lhom_ext_one fun p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, levelShift_single, infinityDifferential_single,
    infinityDifferential_single]
  simp only [swapDifferential, linearCombination_single, one_smul]
  conv_lhs => rw [← Finsupp.sum_single (C.differential (single p.1 1))]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (C.differential (single p.1 1) y)]
  simp only [← Finsupp.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.singleAddHom_apply, toInfinity_single_monomial, levelShift_single]
  refine congrArg (fun q => single q _) (Prod.ext rfl ?_)
  have := C.alexander_differential p.1 y m hm
  simp only [single_eq_same]
  omega

/-- The exchanged differential squares to zero. -/
theorem swapDifferential_sq : C.swapDifferential ∘ₗ C.swapDifferential = 0 := by
  refine infinityDifferential_injective (lhom_ext_one fun p => ?_)
  have hd : ∀ v, levelShift C.alexander (infinityDifferential C.differential v) =
      infinityDifferential C.swapDifferential (levelShift C.alexander v) := fun v =>
    LinearMap.congr_fun C.levelShift_comp_infinityDifferential' v
  obtain ⟨v, hv⟩ : ∃ v, levelShift C.alexander v = single p 1 :=
    ⟨single (p.1, p.2 - C.alexander p.1) 1, by simp [levelShift_single]⟩
  have hzero : infinityDifferential C.differential (infinityDifferential C.differential v) = 0 :=
    LinearMap.congr_fun C.infinityDifferential_sq v
  rw [infinityDifferential_comp, LinearMap.comp_apply, ← hv, ← hd, ← hd, hzero, map_zero, hv,
    infinityDifferential_single, LinearMap.zero_apply, map_zero]

/-- The knot complex with the two levels exchanged: the Maslov grading is `M - 2 A` and the
Alexander grading `-A`. -/
def swap : KnotComplex G where
  differential := C.swapDifferential
  maslov x := C.maslov x - 2 * C.alexander x
  alexander x := -C.alexander x
  finite_generator := C.finite_generator
  differential_sq := C.swapDifferential_sq
  maslov_differential x y m hm := by
    obtain ⟨m', hm', e⟩ := C.exists_of_mem_support_swapDifferential hm
    have := C.maslov_differential x y m' hm'
    omega
  alexander_differential x y m hm := by
    obtain ⟨m', -, e⟩ := C.exists_of_mem_support_swapDifferential hm
    omega

/-- The renaming carries the full complex to that of the exchanged complex. -/
theorem levelShift_comp_infinityDifferential :
    levelShift C.alexander ∘ₗ infinityDifferential C.differential =
      infinityDifferential C.swap.differential ∘ₗ levelShift C.alexander :=
  C.levelShift_comp_infinityDifferential'

/-- The renaming keeps the Maslov grading. -/
theorem infinityGrading_swap (x : G) (a : ℤ) :
    infinityGrading C.swap.maslov (x, a + C.alexander x) = infinityGrading C.maslov (x, a) := by
  simp only [infinityGrading, swap]
  ring

end KnotComplex

end KnotFloer

end
