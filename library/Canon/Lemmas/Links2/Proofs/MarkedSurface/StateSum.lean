/-
State sums of diagrams on a marked surface and the official skein algebra.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.Lamination
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BangleBasis

/-!
# State sums in the skein algebra

The proofs assign to a diagram on a marked surface its state sum, a combination of irreducible
diagrams found by resolving all crossings.  Officially the diagram has a class in the skein algebra.
The state sum stands for this class: the same combination of the official classes of its diagrams
is the class of the original diagram, and no other combination of irreducible diagrams does this.

## Main definitions and results

* `Published2.Links.MarkedSurface.classValue`: the class of a combination of diagrams;
* `Published2.Links.MarkedSurface.classValue_value`: the state sum has the class of the diagram;
* `Published2.Links.MarkedSurface.eq_value_iff`: it is the only combination of irreducible diagrams
  with this class, in the skein algebra of the proofs.
-/

noncomputable section

open Metric Set
open Canon.MarkedSurface (ClassModule ClassicalSkeinAlgebra CurveDiagram)
open MarkedSurface (SkeinAlgebra)

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} {D : CurveDiagram S}

/-- A loop without crossings that bounds a disc can be removed from the diagram it forms. -/
theorem isLoopRemoval_single {i : Fin D.numCurves} (hi : D.isArc i = false) {k : ℕ}
    (h : D.BoundsDisc i k) : (D.single i).IsLoopRemoval k (CurveDiagram.empty S) := by
  obtain ⟨f, hf, hcomp, hk⟩ := h
  have hopen : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (D.component i) := by
    rw [← hcomp, disjoint_image_iff hf.injective, disjoint_left]
    exact fun z h1 h2 => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from h1)) h2
  refine ⟨f, hf, by rw [CurveDiagram.image_single, hcomp], ?_, by rwa [CurveDiagram.image_single],
    hk, by
      rw [CurveDiagram.image_single, hcomp, sdiff_self]
      exact iUnion_eq_empty.2 fun i => Fin.elim0 i⟩
  rintro x hx
  obtain ⟨t, -, rfl⟩ := hcomp.le hx
  exact D.isTransverse.2.2.2.2.1 i t (by rw [hi]; trivial)

open Classical in
/-- The class of a curve of a diagram without crossings is its factor, for a loop around a disc with
at most one marked point, and a multiple by this factor otherwise. -/
theorem mk_single_eq (hD : D.IsCrossingless) (i : Fin D.numCurves) :
    ClassicalSkeinAlgebra.mk (D.single i) = D.curveFactor i *
      if D.IsTrivialLoop i then 1 else ClassicalSkeinAlgebra.mk (D.single i) := by
  cases hi : D.isArc i with
  | true =>
    rw [if_neg fun h => Bool.noConfusion (h.1.symm.trans hi), CurveDiagram.curveFactor, if_pos hi]
    split_ifs with h
    · obtain ⟨f, hf, hcomp, hk⟩ := h
      have hopen : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (D.component i) := by
        rw [← hcomp, disjoint_image_iff hf.injective, disjoint_left]
        exact fun z h1 h2 => (ne_of_lt (show ‖(z : ℂ)‖ < 1 from h1)) h2
      rw [Int.cast_zero, zero_mul]
      refine ClassicalSkeinAlgebra.mk_eq_zero_of_hasMonogon
        ⟨(0 : Fin 1), hi, hD.ends_eq_of_component_eq_circle hi hf hcomp,
          fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj, f, hf, hcomp, ?_⟩
      rw [ncard_eq_zero (Set.toFinite _)] at hk
      rw [CurveDiagram.image_single, disjoint_union_right]
      exact ⟨hopen, disjoint_iff_inter_eq_empty.2 hk⟩
    · rw [Int.cast_one, one_mul]
  | false =>
    rw [CurveDiagram.curveFactor, if_neg (by rw [hi]; decide)]
    by_cases h0 : D.BoundsDisc i 0
    · rw [if_pos h0, if_pos ⟨hi, .inl h0⟩,
        ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_zero (isLoopRemoval_single hi h0),
        ClassicalSkeinAlgebra.mk_empty_eq_one]
      simp
    · by_cases h1 : D.BoundsDisc i 1
      · rw [if_neg h0, if_pos h1, if_pos ⟨hi, .inr h1⟩,
          ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_one (isLoopRemoval_single hi h1),
          ClassicalSkeinAlgebra.mk_empty_eq_one]
        simp
      · rw [if_neg h0, if_neg h1, if_neg fun h => h.2.elim h0 h1, Int.cast_one, one_mul]

/-- The class of a diagram without crossings is its factor times the class of the diagram without
its trivial loops. -/
theorem mk_eq_of_isCrossingless (hD : D.IsCrossingless) :
    ClassicalSkeinAlgebra.mk D =
      (∏ i, D.curveFactor i) • ClassicalSkeinAlgebra.mk D.withoutTrivialLoops := by
  classical
  rw [CurveDiagram.mk_eq_prod_single, Finset.prod_congr rfl fun i _ => mk_single_eq hD i,
    Finset.prod_mul_distrib, zsmul_eq_mul, Int.cast_prod, CurveDiagram.withoutTrivialLoops,
    CurveDiagram.mk_select_eq_prod, Finset.prod_ite, Finset.prod_const_one, one_mul]
  congr 1
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ
    (Finset.univ.filter fun i => ¬D.IsTrivialLoop i) rfl, Finset.prod_map]
  rfl

/-- The class in the skein algebra of the proofs of a combination of diagrams. -/
def sumClasses (S : Canon.MarkedSurface) : ClassModule S →ₗ[ℤ] ClassicalSkeinAlgebra S :=
  Finsupp.linearCombination ℤ (Quot.lift ClassicalSkeinAlgebra.mk fun _ _ h =>
    ClassicalSkeinAlgebra.mk_eq_of_isIsotopic h)

/-- The state sum of a diagram has the class of the diagram in the skein algebra of the proofs. -/
theorem sumClasses_value (D : CurveDiagram S) :
    sumClasses S D.value = ClassicalSkeinAlgebra.mk D := by
  induction hn : D.crossingPoints.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    have hS := Canon.MarkedSurface.crossingCalculus S
    rcases D.crossingPoints.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hD := CurveDiagram.crossingPoints_eq_empty_iff.1 h
      rw [CurveDiagram.value_of_isCrossingless hD, mk_eq_of_isCrossingless hD]
      exact Finsupp.linearCombination_single _ _ _
    · obtain ⟨φ, DA, DB, h, h0, -⟩ := hS.exists_resolution_at hx Filter.univ_mem
      obtain ⟨hA, hB⟩ := hS.ncard_resolution h (h0 ▸ hx)
      rw [hS.value_eq_add h (h0 ▸ hx), map_add, ih _ (by omega) DA rfl, ih _ (by omega) DB rfl,
        ClassicalSkeinAlgebra.mk_eq_of_isResolution h]

/-- The official class of a combination of diagrams. -/
def classValue (S : Canon.MarkedSurface) :
    ClassModule S →ₗ[ℤ] SkeinAlgebra (S.marked : Set S.carrier) :=
  Finsupp.linearCombination ℤ (Quot.lift (fun D => SkeinAlgebra.mk _ D.image) fun _ _ h => by
    rw [← skeinHom_mk, ← skeinHom_mk, ClassicalSkeinAlgebra.mk_eq_of_isIsotopic h])

@[simp]
theorem classValue_single (D : CurveDiagram S) (n : ℤ) :
    classValue S (Finsupp.single (Quot.mk _ D) n) = n • SkeinAlgebra.mk _ D.image :=
  Finsupp.linearCombination_single _ _ _

/-- The two classes of a combination of diagrams correspond. -/
theorem skeinHom_sumClasses (x : ClassModule S) : skeinHom S (sumClasses S x) = classValue S x := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single c n =>
    obtain ⟨D, rfl⟩ := Quot.exists_rep c
    rw [classValue_single, ← skeinHom_mk, ← map_zsmul]
    exact congrArg _ (Finsupp.linearCombination_single _ _ _)

/-- **The state sum of a diagram has the official class of the diagram.** -/
theorem classValue_value (D : CurveDiagram S) :
    classValue S D.value = SkeinAlgebra.mk _ D.image := by
  rw [← skeinHom_sumClasses, sumClasses_value, skeinHom_mk]

/-- The combinations of irreducible diagrams. -/
def irreducibleSpan (S : Canon.MarkedSurface) : Submodule ℤ (ClassModule S) :=
  Submodule.span ℤ {x | ∃ K : CurveDiagram S, K.IsIrreducible ∧ Finsupp.single (Quot.mk _ K) 1 = x}

/-- The state sum is a combination of irreducible diagrams. -/
theorem value_mem_irreducibleSpan (D : CurveDiagram S) : D.value ∈ irreducibleSpan S := by
  induction hn : D.crossingPoints.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    have hS := Canon.MarkedSurface.crossingCalculus S
    rcases D.crossingPoints.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hD := CurveDiagram.crossingPoints_eq_empty_iff.1 h
      rw [CurveDiagram.value_of_isCrossingless hD, CurveDiagram.crossinglessValue]
      by_cases h0 : ∏ i, D.curveFactor i = 0
      · rw [h0, Finsupp.single_zero]
        exact zero_mem _
      have hirr : D.withoutTrivialLoops.IsIrreducible := by
        classical
        by_contra hne
        obtain ⟨i, ⟨hi, hd⟩ | hi⟩ := CurveDiagram.IsCrossingless.exists_trivial (hD.select _) hne
        · exact Finset.prod_ne_zero_iff.1 h0 _ (Finset.mem_univ _) ((if_pos hi).trans (if_pos hd))
        · exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem
            (Finset.univ.filter fun j => ¬D.IsTrivialLoop j) rfl i)).2 hi
      rw [← mul_one (∏ i, D.curveFactor i), ← smul_eq_mul, ← Finsupp.smul_single]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hirr, rfl⟩)
    · obtain ⟨φ, DA, DB, h, h0, -⟩ := hS.exists_resolution_at hx Filter.univ_mem
      obtain ⟨hA, hB⟩ := hS.ncard_resolution h (h0 ▸ hx)
      rw [hS.value_eq_add h (h0 ▸ hx)]
      exact add_mem (ih _ (by omega) DA rfl) (ih _ (by omega) DB rfl)

/-- **The state sum of a diagram is the only combination of irreducible diagrams with its class**,
unless a component of the surface is a sphere with one marked point. -/
theorem eq_value_iff (hS : ¬S.HasOncePuncturedSphereComponent) (D : CurveDiagram S)
    {x : ClassModule S} (hx : x ∈ irreducibleSpan S) :
    x = D.value ↔ sumClasses S x = ClassicalSkeinAlgebra.mk D := by
  refine ⟨fun h => h ▸ sumClasses_value D, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := Canon.MarkedSurface.exists_linearMap_mk_eq_value hS
  have key : ∀ y ∈ irreducibleSpan S, Φ (sumClasses S y) = y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K, hK, rfl⟩ := hy
      rw [show sumClasses S (Finsupp.single (Quot.mk _ K) 1) = ClassicalSkeinAlgebra.mk K from
        (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _), hΦ,
        CurveDiagram.value_of_isCrossingless hK.1, hK.crossinglessValue_eq]
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
    | smul a y _ hy => rw [map_smul, map_smul, hy]
  rw [← key x hx, h, hΦ]

end Published2.Links.MarkedSurface
