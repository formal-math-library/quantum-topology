/-
The lattice of the formal quantum group by the defects of its iterated comultiplications is the
Drinfeld lattice.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.DrinfeldLattice
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalPowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Defect
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TensorExponential

/-!
# The Drinfeld lattice of the formal quantum group

The iterated comultiplications of the formal quantum group into the legs of a set `T` go to the
official iterated coproducts, followed by the counit in the other legs.  So the defects of the two
algebras agree, and so do the lattices of the elements whose defects are divisible.

## Main statements

* `Published2.Links.FormalUh.legsComul_eq`: the iterated comultiplications.
* `Published2.Links.FormalUh.defect_eq`: the defects.
* `Published2.Links.FormalUh.map_defectLattice`: the lattices.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Published2.Links.FormalUh

open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)
open Export (iteratedComul drinfeldLattice)
open Export.DrinfeldLattice (gMap qMap strongLattice)
open Published2.Links.DrinfeldLattice (legSum)

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i) {n : ℕ}

/-- An element in one factor. -/
theorem power_mulSingle (l : Fin n) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    power n hd (Export.DrinfeldLattice.pure k (Pi.mulSingle l (equiv hd x))) =
      tensorLeg C.toOther.a d l x := by
  rw [← legHom_equiv hd, ← powerHom_powerIncl hd]
  rfl

/-- The exponential of a multiple of the sum of `H i` over some factors. -/
theorem tensorMk_expSeries_sum (c : k) (i : I) (s : Finset (Fin n)) :
    tensorMk C.toOther.a d (expSeries (k := k) (c • ∑ j ∈ s, inLeg j (freeH i))) =
      power n hd (Export.DrinfeldLattice.pure k fun j => if j ∈ s then
        equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (expSeries (k := k) (c • freeH i)))
          else 1) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, smul_zero, expSeries_zero_eq_one, map_one, Finset.notMem_empty,
      if_false]
    refine Eq.symm ((congrArg _ ?_).trans (map_one (power n hd)))
    exact (congrArg _ (PiTensorProduct.one_def (R := k⟦X⟧)).symm).trans (map_one _)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, smul_add, tensorMk_expSeries_add, ih]
    · have e : tensorMk C.toOther.a d (expSeries (k := k) (c • inLeg a (freeH i))) =
          tensorLeg C.toOther.a d a
            (Canon.FormalQuantumGroup.mk C.toOther.a d (expSeries (k := k) (c • freeH i))) := by
        rw [tensorLeg_mk, Canon.legSeries, mapAlgHom_expSeries_apply, map_smul]
      rw [e, ← power_mulSingle hd, ← map_mul, Export.DrinfeldLattice.pure_mul_pure]
      congr 2 with j
      by_cases hj : j = a
      · subst hj
        simp [ha]
      · simp [hj]
    · exact (commute_of_mem_legsAlgebra (Finset.disjoint_singleton_left.2 ha)
        (Subalgebra.smul_mem _ (inLeg_mem_legsAlgebra (Finset.mem_singleton_self a) _) _)
        (Subalgebra.smul_mem _ (sum_mem fun j hj => inLeg_mem_legsAlgebra hj _) _)).map
          (relConst d C.toOther.a)

/-- The values of the iterated comultiplications on the generators. -/
theorem legsComul_generators {w : List I} (h : IsStandardData C.toOther d w) (T : Finset (Fin n))
    (i : I) :
    h.legsComul T (E C.toOther.a d i) = power n hd (legSum T
        (UhB.K k C (halfParameter k) i : UhB k C (halfParameter k))
        (UhB.E k C (halfParameter k) i) 1) ∧
      h.legsComul T (F C.toOther.a d i) = power n hd (legSum T 1 (UhB.F k C (halfParameter k) i)
        (((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) :
          UhB k C (halfParameter k))) ∧
      h.legsComul T (H C.toOther.a d i) =
        power n hd (legSum T 1 (UhB.H k C (halfParameter k) i) 1) := by
  classical
  have hC : ∀ (l : Fin n) (x : Free I k), tensorMk C.toOther.a d (PowerSeries.C (inLeg l x)) =
      tensorLeg C.toOther.a d l (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C x)) :=
    fun l x => by rw [tensorLeg_mk, legSeries_C_apply]
  have hE : equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C (freeE i))) =
    UhB.E k C (halfParameter k) i := equiv_E hd i
  have hF : equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C (freeF i))) =
    UhB.F k C (halfParameter k) i := equiv_F hd i
  have hH : equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d (PowerSeries.C (freeH i))) =
    UhB.H k C (halfParameter k) i := equiv_H hd i
  have hK : equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
    (expSeries (k := k) (half d i • freeH i))) = _ := equiv_K hd i
  have hK' : equiv hd (Canon.FormalQuantumGroup.mk C.toOther.a d
      (expSeries (k := k) (-half d i • freeH i))) =
        (((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ) :
          UhB k C (halfParameter k)) := by
    rw [neg_smul, ← smul_neg]
    exact equiv_K_inv hd i
  refine ⟨?_, ?_, ?_⟩
  · rw [E, IsStandardData.legsComul_mk, Canon.HAdic.extend_apply_C, legsComulSymbol_freeE, map_sum,
      legSum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, tensorMk_expSeries_sum hd, hC, ← power_mulSingle hd, ← map_mul,
      Export.DrinfeldLattice.pure_mul_pure]
    congr 2 with j
    by_cases hj : j = l
    · subst hj
      simp [hE]
    · simp [hj, hK, ite_and]
  · rw [F, IsStandardData.legsComul_mk, Canon.HAdic.extend_apply_C, legsComulSymbol_freeF, map_sum,
      legSum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, show -(half d i • ∑ j ∈ T with l < j, inLeg j (freeH i)) =
      -half d i • ∑ j ∈ T with l < j, inLeg j (freeH (k := k) i) from (neg_smul _ _).symm,
      tensorMk_expSeries_sum hd, hC, ← power_mulSingle hd, ← map_mul,
      Export.DrinfeldLattice.pure_mul_pure]
    congr 2 with j
    by_cases hj : j = l
    · subst hj
      simp [hF]
    · rcases lt_or_gt_of_ne hj with hlt | hlt
      · simp [hj, hlt, hlt.not_gt]
      · simp only [hK', Finset.mem_filter, hlt, and_true, Pi.mul_apply, Pi.mulSingle_eq_of_ne hj,
          one_mul, hj, if_false, hlt.not_gt]
  · rw [H, IsStandardData.legsComul_mk, Canon.HAdic.extend_apply_C, legsComulSymbol_freeH, map_sum,
      map_sum, legSum, map_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hC, ← power_mulSingle hd]
    congr 2 with j
    by_cases hj : j = l
    · subst hj
      simp [hH]
    · simp [hj]

/-- The iterated comultiplications into the legs of `T` are the official iterated coproducts with
the counit in the other legs. -/
theorem legsComul_eq {w : List I} (h : IsStandardData C.toOther d w) (T : Finset (Fin n))
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    h.legsComul T x = power n hd (gMap (UhB.counit k C (halfParameter k)) T
      (iteratedComul k C (halfParameter k) n (equiv hd x))) := by
  have := isAdicComplete_tensorPower (a := C.toOther.a) (d := d) (n := n)
  have e : (h.legsComul T).comp (equiv hd).symm.toAlgHom = (power n hd).toAlgHom.comp
      ((gMap (UhB.counit k C (halfParameter k)) T).comp
        (iteratedComul k C (halfParameter k) n)) := by
    obtain hg := fun i => Published2.Links.DrinfeldLattice.gMap_iteratedComul (k := k) (C := C)
      (t := halfParameter k) T i
    refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
    · simp only [AlgHom.comp_apply]
      change h.legsComul T ((equiv hd).symm (UhB.E k C (halfParameter k) i)) = power n hd _
      rw [(hg i).1, ← (legsComul_generators hd h T i).1, ← equiv_E hd, AlgEquiv.symm_apply_apply]
    · simp only [AlgHom.comp_apply]
      change h.legsComul T ((equiv hd).symm (UhB.F k C (halfParameter k) i)) = power n hd _
      rw [(hg i).2.1, ← (legsComul_generators hd h T i).2.1, ← equiv_F hd,
        AlgEquiv.symm_apply_apply]
    · simp only [AlgHom.comp_apply]
      change h.legsComul T ((equiv hd).symm (UhB.H k C (halfParameter k) i)) = power n hd _
      rw [(hg i).2.2, ← (legsComul_generators hd h T i).2.2, ← equiv_H hd,
        AlgEquiv.symm_apply_apply]
  have e' := DFunLike.congr_fun e (equiv hd x)
  rwa [AlgHom.comp_apply, show (equiv hd).symm.toAlgHom (equiv hd x) = x from
    (equiv hd).symm_apply_apply x] at e'

/-- The defects agree. -/
theorem defect_eq {w : List I} (h : IsStandardData C.toOther d w) (S : Finset (Fin n))
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    h.defect S x = power n hd (Export.DrinfeldLattice.defect (UhB.counit k C (halfParameter k))
      (iteratedComul k C (halfParameter k)) S (equiv hd x)) := by
  rw [IsStandardData.defect_apply]
  refine Canon.subsetDefect_eq_of_sum_powerset (f := fun S => power n hd
    (Export.DrinfeldLattice.defect (UhB.counit k C (halfParameter k))
      (iteratedComul k C (halfParameter k)) S (equiv hd x))) fun U _ => ?_
  rw [legsComul_eq hd h, ← Export.DrinfeldLattice.sum_powerset_qMap, map_sum]
  rfl

/-- An element has divisible defects when its image does. -/
theorem mem_defectLattice_iff_equiv {w : List I} (h : IsStandardData C.toOther d w)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    x ∈ h.defectLattice ↔ equiv hd x ∈ drinfeldLattice k C (halfParameter k) := by
  rw [← Published2.Links.DrinfeldLattice.strongLattice_eq_drinfeldLattice,
    Export.DrinfeldLattice.mem_strongLattice, IsStandardData.mem_defectLattice_iff]
  refine forall_congr' fun n => forall_congr' fun S => ?_
  rw [defect_eq hd h, Export.DrinfeldLattice.mem_multiples]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(power n hd).symm y, (power n hd).injective ?_⟩
    rw [hy, map_smul, AlgEquiv.apply_symm_apply]
  · rintro ⟨y, hy⟩
    exact ⟨power n hd y, by rw [hy, map_smul]⟩

/-- The lattice of elements with divisible defects is the Drinfeld lattice. -/
theorem map_defectLattice {w : List I} (h : IsStandardData C.toOther d w) :
    h.defectLattice.map (equiv hd).toLinearMap = drinfeldLattice k C (halfParameter k) := by
  ext y
  obtain ⟨x, rfl⟩ := (equiv hd).surjective y
  rw [← mem_defectLattice_iff_equiv hd h]
  exact (equiv hd).injective.mem_set_image

end Published2.Links.FormalUh
