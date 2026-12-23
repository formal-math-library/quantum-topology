/-
Irreducible flat SU(2)-connections on a closed surface of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Partner
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology

/-!
# Irreducible classes in genus two

## Main result

* `FurtherTheory.Faithful.nonempty_irrTotal`: there are irreducible flat `SU(2)`-connections on a
  closed surface of genus two.
-/

open FlatConnection Matrix QuantumRep.SUn
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.Faithful

/-- There are irreducible representations of the surface group of genus two in `SU(2)`. -/
theorem nonempty_irreducibleRep : Nonempty (IrreducibleRep 2 2 0) := by
  let a : specialUnitaryGroup (Fin 2) ℂ := ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let b : specialUnitaryGroup (Fin 2) ℂ := ⟨!![0, 1; -1, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨?_, by simp [det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let t : Tuple 2 2 := fun x => if x.1 = x.2 then a else b
  have ht : IsIrreducible t := by
    refine ⟨two_pos, eq_bot_or_eq_top_of_centraliser two_pos t fun k hk => ?_⟩
    have ha : a.1 * k.1 = k.1 * a.1 := congrArg Subtype.val (hk (0, 0)).symm
    have hb : b.1 * k.1 = k.1 * b.1 := congrArg Subtype.val (hk (0, 1)).symm
    obtain ⟨c, hc⟩ : ∃ c : ℂ, k.1 = c • 1 := by
      by_contra! h
      have h1 := congrFun₂ (commute_of_commute h ha hb) 0 1
      simp only [a, b, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val] at h1
      norm_num [Complex.ext_iff] at h1
    refine Subgroup.mem_center_iff.2 fun x => Subtype.ext ?_
    simp only [Submonoid.coe_mul, hc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  have hr : FreeGroup.lift t (FreeGroup.mk (surfaceWord 2)) = (specialUnitaryCentre 2 0).1 := by
    rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod]
    simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, map_commutatorElement, FreeGroup.lift_apply_of]
    have h : (specialUnitaryCentre 2 0).1 = 1 := Subtype.ext specialUnitaryCentre_two_zero
    rw [h]
    change ⁅a, b⁆ * ⁅b, a⁆ = 1
    rw [← commutatorElement_inv, inv_mul_cancel]
  obtain ⟨ρ, -⟩ := exists_tuple_eq ht hr
  exact ⟨ρ⟩

/-- The circle bundle over the irreducible classes is not empty. -/
theorem nonempty_irrTotal (Q : QuantumModuli 2 2 0) : Nonempty (IrrTotal Q) := by
  obtain ⟨ρ⟩ := nonempty_irreducibleRep
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective ρ.toModuli.1
  exact ⟨⟨p, hp ▸ ρ.toModuli.2⟩⟩

end FurtherTheory.Faithful

end
