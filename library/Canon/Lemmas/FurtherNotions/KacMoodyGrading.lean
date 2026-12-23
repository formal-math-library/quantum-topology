import Mathlib.Algebra.CharZero.Infinite
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.KacMoody.FixedPoint.Torsion

/-!
# The degrees of the dot and of the crossing in Rouquier's 2-category of `sl₂`

In Rouquier's 2-category of `sl₂` over a field of characteristic zero the dot and the crossing are
not zero at any weight, so the degrees `2` and `-2` that its grading gives them are their only ones.

## Main results

* `FurtherNotions.KacMoody.exists_grading_sl2`: the grading, and the degrees of dots and crossings.
-/

noncomputable section

open CategoryTheory KacMoody PresentedBicategory
open KacMoody.FixedPoint (root coroot)

namespace FurtherNotions.KacMoody

variable (k : Type*) [Field k] [CharZero k] (lam : ℤ)

/-- The relations of Rouquier's 2-category of `sl₂` on two strands. -/
abbrev twoStrandRel : Submodule k (PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))) :=
  A.rel root coroot k (fun _ _ => 0) lam [(1, 0), (1, 0)] [(1, 0), (1, 0)]

/-- The identity of two strands is no relation. -/
theorem one_notMem_rel : 1 ∉ twoStrandRel k lam := by
  have h := FixedPoint.smul_one_notMem_rel k k lam [(1, 0), (1, 0)] (r := 1) (by simp)
  rwa [one_smul] at h

variable {k lam}

omit [CharZero k] in
/-- A common relation on two strands. -/
theorem mem_rel {ρ : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))}
    (h : ρ ∈ coreRel k root (fun _ _ => 0) lam [(1, 0), (1, 0)] [(1, 0), (1, 0)]) :
    ρ ∈ twoStrandRel k lam :=
  mem_ideal_of_mem (Or.inl h) (coreRel_subset_cells _ lam _ _ h)

variable (k lam)

/-- The crossing is no relation. -/
theorem cross_notMem_rel : gen k root lam [] (Gen.cross 0 0) [] ∉ twoStrandRel k lam := fun h => by
  have h₁ := mem_rel (k := k) (lam := lam) (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl⟩))))
  have h₂ := mul_mem_ideal_of_mem_cells' (gen_dot_mem_cells lam [] 0 [(1, 0)]) h
  have h₃ := mul_mem_ideal_of_mem_cells h (gen_dot_mem_cells lam [(1, 0)] 0 [])
  refine one_notMem_rel k lam ?_
  have h₄ := sub_mem (sub_mem h₂ h₃) h₁
  rwa [sub_sub_cancel] at h₄

/-- The dot on the right of two strands is no relation. -/
theorem dot_notMem_rel : gen k root lam [(1, 0)] (Gen.dot 0) [] ∉ twoStrandRel k lam := fun h => by
  have hτ := gen_cross_mem_cells (k := k) (α := root) (regEx := invReg coroot)
    (domEx := invDom coroot) (codEx := invCod coroot) lam [] 0 0 []
  have hd := gen_dot_mem_cells (k := k) (α := root) (regEx := invReg coroot)
    (domEx := invDom coroot) (codEx := invCod coroot) lam [] 0 [(1, 0)]
  have h₁ := mem_rel (k := k) (lam := lam)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, rfl, rfl⟩)))))
  have h₂ := mem_rel (k := k) (lam := lam) (Or.inl ⟨0, 0, rfl, rfl, rfl⟩)
  have h₃ := mul_mem_ideal_of_mem_cells' hτ (sub_mem (mul_mem_ideal_of_mem_cells h hτ) h₁)
  have h₄ := mul_mem_ideal_of_mem_cells h₂ hd
  refine cross_notMem_rel k lam ?_
  refine (congrArg (· ∈ twoStrandRel k lam) ?_).mpr (sub_mem h₄ h₃)
  simp only [KLRAlgebra.evalTwo, MvPolynomial.support_zero, Finset.sum_empty]
  noncomm_ring

omit [CharZero k] in
/-- A 2-morphism of Rouquier's 2-category of `sl₂` is a relation if it is zero. -/
theorem mem_rel_of_eq_zero {a b : PresentedBicategory k (act root) (Gen.reg (invReg coroot))
    (Gen.dom (invDom coroot)) (Gen.cod (invCod coroot))
    fun lam x y => coreRel k root (fun _ _ => 0) lam x y ∪ invRel k root coroot lam x y}
    {f g : a ⟶ b} {m : PreCell k (Letter (Fin 1)) (Gen (Fin 1) ℤ (InvGen coroot))}
    (hm : m ∈ cells k (act root) (Gen.reg (invReg coroot)) (Gen.dom (invDom coroot))
      (Gen.cod (invCod coroot)) a.as f.1 g.1) (h : Presented.cellOf f g m = 0) :
    m ∈ A.rel root coroot k (fun _ _ => 0) a.as f.1 g.1 := by
  rwa [Presented.cellOf_eq_cell hm, cell_eq_zero_iff] at h

/-- No dot of Rouquier's 2-category of `sl₂` is zero. -/
theorem dot_ne_zero : A.dot k root coroot (fun _ _ => 0) 0 lam ≠ 0 := fun h => by
  have h₀ := mem_rel_of_eq_zero k (a := mk lam) (b := mk (lam + root 0))
    (f := A.E k root coroot (fun _ _ => 0) 0 lam (lam + root 0) rfl)
    (g := A.E k root coroot (fun _ _ => 0) 0 lam (lam + root 0) rfl)
    (m := gen k root lam [] (Gen.dot 0) []) (gen_dot_mem_cells lam [] 0 []) h
  have h₁ := whisk_mem_ideal (a := lam) [(1, 0)] [] h₀
  refine dot_notMem_rel k lam ?_
  rwa [gen, whisk_ι] at h₁

/-- No crossing of Rouquier's 2-category of `sl₂` is zero. -/
theorem cross_ne_zero : A.cross k root coroot (fun _ _ => 0) 0 0 lam ≠ 0 := fun h =>
  cross_notMem_rel k lam (mem_rel_of_eq_zero k (a := mk lam) (b := mk (lam + root 0 + root 0))
    (f := A.E k root coroot (fun _ _ => 0) 0 lam (lam + root 0) rfl ≫
      A.E k root coroot (fun _ _ => 0) 0 (lam + root 0) (lam + root 0 + root 0) rfl)
    (g := (A.E k root coroot (fun _ _ => 0) 0 lam (lam + root 0) rfl ≫
      A.E k root coroot (fun _ _ => 0) 0 (lam + root 0) (lam + root 0 + root 0) rfl) ≫
        eqToHom (congrArg (A.obj k root coroot (fun _ _ => 0)) (add_right_comm lam _ _)))
    (m := gen k root lam [] (Gen.cross 0 0) []) (Presented.gen_cross_mem_cells_E 0 0 lam) h)

/-- **The grading of Rouquier's 2-category of `sl₂`**: a dot has the degree `2` and a crossing the
degree `-2`, at every weight, and no other degree. -/
theorem exists_grading_sl2 :
    ∃ G : Bicategory.Grading (A k root coroot fun _ _ => 0), ∀ (lam : ℤ) (n : ℤ),
      (A.dot k root coroot (fun _ _ => 0) 0 lam ∈ G.deg _ _ n ↔ n = 2) ∧
        (A.cross k root coroot (fun _ _ => 0) 0 0 lam ∈ G.deg _ _ n ↔ n = -2) := by
  let D : QuantumGroup.CartanDatum (Fin 1) :=
    ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => Nat.one_pos, fun _ _ => rfl⟩
  let G := A.grading k root coroot (fun _ _ => 0) D (fun _ _ => rfl) (fun _ => rfl)
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have hd : ∀ lam, A.dot k root coroot (fun _ _ => 0) 0 lam ∈ G.deg _ _ 2 := fun lam => by
    rw [A.dot_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_dot_mem_homogeneousPart D coroot (invDeg D coroot) lam [] 0
      [])
  have hc : ∀ lam, A.cross k root coroot (fun _ _ => 0) 0 0 lam ∈ G.deg _ _ (-2) := fun lam => by
    rw [A.cross_eq_cell]
    exact mk_mem_grading_deg _ _ _ (gen_cross_mem_homogeneousPart D coroot (invDeg D coroot) lam []
      0 0 [])
  refine ⟨G, fun lam n => ⟨⟨fun h => ?_, fun h => h ▸ hd lam⟩, ⟨fun h => ?_, fun h => h ▸ hc lam⟩⟩⟩
  · by_contra hn
    exact dot_ne_zero k lam (Bicategory.Grading.eq_zero_of_mem_of_mem hn h (hd lam))
  · by_contra hn
    exact cross_ne_zero k lam (Bicategory.Grading.eq_zero_of_mem_of_mem hn h (hc lam))

end FurtherNotions.KacMoody

end
