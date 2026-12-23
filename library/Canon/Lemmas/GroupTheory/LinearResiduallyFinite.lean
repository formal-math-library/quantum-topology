/-
Finitely generated linear groups are residually finite.
-/
import Canon.Lemmas.GroupRing.ResidualFinite
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Malcev's theorem on finitely generated linear groups

A finitely generated group with an injective representation by matrices over a commutative ring
is residually finite: the entries of the generators and their inverses generate a finitely
generated ring, which is residually finite.

## Main results

* `Group.exists_finiteType_matrix`: a finitely generated matrix group lives over a finitely
  generated subring.
* `Group.residuallyFinite_of_injective_matrix`.
-/

namespace Group

variable {G R ι : Type*} [Group G] [Group.FG G] [CommRing R] [Fintype ι] [DecidableEq ι]

/-- A finitely generated group of matrices over a commutative ring lives over a finitely generated
subring: the entries of the generators and of their inverses generate one. -/
theorem exists_finiteType_matrix (f : G →* Matrix ι ι R) :
    ∃ (A : Subalgebra ℤ R) (f' : G →* Matrix ι ι A), Algebra.FiniteType ℤ A ∧
      ∀ g i j, (f' g i j : R) = f g i j := by
  classical
  obtain ⟨S, hS⟩ := Group.FG.out (G := G)
  let T : Set R := Set.range (fun x : S × ι × ι => f x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : S × ι × ι => f (x.1 : G)⁻¹ x.2.1 x.2.2)
  let A := Algebra.adjoin ℤ T
  have hft : Algebra.FiniteType ℤ A :=
    (Subalgebra.fg_iff_finiteType _).1
      (Subalgebra.fg_def.2 ⟨T, (Set.finite_range _).union (Set.finite_range _), rfl⟩)
  -- all entries lie in the ring of the entries of the generators
  have hA : ∀ g i j, f g i j ∈ A := by
    suffices ∀ g, ∀ i j, f g i j ∈ A ∧ f g⁻¹ i j ∈ A from fun g i j => (this g i j).1
    intro g
    refine Subgroup.closure_induction (p := fun g _ => ∀ i j, f g i j ∈ A ∧ f g⁻¹ i j ∈ A)
      (fun s hs i j => ⟨Algebra.subset_adjoin (Or.inl ⟨(⟨s, hs⟩, i, j), rfl⟩),
        Algebra.subset_adjoin (Or.inr ⟨(⟨s, hs⟩, i, j), rfl⟩)⟩)
      ?_ ?_ (fun a _ h i j => ⟨(h i j).2, by simpa using (h i j).1⟩)
      (hS ▸ Subgroup.mem_top g)
    · intro i j
      rw [inv_one, and_self, map_one, Matrix.one_apply]
      split_ifs
      exacts [one_mem A, zero_mem A]
    · intro a b _ _ ha hb i j
      rw [mul_inv_rev, map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply]
      exact ⟨sum_mem fun k _ => mul_mem (ha i k).1 (hb k j).1,
        sum_mem fun k _ => mul_mem (hb i k).2 (ha k j).2⟩
  let f' : G →* Matrix ι ι A :=
    { toFun := fun g => Matrix.of fun i j => ⟨f g i j, hA g i j⟩
      map_one' := by
        ext i j
        simp only [map_one, Matrix.of_apply, Matrix.one_apply]
        split_ifs <;> rfl
      map_mul' := fun a b => by
        ext i j
        simp [Matrix.mul_apply] }
  exact ⟨A, f', hft, fun g i j => rfl⟩

/-- **Malcev.** A finitely generated group of matrices over a commutative ring is residually
finite. -/
theorem residuallyFinite_of_injective_matrix (f : G →* Matrix ι ι R)
    (hf : Function.Injective f) : ResiduallyFinite G := by
  classical
  obtain ⟨A, f', hft, hff'⟩ := exists_finiteType_matrix f
  refine residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  have hne : f' g ≠ 1 := fun h => hg (hf (Matrix.ext fun i j => by
    have h' := congrArg (fun m : Matrix ι ι A => ((m i j : A) : R)) h
    rw [map_one]
    simp only [hff', Matrix.one_apply] at h' ⊢
    split_ifs at h' ⊢ <;> simpa using h'))
  obtain ⟨i, j, hij⟩ : ∃ i j, f' g i j - (1 : Matrix ι ι A) i j ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext fun i j => sub_eq_zero.1 (h i j))
  obtain ⟨I, hI, hnotI⟩ := GroupRing.exists_finite_quotient_notMem A hij
  let φ : G →* Matrix ι ι (A ⧸ I) :=
    ((Ideal.Quotient.mk I).mapMatrix (m := ι)).toMonoidHom.comp f'
  refine ⟨φ.toHomUnits.ker, Subgroup.finiteIndex_ker _, fun h => hnotI ?_⟩
  have h1 : φ g = 1 := congrArg Units.val (MonoidHom.mem_ker.1 h)
  have h2 := congrFun (congrFun h1 i) j
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  refine h2.trans ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end Group
