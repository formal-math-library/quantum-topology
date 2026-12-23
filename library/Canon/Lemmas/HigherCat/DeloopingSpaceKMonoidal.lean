import Canon.HigherCat.GammaComplete
import Canon.HigherCat.KTuplyMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# The bar construction of a symmetric monoidal higher category is a delooping

Let `A` be a symmetric monoidal complete n-fold Segal space, a functor from Segal's category
`Γ`. Its bar construction `HigherCat.deloopingSpace A` has the levels of `A⟨0⟩`, which are
weakly contractible, behind a `0` in its first direction, and the levels of `A⟨1⟩` behind a
`1`. So it is an (n+1)-fold Segal space that is weakly discrete at its first place, complete in
the others, and has a weakly contractible space of objects: a monoidal complete n-fold Segal space
in delooped form. The symmetric monoidal higher category is in this way a monoidal one, the symmetry
being forgotten.

## Main definitions and results

* `HigherCat.IsSymmetricMonoidal.isWeakEquivalence_toUnit_deloopingSpace_obj`: the levels of the
  bar construction behind a `0` are weakly contractible.
* `HigherCat.isHybrid_one_deloopingSpace`,
  `HigherCat.IsSymmetricMonoidal.isJConnected_zero_deloopingSpace`: the bar construction is a
  1-hybrid and connected (n+1)-fold Segal space.
* `HigherCat.isKMonoidal_one_deloopingSpace`: it is a 1-monoidal complete n-fold Segal space in
  delooped form.
* `HigherCat.KTuplyMonoidalStructure.ofDelooping X hX`: a delooping `X` is a 1-tuply monoidal
  structure on the diagram of its levels with first index `1`.
-/

universe u

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Every level of the bar construction of a symmetric monoidal n-fold Segal space whose first
index is `0` is weakly contractible: it is a level of `A⟨0⟩`. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_toUnit_deloopingSpace_obj
    (hA : IsSymmetricMonoidal A) (L : Fin (n + 1) → SimplexCategory) (hL : L 0 = ⦋0⦌) :
    IsWeakEquivalence (toUnit ((deloopingSpace A).obj (op L))) := by
  have h : ∀ j : ℕ, j = 0 → IsWeakEquivalence
      (toUnit ((A.obj (j : SegalGamma)).obj (op fun i : Fin n => L i.succ))) := by
    rintro j rfl
    exact hA.isWeakEquivalence_toUnit_obj_zero _
  refine h (L 0).len ?_
  rw [hL]

/-- The bar construction of a symmetric monoidal complete n-fold Segal space is a 1-hybrid
(n+1)-fold Segal space: it is weakly discrete at its first place, where its levels are weakly
contractible, and complete at the other places, where its slices are slices of the values of the
functor. -/
theorem isHybrid_one_deloopingSpace (hA : IsSymmetricMonoidalComplete A) :
    IsHybrid 1 (deloopingSpace A) := by
  have kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K) :=
    fun m K => (hA.2 m).2.1 K.unop
  have hz : ∀ k x : Fin (n + 1) → SimplexCategory, (freezeFunctor 0 k).obj x 0 = ⦋0⦌ := by
    intro k x
    rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl]
  refine ⟨hA.1.isNFoldSegal_deloopingSpace kA, fun k => kA _ _, fun i hi k => ?_, fun j hj => ?_⟩
  · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 (fun h : i = 0 => by subst h; simp at hi)
    have e : (fun j : Fin n => zeroAfter i'.succ k j.succ) = zeroAfter i' fun j => k j.succ := by
      funext j
      simp only [zeroAfter, Fin.succ_lt_succ_iff]
    refine isCompleteSegalSpace_slice_succ_joinFirst (SegalGamma.ofSimplex ⋙ A) i' _ ?_
    rw [e]
    exact (hA.2 _).2.2 i' _
  · obtain rfl : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    refine (satisfiesSC_iff_isWeakEquivalence _ 0).2 fun k => ⟨⟨PUnit, ?_⟩, fun x => ?_⟩
    · refine ⟨discreteHomEquiv.symm fun _ => PUnit.unit, IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_⟩
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hA.1.isWeakEquivalence_toUnit_deloopingSpace_obj _ (hz k _)
    · refine IsWeakEquivalence.of_comp_right
        (hA.1.isWeakEquivalence_toUnit_deloopingSpace_obj _ (hz k x)) ?_
      rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hA.1.isWeakEquivalence_toUnit_deloopingSpace_obj _ (hz k _)

/-- The bar construction of a symmetric monoidal n-fold Segal space is connected. -/
theorem IsSymmetricMonoidal.isJConnected_zero_deloopingSpace (hA : IsSymmetricMonoidal A) :
    IsJConnected 0 (deloopingSpace A) := fun i hi k => by
  obtain rfl : i = 0 := Fin.ext hi
  exact hA.isWeakEquivalence_toUnit_deloopingSpace_obj _ (by
    rw [freezeFunctor_obj_apply, if_neg (lt_irrefl _), if_pos rfl])

/-- The bar construction of a symmetric monoidal complete n-fold Segal space is a 1-monoidal
complete n-fold Segal space in delooped form. -/
theorem isKMonoidal_one_deloopingSpace (hA : IsSymmetricMonoidalComplete A) :
    IsKMonoidal 1 0 (deloopingSpace A) := by
  refine ⟨isHybrid_one_deloopingSpace hA, fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  exact hA.1.isJConnected_zero_deloopingSpace

/-- A 1-monoidal complete n-fold Segal space in delooped form `X` is a 1-tuply monoidal
structure on the n-uple simplicial space of its levels `(1, a_1, …, a_n)`: the delooping is `X`
and the re-indexing is the identity. -/
def KTuplyMonoidalStructure.ofDelooping (X : NUpleSimplicialSpace.{u} (1 + n))
    (hX : IsKMonoidal 1 0 X) : KTuplyMonoidalStructure 1 ((shiftIndexFunctor 1 n).op ⋙ X) where
  delooping := X
  isKMonoidal := hX
  shiftIso := Iso.refl _

end HigherCat
