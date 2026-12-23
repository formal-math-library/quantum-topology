import Canon.Lemmas.InfinityCat.DerivedCategory.TStructure
import Canon.Lemmas.InfinityCat.RightComplete.Cover

/-!
# The right orthogonal of the complexes without homology in negative degrees

If maps into a loop of `y` from the objects without homology in negative degrees are zero, so is
the cover of the loop, which is an isomorphism on cohomology in degrees at most `0`.  So the loop
has no cohomology there and `y` has no homology in positive degrees.

## Main results

* `InfinityCat.rightOrthogonal_derivedGE`: the right orthogonal is `derivedLE A 0`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

open DerivedHo RightCompleteness

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An object that receives only the zero map from the objects without cohomology above `k` has
no cohomology in degrees at most `k`. -/
theorem isGE_complexOf_of_subsingleton_hom [IsGrothendieckAbelian.{w} A] (k : ℤ)
    (y : (derivedInfinityCategory A) _⦋0⦌)
    (h : ∀ x ∈ connectiveTo A k, Subsingleton (hoObj x ⟶ hoObj y)) :
    (complexOf y).IsGE (k + 1) := by
  obtain ⟨e, he, hy⟩ := exists_cover.{w} k y
  let e' : Edge ((derivedInfinityCategory A).δ 1 e) y := Edge.mk e rfl hy
  obtain ⟨hx, hiso⟩ := (cover_iff k e').1 he
  have hsub := h _ hx
  refine (CochainComplex.isGE_iff _ _).2 fun i hi => ?_
  have := hiso i (by omega)
  obtain ⟨g, hg⟩ := (toHomotopy A).map_surjective
    (0 : (toHomotopy A).obj (hoObj ((derivedInfinityCategory A).δ 1 e)) ⟶
      (toHomotopy A).obj (hoObj y))
  let m := (homologyAt A i).map (Truncated.HomotopyCategory.homMk e'.toTruncated)
  have hzero : m = 0 := by
    refine (congrArg (homologyAt A i).map
      (@Subsingleton.elim _ hsub (Truncated.HomotopyCategory.homMk e'.toTruncated) g)).trans ?_
    exact (congrArg (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) i).map hg).trans
      (Functor.map_zero _ _ _)
  rw [HomologicalComplex.exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  have h0 : 𝟙 ((homologyAt A i).obj (Truncated.HomotopyCategory.mk y)) = 0 :=
    (IsIso.inv_hom_id m).symm.trans ((congrArg (inv m ≫ ·) hzero).trans comp_zero)
  let F := (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) i).app (complexOf y)
  exact ((IsZero.iff_id_eq_zero _).2 h0 |>.of_iso F.symm).eq_of_src _ _

/-- The right orthogonal of the objects without homology in negative degrees consists of those
without homology in positive degrees, when cofibres are mapping cones and every object is a
suspension. -/
theorem rightOrthogonal_derivedGE [IsGrothendieckAbelian.{w} A] (hA : HasConeCofibres A)
    (hloop : ∀ y, ∃ y', IsSuspension (derivedInfinityCategory A) y' y) :
    rightOrthogonal (derivedInfinityCategory A) (derivedGE A 0) = derivedLE A 0 := by
  ext y
  refine ⟨fun hy => ?_, fun hy x hx y' h => ?_⟩
  · obtain ⟨y', h⟩ := hloop y
    have hy' : (complexOf y').IsGE 1 := isGE_complexOf_of_subsingleton_hom.{w} 0 y' fun x hx =>
      hy x ((mem_derivedGE_iff x 0 0 neg_zero).2 hx) y' h
    exact (mem_derivedLE_iff y 0 0 neg_zero).2
      ((isGE_complexOf_iff_of_isSuspension hA h (zero_add 1)).2 hy')
  · refine subsingleton_hom_of_mem (n := 0) (m := -1) (by omega) hx ?_
    exact (mem_derivedLE_iff y' (-1) 1 rfl).2
      ((isGE_complexOf_iff_of_isSuspension hA h (zero_add 1)).1
        ((mem_derivedLE_iff y 0 0 neg_zero).1 hy))

end InfinityCat

end
