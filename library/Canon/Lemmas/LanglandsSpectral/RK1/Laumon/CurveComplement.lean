import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.ClassicalLanglands.CurveField.RiemannRoch

/-!
# The complement of a point on a smooth projective curve is affine

By Riemann–Roch a curve field has an element whose only pole is at a given place, and the locus
where that rational function is regular is the affine complement of the point.

Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tag 0A27.

## Main results

* `LanglandsSpectral.RankOne.exists_poleOnlyAt`: an element with a pole at one place only.
* `LanglandsSpectral.RankOne.exists_isAffineOpen_compl_singleton`: the affine complement.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands

namespace LanglandsSpectral.RankOne

/-- **An element of a curve field with a pole at one given place only.** -/
theorem exists_poleOnlyAt {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [IsCurveField k K] (x : Place k K) :
    ∃ t : K, t ∉ x.ring ∧ ∀ y : Place k K, y ≠ x → t ∈ y.ring := by
  set D : Place k K →₀ ℤ := Finsupp.single x ((genus k K : ℤ) + 1)
  have hchi := chi_divisorLattice D
  rw [chi, show degree D = (genus k K : ℤ) + 1 from Finsupp.sum_single_index rfl] at hchi
  have hnle : ¬H0 (divisorLattice D) ≤ H0 (regular : Place k K → Submodule k K) := fun hle => by
    have : Module.Finite k (H0 (regular : Place k K → Submodule k K)) :=
      isFiniteFamily_regular.1
    have := Submodule.finrank_mono hle
    rw [finrank_H0_regular] at this
    omega
  obtain ⟨t, ht, ht'⟩ := SetLike.not_le_iff_exists.1 hnle
  have hreg : ∀ y : Place k K, y ≠ x → t ∈ y.ring := fun y hy => by
    have := mem_H0.1 ht y
    rwa [divisorLattice, show D y = 0 from Finsupp.single_eq_of_ne hy, neg_zero,
      ordGE_zero] at this
  refine ⟨t, fun hx => ht' (mem_H0.2 fun y => ?_), hreg⟩
  rcases eq_or_ne y x with rfl | hy
  · exact hx
  · exact hreg y hy

/-- **The complement of a closed point of a smooth projective curve is a nonempty affine open.** -/
theorem exists_isAffineOpen_compl_singleton {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [IsIntegral X]
    (x : closedPoints X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Nonempty U ∧ (U : Set X) = {x.1}ᶜ := by
  let _ := functionFieldAlgebra f
  have := CurveBridge.isCurveField f
  obtain ⟨t, htx, ht⟩ := exists_poleOnlyAt (CurveBridge.toPlace f x)
  obtain ⟨U, hne, hU⟩ := CurveBridge.exists_opens_regular_iff f t
  refine ⟨U, CurveBridge.isAffineOpen_of_regular_iff f
    (IsAffineSet.transcendental_of_notMem htx) hU, hne, Set.ext fun p => ?_⟩
  rcases CurveBridge.eq_genericPoint_or_isClosed f p with rfl | hp
  · refine iff_of_true (((genericPoint_spec X).mem_open_set_iff U.2).2
      (by simpa using hne.elim fun w => ⟨w.1, w.2⟩)) fun h => ?_
    exact htx ((hU x).1 (h ▸ ((genericPoint_spec X).mem_open_set_iff U.2).2
      (by simpa using hne.elim fun w => ⟨w.1, w.2⟩)))
  · refine ⟨fun h e => htx (show t ∈ (CurveBridge.toPlace f x).ring from ?_),
      fun h => (hU ⟨p, hp⟩).2 (ht _ fun e => h (congrArg Subtype.val
        (CurveBridge.toPlace_injective f e)))⟩
    obtain rfl : (⟨p, hp⟩ : closedPoints X) = x := Subtype.ext e
    exact (hU _).1 h

end LanglandsSpectral.RankOne
