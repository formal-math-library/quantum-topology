import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects

/-!
# Fibres at strongly final vertices

A terminal object is a strongly final vertex of the nerve, and the fibre of a left fibration at
a strongly final vertex of its base is weakly equivalent to the total space: the contraction of
the base lifts.

## Main results

* `InfinityCat.isStronglyFinal_nerve_of_isTerminal`
* `SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat

/-- A terminal object is a strongly final vertex of the nerve. -/
theorem isStronglyFinal_nerve_of_isTerminal {C : Type u} [SmallCategory C] {X : C}
    (hX : IsTerminal X) : IsStronglyFinal (X := nerve C) (nerveEquiv.symm X) := by
  intro n σ hσ
  obtain _ | _ | n := n
  · rw [boundary_one_extension_iff]
    have hσ' : σ.app _ (boundaryVertex 0 1) = nerveEquiv.symm X := hσ
    rw [hσ']
    exact ⟨nerve.homEquiv.symm (hX.from _)⟩
  · rw [boundary_two_extension_iff]
    refine (nerve_nonempty_compStruct_iff _ _ _).2 ?_
    have hX' : IsTerminal (nerveEquiv (σ.app _ (boundaryVertex 1 (Fin.last 2)))) := by
      rw [hσ]
      exact hX
    exact hX'.hom_ext _ _
  · exact (existsUnique_boundary_extension_of_isCoskeletal (by omega) σ).exists

end InfinityCat

/-- A map out of a point is a monomorphism. -/
theorem SSet.mono_const_point {X : SSet.{u}} (x : X _⦋0⦌) :
    Mono (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) := by
  have : ∀ m, Mono ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app m) := fun m =>
    (mono_iff_injective _).2 fun a a' _ =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.mono_of_mono_app _

/-- In a left fibration over a simplicial set with a strongly final vertex, the inclusion of the
fibre at that vertex is a weak equivalence. -/
theorem SSet.leftFibrations.isWeakEquivalence_of_isPullback_isStronglyFinal {W X F : SSet.{u}}
    {p : W ⟶ X} (hp : SSet.leftFibrations p) {x : X _⦋0⦌} (hx : InfinityCat.IsStronglyFinal x)
    {i : F ⟶ W} {t : F ⟶ Δ[0]} (sq : IsPullback i t p (SSet.const x)) :
    HigherCat.IsWeakEquivalence i := by
  have := SSet.mono_const_point x
  have : Mono i := sq.mono_fst_of_mono
  obtain ⟨K, K₀, K₁, hK⟩ := hx.exists_contraction
  rw [SSet.yonedaEquiv_symm_zero] at hK
  obtain ⟨L, hL, hLi, hL₀⟩ := hp.exists_homotopy_lift i (p ▷ Δ[1] ≫ K) (fst F _ ≫ i) (𝟙 W)
    (by
      rw [Category.assoc, sq.w, ← comp_whiskerRight_assoc, sq.w, comp_whiskerRight_assoc, hK,
        comp_const, comp_const, comp_const])
    (by rw [ι₀_comp_assoc, K₀, Category.comp_id, Category.id_comp])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  have hr : (ι₁ ≫ L) ≫ p = stdSimplex.isTerminalObj₀.from W ≫ SSet.const x := by
    rw [Category.assoc, hL, ι₁_comp_assoc, K₁, comp_const, comp_const]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse i (sq.lift _ _ hr) ?_ ?_
  · refine congrArg _ (sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    rw [Category.assoc, sq.lift_fst, Category.id_comp, ← ι₁_comp_assoc, hLi, ι₁_fst_assoc]
  · rw [sq.lift_fst]
    exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (InfinityCat.homotopyOfCylinder L hL₀ rfl)).symm

end
