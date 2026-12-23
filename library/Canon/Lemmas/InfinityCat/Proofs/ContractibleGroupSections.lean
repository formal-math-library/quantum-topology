import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.InfinityCat.Proofs.RelativeNerveSectionsEquivalence
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Sections of contractible diagrams of simplicial groups are connected

A simplicial abelian group in which every simplex without faces is the face `0` of one with no
other face fills all spheres.  So the sections of the relative nerve of a diagram of such groups
are connected.

## Main results

* `DerivedGeometry.trivialFibrations_toUnit_of_faceless_fillers`
* `InfinityCat.Monadicity.subsingleton_π₀_groupSections`
-/

universe u

open CategoryTheory Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

/-- **A simplicial group in which faceless simplices are faces fills all spheres.** -/
theorem trivialFibrations_toUnit_of_faceless_fillers (A : SimplicialObject AddCommGrpCat.{u})
    (h : ∀ (n : ℕ) (x : A _⦋n⦌), HasNoFaces (A := A) x →
      ∃ y : A _⦋n + 1⦌, A.δ 0 y = x ∧ ∀ j : Fin (n + 2), j ≠ 0 → A.δ j y = 0) :
    trivialFibrations (toUnit (A ⋙ forget AddCommGrpCat : SSet.{u})) := by
  refine (trivialFibrations_toUnit_iff_boundary _).2 fun n s => ?_
  cases n with
  | zero => exact ⟨SSet.const (0 : A _⦋0⦌), by ext⟩
  | succ n =>
    let x : Fin (n + 2) → A _⦋n⦌ := fun j => yonedaEquiv (boundary.ι j ≫ s)
    have hx : IsSphere x := by
      cases n with
      | zero => trivial
      | succ m =>
        intro i j hij
        have e : stdSimplex.δ i ≫ boundary.ι j.succ ≫ s =
            stdSimplex.δ j ≫ boundary.ι i.castSucc ≫ s := by
          rw [← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ s) ((cancel_mono (∂Δ[m + 1 + 1].ι)).1 ?_)
          rw [Category.assoc, Category.assoc, boundary.ι_ι, boundary.ι_ι]
          exact stdSimplex.{u}.δ_comp_δ hij
        have e' := congrArg yonedaEquiv e
        rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e'
        exact e'
    obtain ⟨y, hy⟩ := exists_horn_eq (hx.isHorn 0)
    have hr : HasNoFaces (A := A) (x 0 - A.δ 0 y) := hasNoFaces_sub hx hy
    obtain ⟨z, hz₀, hz⟩ := h n _ hr
    refine ⟨yonedaEquiv.symm (y + z), boundary.hom_ext fun j => yonedaEquiv.injective ?_⟩
    rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    refine (map_add (A.δ j).hom y z).trans ?_
    change A.δ j y + A.δ j z = x j
    by_cases hj : j = 0
    · subst hj
      rw [hz₀, add_sub_cancel]
    · rw [hy j hj, hz j hj, add_zero]

end DerivedGeometry

namespace InfinityCat.Monadicity

variable {I : Type u} [SmallCategory I]

/-- **Sections of a diagram of contractible simplicial groups are connected.** -/
theorem subsingleton_π₀_groupSections (F : I ⥤ SimplicialObject AddCommGrpCat.{u})
    (h : ∀ (i : I) (n : ℕ) (x : (F.obj i) _⦋n⦌), DerivedGeometry.HasNoFaces (A := F.obj i) x →
      ∃ y : (F.obj i) _⦋n + 1⦌, (F.obj i).δ 0 y = x ∧
        ∀ j : Fin (n + 2), j ≠ 0 → (F.obj i).δ j y = 0) :
    Subsingleton (SSet.π₀ (mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj
      (F ⋙ (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u}))))) := by
  let G : I ⥤ SSet.{u} := F ⋙ (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{u})
  let P : I ⥤ SSet.{u} := (Functor.const I).obj Δ[0]
  let α : G ⟶ P :=
    { app := fun i => toUnit (G.obj i) ≫ (stdSimplex.isTerminalObj₀.from _)
      naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hα : ∀ i, HigherCat.IsWeakEquivalence (α.app i) := fun i =>
    HigherCat.isWeakEquivalence_of_rlp_monomorphisms (by
      intro A B f hf
      refine ⟨fun {a b} sq => ?_⟩
      have : HasLiftingProperty f (toUnit (G.obj i)) :=
        DerivedGeometry.trivialFibrations_toUnit_of_faceless_fillers (F.obj i) (h i) f hf
      have sq' : CommSq a f (toUnit (G.obj i)) (toUnit B) := ⟨toUnit_unique _ _⟩
      exact ⟨⟨{ l := sq'.lift, fac_left := sq'.fac_left
                fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩)
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
      toUnit_unique _ _⟩⟩
  have hP : ∀ i, SSet.KanComplex (P.obj i) := fun _ =>
    SSet.kanComplex_of_trivialFibrations_toUnit (K := (Δ[0] : SSet.{u}))
      (MorphismProperty.rlp_of_isIso _ _)
  have : ∀ (i : I) (k : SimplexCategoryᵒᵖ), Subsingleton ((P.obj i).obj k) := fun _ k =>
    ⟨fun a b => SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))⟩
  have : Subsingleton (SSet.π₀ (mapOver (𝟙 (nerve I)) (Export.relativeNerve.proj P))) :=
    ⟨fun x y => by
      obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective x
      obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective y
      exact congrArg SSet.π₀.mk (Subtype.ext
        (hom_ext s.2 t.2 fun _ _ => Subsingleton.elim _ _))⟩
  exact subsingleton_π₀_sections
    (fun i => DerivedGeometry.kanComplex_simplicialAddCommGrp (F.obj i)) hP hα (𝟙 _)

end InfinityCat.Monadicity

end
