/-
Fully faithful maps of simplicial sets reflect isomorphic vertices.
-/
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.CompactIso

/-!
# Fully faithful maps reflect isomorphic vertices

## Main results

* `AdditionalLemmas.nonempty_hoIso_of_fullyFaithful`: vertices with isomorphic images under a fully
  faithful map of simplicial sets are isomorphic.
* `AdditionalLemmas.eq_of_nonempty_hoIso_discrete`: in a discrete simplicial set only equal vertices are
  isomorphic.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet

namespace AdditionalLemmas

/-- If composition with `f : X ⟶ Y` induces a fully faithful functor from the homotopy category of
the simplicial set of maps `Δ[0] ⟶ X` to that of maps `Δ[0] ⟶ Y`, then vertices of `X` whose images
are isomorphic in the homotopy category of `Y` are isomorphic in that of `X`. -/
theorem nonempty_hoIso_of_fullyFaithful {X Y : SSet.{u}} (f : X ⟶ Y) (hf : (hoEHomMap Δ[0] f).Full)
    (hf' : (hoEHomMap Δ[0] f).Faithful) {x x' : X _⦋0⦌}
    (h : Nonempty ((hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) x) ≅
      (hoFunctor.obj.equiv Y).symm (f.app (op ⦋0⦌) x'))) :
    Nonempty ((hoFunctor.obj.equiv X).symm x ≅ (hoFunctor.obj.equiv X).symm x') := by
  have hback : ∀ z : X _⦋0⦌, X.fromEHomStdSimplexZero.app (op ⦋0⦌)
      (X.toEHomStdSimplexZero.app (op ⦋0⦌) z) = z := fun z =>
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (toEHomStdSimplexZero_fromEHomStdSimplexZero X)
  have hc : ∀ z : X _⦋0⦌, (eHomWhiskerLeft SSet Δ[0] f).app (op ⦋0⦌)
      (X.toEHomStdSimplexZero.app (op ⦋0⦌) z) =
        Y.toEHomStdSimplexZero.app (op ⦋0⦌) (f.app (op ⦋0⦌) z) := fun z =>
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (toEHomStdSimplexZero_comp_eHomWhiskerLeft f)
  obtain ⟨e⟩ := nonempty_hoIso_map Y.toEHomStdSimplexZero h
  have e' : (hoEHomMap Δ[0] f).obj ((hoFunctor.obj.equiv _).symm
        (X.toEHomStdSimplexZero.app (op ⦋0⦌) x)) ≅
      (hoEHomMap Δ[0] f).obj ((hoFunctor.obj.equiv _).symm
        (X.toEHomStdSimplexZero.app (op ⦋0⦌) x')) :=
    eqToIso (congrArg (hoFunctor.obj.equiv _).symm (hc x)) ≪≫ e ≪≫
      eqToIso (congrArg (hoFunctor.obj.equiv _).symm (hc x')).symm
  have := nonempty_hoIso_map X.fromEHomStdSimplexZero ⟨(hoEHomMap Δ[0] f).preimageIso e'⟩
  rwa [hback, hback] at this

/-- In the discrete simplicial set on `A` only equal vertices are isomorphic in the homotopy
category. -/
theorem eq_of_nonempty_hoIso_discrete {A : Type u} {a b : A}
    (h : Nonempty ((hoFunctor.obj.equiv ((Functor.const SimplexCategoryᵒᵖ).obj A)).symm a ≅
      (hoFunctor.obj.equiv ((Functor.const SimplexCategoryᵒᵖ).obj A)).symm b)) : a = b := by
  let f : (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ nerve (Discrete A) :=
    { app := fun _ => ↾fun x => (Functor.const _).obj (Discrete.mk x)
      naturality := fun _ _ _ => rfl }
  obtain ⟨e⟩ := (nonempty_hoIso_nerve_iff (Discrete.mk a) (Discrete.mk b)).1
    (nonempty_hoIso_map f h)
  exact Discrete.eq_of_hom e.hom

end AdditionalLemmas
