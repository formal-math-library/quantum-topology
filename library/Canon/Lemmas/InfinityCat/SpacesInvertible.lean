import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Homotopy equivalences are invertible edges of the infinity-category of spaces

## Main results

* `InfinityCat.isInvertibleEdge_ofNerve`: a homotopy equivalence of Kan complexes gives an
  invertible edge of the infinity-category of spaces.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

variable {X Y : Kan.{u}}

/-- A homotopy gives an edge of the mapping object with the same ends. -/
theorem exists_sHomEdge_of_homotopy {f g : X ⟶ Y} (H : SSet.Homotopy f.hom g.hom) :
    ∃ e : (sHom X Y) _⦋1⦌,
      (sHom X Y).δ 1 e = homEquiv' X Y f ∧ (sHom X Y).δ 0 e = homEquiv' X Y g := by
  let e : Functor.HomObj X.obj Y.obj (coyoneda.obj (op (op ⦋1⦌))) :=
    { app := fun c θ => ↾fun x => H.h.app c (x, stdSimplex.objEquiv.symm θ.unop)
      naturality := fun {c c'} φ θ => by
        ext x
        exact NatTrans.naturality_apply H.h φ
          ((x, stdSimplex.objEquiv.symm θ.unop) : (X.obj ⊗ Δ[1] : SSet.{u}).obj c) }
  refine ⟨e, Functor.functorHom_ext fun c θ => ?_, Functor.functorHom_ext fun c θ => ?_⟩
  · ext x
    refine Eq.trans ?_ (congrArg (fun φ : X.obj ⟶ Y.obj => φ.app c x) H.h₀)
    exact congrArg (fun t => H.h.app c (x, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (0 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)
  · ext x
    refine Eq.trans ?_ (congrArg (fun φ : X.obj ⟶ Y.obj => φ.app c x) H.h₁)
    exact congrArg (fun t => H.h.app c (x, t)) (SSet.stdSimplex.ext (n := 1) _ _ fun i => by
      change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (θ.unop.toOrderHom i) = (1 : Fin 2)
      generalize θ.unop.toOrderHom i = j
      fin_cases j
      rfl)

/-- A homotopy equivalence of Kan complexes gives an invertible edge of the infinity-category of
spaces. -/
theorem isInvertibleEdge_ofNerve (f : X ⟶ Y) (hf : IsHomotopyEquivalence f.hom) :
    SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u}
      ((ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ := hf
  have : SSet.KanComplex X.obj := X.property
  have : SSet.KanComplex Y.obj := Y.property
  obtain ⟨Hs⟩ := SSet.KanHomotopy.homotopy_symm ⟨H⟩
  obtain ⟨Hs'⟩ := SSet.KanHomotopy.homotopy_symm ⟨H'⟩
  obtain ⟨s, hs⟩ := exists_sHomEdge_of_homotopy (f := 𝟙 X) (g := f ≫ ObjectProperty.homMk g) Hs
  obtain ⟨t, ht⟩ :=
    exists_sHomEdge_of_homotopy (f := 𝟙 Y) (g := ObjectProperty.homMk g ≫ f) Hs'
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_homotopies f (ObjectProperty.homMk g)
    s hs.1 hs.2 t ht.1 ht.2
  exact he ▸ ⟨I.ofEq rfl⟩

end InfinityCat

end
