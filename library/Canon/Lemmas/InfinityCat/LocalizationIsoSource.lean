import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Localisations and isomorphisms of their sources

A localisation preceded by an isomorphism of simplicial sets is a localisation at the inverse
image of the class.

## Main results

* `InfinityCat.isLocalizationAt_iso_comp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  Opposite SSet

namespace InfinityCat

open LocalizationExistence in
/-- A localisation preceded by an isomorphism is a localisation. -/
theorem isLocalizationAt_iso_comp {X Y L : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {S : X _⦋1⦌ → Prop} {T : Y _⦋1⦌ → Prop} (e : X ≅ Y)
    (h : ∀ x, T (e.hom.app _ x) ↔ S x) {i : Y ⟶ L} (hi : IsLocalizationAt T i) :
    IsLocalizationAt S (e.hom ≫ i) := by
  refine ⟨fun s hs => hi.1 _ ((h s).2 hs), fun E hE => ?_⟩
  obtain ⟨hfull, hfaith, hess⟩ := hi.2 E hE
  have := isEquivalence_hoFunctor_pre (E := E) (isEquivalence_of_isIso e.hom)
  have hQ : (hoFunctor.map ((pre (e.hom ≫ i)).app E)).toFunctor =
      (hoFunctor.map ((pre i).app E)).toFunctor ⋙ (hoFunctor.map ((pre e.hom).app E)).toFunctor := by
    rw [MonoidalClosed.pre_map]; simp
  rw [hQ]
  refine ⟨CategoryTheory.Functor.Full.comp _ _, CategoryTheory.Functor.Faithful.comp _ _,
    fun G => ?_⟩
  let G₀ := diagramVertex (e.inv ≫ homOfVertex G)
  have hG : (hoFunctor.map ((pre e.hom).app E)).toFunctor.obj (hoObj G₀) = hoObj G :=
    congrArg hoObj ((pre_app_diagramVertex e.hom (e.inv ≫ homOfVertex G)).trans
      ((congrArg diagramVertex (e.hom_inv_id_assoc _)).trans (diagramVertex_homOfVertex_eq G)))
  have hG₀ : (∀ y, T y → E.IsInvertibleEdge ((homOfVertex G₀).app _ y)) ↔
      ∀ x, S x → E.IsInvertibleEdge ((homOfVertex G).app _ x) := by
    rw [homOfVertex_diagramVertex_eq]
    refine ⟨fun H x hx => ?_, fun H y hy => H _ ((h _).1 ?_)⟩
    · exact (congrArg (fun f : X ⟶ E => f.app (op ⦋1⦌) x)
        (e.hom_inv_id_assoc (homOfVertex G))) ▸ H _ ((h x).2 hx)
    · exact (congrArg (fun f : Y ⟶ Y => T (f.app (op ⦋1⦌) y)) e.inv_hom_id).mpr hy
  rw [← hG₀, ← hess G₀]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, ⟨m⟩⟩
    exact ⟨A, ⟨(hoFunctor.map ((pre e.hom).app E)).toFunctor.preimageIso
      (m ≪≫ eqToIso hG.symm)⟩⟩
  · rintro ⟨A, ⟨m⟩⟩
    exact ⟨A, ⟨(hoFunctor.map ((pre e.hom).app E)).toFunctor.mapIso m ≪≫ eqToIso hG⟩⟩

end InfinityCat
