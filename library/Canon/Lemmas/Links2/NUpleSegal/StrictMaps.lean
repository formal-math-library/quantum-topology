import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Derived mapping spaces into injectively fibrant diagrams

Every diagram of simplicial sets is cofibrant in the injective model structure, so the strict
simplicial mapping space into an injectively fibrant diagram is a derived one. It is compared here
with the space of homotopy coherent natural transformations, by the bar resolution.

## Main results

* `Published2.NUpleSegal.isWeakEquivalence_precomp_iff`: precomposition is a weak homotopy
  equivalence of coherent mapping spaces exactly when it is one of strict mapping spaces.
-/

universe u

open CategoryTheory HigherCat Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

open CategoryTheory.SimplicialPresheaf (mappingSpace mappingSpacePrecomp injectiveFibrations)

namespace Published2.NUpleSegal

variable {D : Type} [SmallCategory D]

section BarMap

variable {A B : D ⥤ SSet.{u}}

/-- The naturality of a map of diagrams, on one simplex. -/
theorem app_app_map_app (f : A ⟶ B) {d d' : D} (h : d ⟶ d') {Δ : SimplexCategoryᵒᵖ}
    (x : (A.obj d).obj Δ) :
    (f.app d').app Δ ((A.map h).app Δ x) = (B.map h).app Δ ((f.app d).app Δ x) :=
  congrArg (fun g : A.obj d ⟶ B.obj d' => g.app Δ x) (f.naturality h)

/-- The map of bar resolutions of a map of diagrams. -/
def barMap (f : A ⟶ B) : coherentBar A ⟶ coherentBar B where
  app d :=
    { app := fun _ => ↾fun a => ⟨a.chain, (f.app _).app _ a.val, a.arrow⟩
      naturality := fun Δ Δ' θ => by
        refine ConcreteCategory.hom_ext _ _ fun a => ?_
        refine congrArg (fun x => (⟨_, x, _⟩ : coherentBar.Simplex B d Δ')) ?_
        exact (app_app_map_app f _ _).trans
          (congrArg ((B.map _).app Δ') (NatTrans.naturality_apply (f.app _) θ _)) }
  naturality _ _ _ := rfl

/-- The map of bar resolutions lies over the map of diagrams. -/
theorem barMap_counit (f : A ⟶ B) :
    barMap f ≫ coherentBar.counit B = coherentBar.counit A ≫ f := by
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun a => ?_)
  exact (app_app_map_app f _ _).symm

end BarMap

variable {A B : D ⥤ SSet.{0}}

/-- Natural transformations out of the bar resolution are coherent ones. -/
noncomputable def ofBar (A X : D ⥤ SSet.{0}) : mappingSpace (coherentBar A) X ≅ coherentNat A X :=
  NatIso.ofComponents (fun m => (SSet.yonedaEquiv.symm.trans
    (SimplicialPresheaf.homEquiv.trans
      (coherentBar.familyEquiv A X (SSet.stdSimplex.obj m.unop)).symm)).toIso) fun θ => by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (coherentBar.familyEquiv A X _).injective ?_
    refine ((coherentBar.familyEquiv A X _).apply_symm_apply _).trans ?_
    let ψ := SimplicialPresheaf.homEquiv (SSet.yonedaEquiv.symm x)
    refine Eq.trans ?_ (congrArg (fun χ => Functor.whiskerLeft (coherentBar A)
      ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map θ.unop)) ≫ χ)
        ((coherentBar.familyEquiv A X _).apply_symm_apply ψ)).symm
    refine Eq.trans (congrArg SimplicialPresheaf.homEquiv
      (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm) ?_
    exact SimplicialPresheaf.homEquiv_comp _ _

/-- Precomposition with a map is precomposition with the map of bar resolutions. -/
theorem precomp_barMap_ofBar (f : A ⟶ B) (X : D ⥤ SSet.{0}) :
    mappingSpacePrecomp (barMap f) X ≫ (ofBar A X).hom =
      (ofBar B X).hom ≫ coherentNat.precomp f X := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (coherentBar.familyEquiv A X _).injective ?_
  refine ((coherentBar.familyEquiv A X _).apply_symm_apply _).trans ?_
  let ψ := SimplicialPresheaf.homEquiv (SSet.yonedaEquiv.symm x)
  refine Eq.trans ?_ (congrArg (fun χ => Functor.whiskerRight (barMap f)
    (tensorRight (SSet.stdSimplex.obj m.unop)) ≫ χ)
      ((coherentBar.familyEquiv B X _).apply_symm_apply ψ)).symm
  refine Eq.trans (congrArg SimplicialPresheaf.homEquiv
    (SSet.yonedaEquiv_symm_comp x (mappingSpacePrecomp (barMap f) X)).symm) ?_
  exact SimplicialPresheaf.homEquiv_precomp _ _

/-- **Derived mapping spaces into an injectively fibrant diagram** are strict ones: precomposition
with a map is a weak homotopy equivalence of the spaces of coherent transformations exactly when it
is one of the strict mapping spaces. -/
theorem isWeakEquivalence_precomp_iff (f : A ⟶ B) {X : D ⥤ SSet.{0}}
    (hX : injectiveFibrations D (terminal.from X)) :
    IsWeakEquivalence (coherentNat.precomp f X) ↔ IsWeakEquivalence (mappingSpacePrecomp f X) := by
  let t : ∀ C : D ⥤ SSet.{0}, mappingSpace C X ⟶ coherentNat C X :=
    fun C => mappingSpacePrecomp (coherentBar.counit C) X ≫ (ofBar C X).hom
  have ht : ∀ C, IsWeakEquivalence (t C) := fun C =>
    (SimplicialPresheaf.isWeakEquivalence_mappingSpacePrecomp_of_app
      (coherentBar.isWeakEquivalence_counit_app C) hX).comp (isWeakEquivalence_of_isIso _)
  have e : mappingSpacePrecomp f X ≫ t A = t B ≫ coherentNat.precomp f X := by
    rw [Category.assoc, ← precomp_barMap_ofBar, ← Category.assoc, ← Category.assoc,
      ← SSet.KanHomotopy.mappingSpacePrecomp_comp, ← SSet.KanHomotopy.mappingSpacePrecomp_comp,
      barMap_counit]
  exact ⟨fun h => .of_comp_right (ht A) (e ▸ (ht B).comp h),
    fun h => .of_comp_left (ht B) (e ▸ h.comp (ht A))⟩

end Published2.NUpleSegal
