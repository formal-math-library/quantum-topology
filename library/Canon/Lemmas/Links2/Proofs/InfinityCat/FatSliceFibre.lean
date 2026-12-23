import Canon.InfinityFoundations.MappingSpace
import Canon.Lemmas.InfinityCat.MappingSpaces.FatSliceFibre

/-!
# The fibres of the fat slice and the mapping spaces

The map `InfinityCat.altSliceOver.ofHomSpace` from the mapping space `Map(a, y)` to the fat slice
over `y` lands in the fibre over `a`. As a map to this fibre it is the inverse of the official
identification `InfinityFoundations.fatSliceOverFibreToMapSpace` of the fibre with `Map(a, y)`.

## Main results

* `Published2.Links.InfinityCat.toFibre_comp`, `Published2.Links.InfinityCat.comp_toFibre`: the
  two maps are inverse to each other.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits

namespace Published2.Links.InfinityCat

open _root_.InfinityCat InfinityFoundations

variable {W Z : SSet.{u}}

/-- A simplex of a simplicial set, read in the cylinder of a map to the fat slice. -/
theorem whiskerRight_eval {t : Δ[0] ⟶ W} (f : Z ⟶ altSliceOver t) {n : SimplexCategoryᵒᵖ}
    (z : Z.obj n) :
    ((yonedaEquiv (n := n.unop)).symm z ▷ Δ[0] ▷ Δ[1]) ≫ (f ▷ Δ[0] ▷ Δ[1]) ≫ altSliceOver.eval t =
      (f.app n z).1.1 := by
  ext d ⟨⟨s, y⟩, e⟩
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
  change (f.app d (Z.map φ.op z)).1.1.app d ((stdSimplex.objEquiv.symm (𝟙 _), y), e) = _
  rw [NatTrans.naturality_apply f]
  exact congrArg (fun s ↦ (f.app n z).1.1.app d ((s, y), e))
    (congrArg stdSimplex.objEquiv.symm (Category.id_comp φ))

/-- The simplices of arrows that a map to the fat slice over a vertex gives: its cylinder, with the
factors exchanged. -/
theorem comp_fatSliceOverArrow {t : Δ[0] ⟶ W} (f : Z ⟶ altSliceOver t) :
    f ≫ fatSliceOverArrow t =
      curry (lift (lift (snd Δ[1] Z) (stdSimplex.isTerminalObj₀.from _)) (fst _ _) ≫
        (f ▷ Δ[0] ▷ Δ[1]) ≫ altSliceOver.eval t) := by
  ext n z
  change yonedaEquiv (curry (prismOver n.unop ≫ (f.app n z).1.1)) = _
  have h : ∀ g : Z ⟶ (ihom Δ[1]).obj W, g.app n z =
      yonedaEquiv ((yonedaEquiv (n := n.unop)).symm z ≫ g) := fun g => by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine Eq.trans (congrArg yonedaEquiv ?_) (h _).symm
  rw [← curry_natural_left, ← whiskerRight_eval]
  refine congrArg curry ?_
  rw [← Category.assoc, ← Category.assoc (Δ[1] ◁ _)]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
    (CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)) ?_)
  · simp [prismOver]
  · simp [prismOver]

/-- The simplices of `Map(a, y)`, sent to the fat slice over `y` and read as simplices of arrows,
are the simplices of arrows that they are. -/
theorem ofHomSpace_comp_fatSliceOverArrow (a y : W _⦋0⦌) :
    altSliceOver.ofHomSpace a y ≫ fatSliceOverArrow (yonedaEquiv.symm y) = homSpacePaths W a y := by
  rw [comp_fatSliceOverArrow, altSliceOver.ofHomSpace, altSliceOver.lift_eval]
  refine uncurry_injective ?_
  rw [uncurry_curry, homSpaceCylinder, Category.id_comp, ← Category.assoc, ← Category.assoc]
  refine (congrArg (· ≫ uncurry (homSpacePaths W a y))
    (CartesianMonoidalCategory.hom_ext _ (𝟙 _) ?_ ?_)).trans (Category.id_comp _)
  · simp
  · simp

/-- The fat slices over two equal vertices agree over `W`. -/
theorem eqToHom_forget {t t' : Δ[0] ⟶ W} (e : t = t') :
    eqToHom (congrArg altSliceOver e) ≫ altSliceOver.forget t' = altSliceOver.forget t := by
  subst e
  exact Category.id_comp _

/-- The fat slices over two equal vertices have the same simplices of arrows. -/
theorem eqToHom_fatSliceOverArrow {t t' : Δ[0] ⟶ W} (e : t = t') :
    eqToHom (congrArg altSliceOver e) ≫ fatSliceOverArrow t' = fatSliceOverArrow t := by
  subst e
  exact Category.id_comp _

/-- The map `InfinityCat.altSliceOver.ofHomSpace` from `Map(a, y)`, as a map to the fibre over `a`
of the fat slice over `y`. -/
noncomputable def toFibre (a y : W _⦋0⦌) : homSpace W a y ⟶ fatSliceOverFibre a y :=
  pullback.lift (altSliceOver.ofHomSpace a y ≫
    eqToHom (congrArg altSliceOver (yonedaEquiv_symm_vertex y))) (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, eqToHom_forget (yonedaEquiv_symm_vertex y),
      altSliceOver.ofHomSpace_forget, comp_const])

/-- The official identification of the fibre with `Map(a, y)` is a left inverse. -/
theorem toFibre_comp (a y : W _⦋0⦌) :
    toFibre a y ≫ fatSliceOverFibreToMapSpace a y = 𝟙 (homSpace W a y) := by
  refine homSpacePaths_hom_ext ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg (toFibre a y ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  rw [Category.assoc, eqToHom_fatSliceOverArrow (yonedaEquiv_symm_vertex y),
    ofHomSpace_comp_fatSliceOverArrow, Category.id_comp]

/-- The map to the fibre is an isomorphism. -/
theorem isIso_toFibre (a y : W _⦋0⦌) : IsIso (toFibre a y) := by
  have h : ∀ {t : Δ[0] ⟶ W} (e : yonedaEquiv.symm y = t),
      IsPullback (altSliceOver.ofHomSpace a y ≫ eqToHom (congrArg altSliceOver e))
        (stdSimplex.isTerminalObj₀.from _) (altSliceOver.forget t) (const a : Δ[0] ⟶ W) := by
    rintro t rfl
    exact (Category.comp_id (altSliceOver.ofHomSpace a y)).symm ▸ altSliceOver.isPullback_ofHomSpace
  have e : toFibre a y = (h (yonedaEquiv_symm_vertex y)).isoPullback.hom :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (IsPullback.isoPullback_hom_fst _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact e ▸ Iso.isIso_hom _

/-- The official identification of the fibre with `Map(a, y)` is a right inverse. -/
theorem comp_toFibre (a y : W _⦋0⦌) :
    fatSliceOverFibreToMapSpace a y ≫ toFibre a y = 𝟙 (fatSliceOverFibre a y) := by
  have := isIso_toFibre a y
  rw [← cancel_epi (toFibre a y)]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ toFibre a y) (toFibre_comp a y)).trans ?_)
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Published2.Links.InfinityCat
