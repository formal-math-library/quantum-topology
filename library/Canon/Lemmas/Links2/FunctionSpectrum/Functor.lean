import Canon.Published2.FunctionSpectrum

/-!
# The function spectrum as a functor

The function spectrum `F^L` is covariant in the spectrum `F` and contravariant in the simplicial set
`L`.

## Main definitions

* `Published2.functionSpectrumFunctor`: the functor `F ↦ L ↦ F^L`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Published2

section

variable {L L' Y Z Z' W W' D : SSet.{u}}

private theorem whiskerRight_comp_curry (g : Y ⟶ (ihom L).obj Z) (s : Z ⊗ D ⟶ Z') :
    (g ▷ D) ≫ MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s) =
      MonoidalClosed.curry ((α_ _ _ _).inv ≫ (MonoidalClosed.uncurry g ▷ D) ≫ s) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]

private theorem curry_comp_pre (g : L' ⟶ L) (s : Z ⊗ D ⟶ Z') :
    MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s) ≫
        (MonoidalClosed.pre g).app Z' =
      ((MonoidalClosed.pre g).app Z ▷ D) ≫
        MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L').app Z ▷ D) ≫ s) := by
  rw [MonoidalClosed.curry_pre_app, whiskerRight_comp_curry, MonoidalClosed.uncurry_pre,
    comp_whiskerRight_assoc, associator_inv_naturality_left_assoc]

private theorem curry_comp_map {f : Z ⟶ W} {f' : Z' ⟶ W'} {s : Z ⊗ D ⟶ Z'} {t : W ⊗ D ⟶ W'}
    (h : s ≫ f' = (f ▷ D) ≫ t) :
    MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s) ≫ (ihom L).map f' =
      ((ihom L).map f ▷ D) ≫
        MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app W ▷ D) ≫ t) := by
  rw [← MonoidalClosed.curry_natural_right, whiskerRight_comp_curry,
    MonoidalClosed.uncurry_ihom_map, comp_whiskerRight_assoc, ← h]
  simp only [Category.assoc]

end

/-- The function spectrum `F^L` as a functor of the spectrum `F` and the simplicial set `L`: a map of
spectra acts on the values of a map from `L` to a level of `F`, and a map `L' ⟶ L` acts by
composition. -/
noncomputable def functionSpectrumFunctor : SSet.Spectrum.{u} ⥤ SSet.{u}ᵒᵖ ⥤ SSet.Spectrum.{u} where
  obj F :=
    { obj := fun L => functionSpectrum F L.unop
      map := fun {L L'} g =>
        { app := fun n => (MonoidalClosed.pre g.unop).app (F.X n)
          base := fun n => by
            refine (MonoidalClosed.curry_pre_app _ _).trans (congrArg MonoidalClosed.curry ?_)
            rw [← Category.assoc]
            exact congrArg (· ≫ F.base n) (toUnit_unique _ _)
          σ := fun n => curry_comp_pre g.unop (F.σ n) }
      map_id := fun L => SSet.Spectrum.Hom.ext (funext fun n =>
        congrArg (fun t => NatTrans.app t (F.X n)) (MonoidalClosed.pre_id L.unop))
      map_comp := fun g h => SSet.Spectrum.Hom.ext (funext fun n =>
        congrArg (fun t => NatTrans.app t (F.X n)) (MonoidalClosed.pre_map h.unop g.unop)) }
  map {F F'} f :=
    { app := fun L =>
        { app := fun n => (ihom L.unop).map (f.app n)
          base := fun n => by
            refine (MonoidalClosed.curry_natural_right _ _).symm.trans
              (congrArg MonoidalClosed.curry ?_)
            rw [Category.assoc, f.base]
          σ := fun n => curry_comp_map (f.σ n) }
      naturality := fun L L' g => SSet.Spectrum.Hom.ext (funext fun n =>
        ((MonoidalClosed.pre g.unop).naturality (f.app n)).symm) }
  map_id F := by
    ext L : 2
    exact SSet.Spectrum.Hom.ext (funext fun n => (ihom L.unop).map_id (F.X n))
  map_comp f g := by
    ext L : 2
    exact SSet.Spectrum.Hom.ext (funext fun n => (ihom L.unop).map_comp (f.app n) (g.app n))

end Published2
