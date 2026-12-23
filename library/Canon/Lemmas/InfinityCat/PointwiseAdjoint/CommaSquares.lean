import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.RelativeAdjoint.EndsUnion

/-!
# Maps of comma categories given by commutative squares

A commutative square from `F : C ⟶ D` to `F' : C' ⟶ D'` carries the objects over `d` to those
over its image, and if its two sides are trivial fibrations so is this map.

## Main definitions and results

* `InfinityCat.overObjects.mapSquare`, with its functoriality.
* `InfinityCat.overObjects.trivialFibrations_mapSquare`: squares of trivial fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.overObjects

variable {C D C' D' C'' D'' W : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'} {F'' : C'' ⟶ D''}
  {d : D _⦋0⦌} {d' : D' _⦋0⦌} {d'' : D'' _⦋0⦌}

/-- The map of objects over `d` given by a square. -/
def mapSquare (a : C ⟶ C') (b : D ⟶ D') (h : F ≫ b = a ≫ F') (hd : b.app _ d = d') :
    overObjects F d ⟶ overObjects F' d' :=
  mk (base F d ≫ a) (homotopy (𝟙 (overObjects F d)) ≫ b)
    (by rw [← Category.assoc, ι₀_homotopy, Category.id_comp, Category.assoc, h, Category.assoc])
    (by rw [← Category.assoc, ι₁_homotopy, const_comp, hd])

variable {a : C ⟶ C'} {b : D ⟶ D'} {h : F ≫ b = a ≫ F'} {hd : b.app _ d = d'}

/-- The objects of `C'` of an image. -/
@[reassoc]
theorem comp_mapSquare_base (f : W ⟶ overObjects F d) :
    f ≫ mapSquare a b h hd ≫ base F' d' = f ≫ base F d ≫ a := by
  rw [mapSquare, mk_base]

/-- The arrows of an image. -/
theorem homotopy_comp_mapSquare (f : W ⟶ overObjects F d) :
    homotopy (f ≫ mapSquare a b h hd) = homotopy f ≫ b := by
  rw [homotopy_comp, mapSquare, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id]

/-- Squares compose. -/
theorem mapSquare_comp {a' : C' ⟶ C''} {b' : D' ⟶ D''} (h' : F' ≫ b' = a' ≫ F'')
    (hd' : b'.app _ d' = d'') {a'' : C ⟶ C''} {b'' : D ⟶ D''} (h'' : F ≫ b'' = a'' ≫ F'')
    (hd'' : b''.app _ d = d'') (ha : a ≫ a' = a'') (hb : b ≫ b' = b'') :
    mapSquare a b h hd ≫ mapSquare a' b' h' hd' = mapSquare a'' b'' h'' hd'' := by
  subst ha hb
  refine hom_ext ?_ ?_
  · rw [Category.assoc, comp_mapSquare_base, reassoc_of% (comp_mapSquare_base (𝟙 _))]
    simp [mapSquare, mk_base]
  · rw [homotopy_comp_mapSquare, ← Category.id_comp (mapSquare a b h hd),
      homotopy_comp_mapSquare, Category.assoc, ← homotopy_comp_mapSquare, Category.id_comp]

/-- The identity square. -/
theorem mapSquare_eq_id {a : C ⟶ C} {b : D ⟶ D} (h : F ≫ b = a ≫ F) (hd : b.app _ d = d)
    (ha : a = 𝟙 C) (hb : b = 𝟙 D) : mapSquare a b h hd = 𝟙 _ := by
  subst ha hb
  refine hom_ext ?_ ?_
  · rw [← Category.id_comp (mapSquare _ _ h hd), Category.assoc, comp_mapSquare_base]
    simp
  · rw [← Category.id_comp (mapSquare _ _ h hd), homotopy_comp_mapSquare, Category.comp_id]

/-- **A square of trivial fibrations gives a trivial fibration.** -/
theorem trivialFibrations_mapSquare (ha : trivialFibrations a) (hb : trivialFibrations b) :
    trivialFibrations (mapSquare a b h hd) := by
  intro A B i hi
  have : Mono i := hi
  refine ⟨fun {f g} sq => ?_⟩
  have := ha i hi
  have sqa : CommSq (f ≫ base F d) i a (g ≫ base F' d') := ⟨by
    rw [Category.assoc, ← comp_mapSquare_base (hd := hd) (h := h), ← Category.assoc, sq.w,
      Category.assoc]⟩
  have he : ∀ (W : SSet.{u}), (ι₀ : W ⟶ _) = endIncl 0 W ≫ (β_ Δ[1] W).hom ∧
      (ι₁ : W ⟶ _) = endIncl 1 W ≫ (β_ Δ[1] W).hom := fun W =>
    ⟨(lift_braiding_hom _ _).symm, (lift_braiding_hom _ _).symm⟩
  obtain ⟨T, hT, hTc⟩ := endsUnion.exists_desc i ![sqa.lift ≫ F, SSet.const d]
    ((β_ _ _).hom ≫ homotopy f) (fun ε => by
      match ε with
      | 0 =>
        rw [← Category.assoc, ← (he A).1, ι₀_homotopy]
        exact (congrArg (· ≫ F) sqa.fac_left.symm).trans (Category.assoc _ _ _)
      | 1 =>
        rw [← Category.assoc, ← (he A).2, ι₁_homotopy]
        exact (comp_const i d).symm)
  have : HasLiftingProperty (endsUnion i).ι b :=
    hb _ (MorphismProperty.monomorphisms.infer_property _)
  have sqb : CommSq T (endsUnion i).ι b ((β_ _ _).hom ≫ homotopy g) := ⟨by
    refine endsUnion.hom_ext i (fun ε => ?_) ?_
    · rw [← Category.assoc, hT, ← Category.assoc (endsUnion.ofEnd i ε), endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change (sqa.lift ≫ F) ≫ b = _
        rw [← Category.assoc, ← (he B).1, ι₀_homotopy, Category.assoc, h, reassoc_of% sqa.fac_right,
          Category.assoc]
      | 1 =>
        change SSet.const d ≫ b = _
        rw [← Category.assoc, ← (he B).2, ι₁_homotopy, const_comp, hd]
    · rw [← Category.assoc, hTc, ← Category.assoc (endsUnion.ofCylinder i), endsUnion.ofCylinder_ι,
        BraidedCategory.braiding_naturality_right_assoc, ← homotopy_comp, ← sq.w,
        homotopy_comp_mapSquare, Category.assoc]⟩
  let H : B ⊗ Δ[1] ⟶ D := (β_ _ _).hom ≫ sqb.lift
  have hend : ∀ ε : Fin 2, endIncl ε B ≫ sqb.lift = ![sqa.lift ≫ F, SSet.const d] ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, Category.assoc, sqb.fac_left, hT]
  have hH : (β_ Δ[1] B).hom ≫ H = sqb.lift := SymmetricCategory.symmetry_assoc _ _ _
  refine ⟨⟨⟨mk sqa.lift H ((congrArg (· ≫ H) (he B).1).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hH).trans (hend 0))))
    ((congrArg (· ≫ H) (he B).2).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hH).trans (hend 1)))), hom_ext ?_ ?_, hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, mk_base, sqa.fac_left]
  · rw [homotopy_comp, homotopy_mk, ← (cancel_epi (β_ Δ[1] A).hom)]
    rw [← BraidedCategory.braiding_naturality_right_assoc, hH, ← endsUnion.ofCylinder_ι,
      Category.assoc, sqb.fac_left, hTc]
  · rw [Category.assoc, comp_mapSquare_base, ← Category.assoc, mk_base, sqa.fac_right]
  · rw [homotopy_comp_mapSquare, homotopy_mk, Category.assoc, sqb.fac_right,
      SymmetricCategory.symmetry_assoc]

end InfinityCat.overObjects
