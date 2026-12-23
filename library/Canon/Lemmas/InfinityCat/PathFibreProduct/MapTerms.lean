import Canon.Lemmas.InfinityCat.PathFibreProduct.FibreNaturality
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# Functoriality of fibre products by paths in their three terms

A map of cospans over the base gives a map of fibre products by paths, functorially.  On fibres it
is the induced map of homotopy fibre products, and a strict cone goes on fibres to the comparison
by constant paths.

## Main definitions

* `InfinityCat.pathFibreProduct.mapTerms a b c ha hb`: the induced map.

## Main results

* `InfinityCat.pathFibreProduct.toFibreHoPullback_lift`: strict cones on fibres.
* `InfinityCat.pathFibreProduct.isWeakEquivalence_fibre_lift_iff`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V X' U' V' X'' U'' V'' : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {f' : X' ⟶ V'} {g' : U' ⟶ V'} {f'' : X'' ⟶ V''} {g'' : U'' ⟶ V''}

/-- The map of fibre products by paths induced by a map of cospans. -/
def mapTerms (a : X ⟶ X') (b : U ⟶ U') (c : V ⟶ V') (ha : f ≫ c = a ≫ f')
    (hb : g ≫ c = b ≫ g') : pathFibreProduct f g ⟶ pathFibreProduct f' g' :=
  ofPath (fst f g ≫ a) (snd f g ≫ b) (homotopy f g ≫ c.left)
    (by rw [Category.assoc, Over.w c, homotopy_hom])
    (by
      rw [reassoc_of% (ι₀_homotopy f g), ← Over.comp_left, ha]
      exact (Category.assoc _ _ _).symm)
    (by
      rw [reassoc_of% (ι₁_homotopy f g), ← Over.comp_left, hb]
      exact (Category.assoc _ _ _).symm)

variable (a : X ⟶ X') (b : U ⟶ U') (c : V ⟶ V') (ha : f ≫ c = a ≫ f') (hb : g ≫ c = b ≫ g')

/-- The first point of an induced map. -/
@[reassoc]
theorem mapTerms_fst : mapTerms a b c ha hb ≫ fst f' g' = fst f g ≫ a := ofPath_fst ..

/-- The second point of an induced map. -/
@[reassoc]
theorem mapTerms_snd : mapTerms a b c ha hb ≫ snd f' g' = snd f g ≫ b := ofPath_snd ..

/-- The path of an induced map. -/
@[reassoc]
theorem mapTerms_homotopy :
    ((mapTerms a b c ha hb).left ▷ Δ[1]) ≫ homotopy f' g' = homotopy f g ≫ c.left :=
  ofPath_homotopy ..

/-- The identities induce the identity. -/
theorem mapTerms_id :
    mapTerms (𝟙 X) (𝟙 U) (𝟙 V) ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.comp_id g).trans (Category.id_comp g).symm) = 𝟙 (pathFibreProduct f g) := by
  ext1
  refine hom_ext (f := f) (g := g) (congrArg CommaMorphism.left (mapTerms_fst ..) |>.trans ?_)
    (congrArg CommaMorphism.left (mapTerms_snd ..) |>.trans ?_) ((mapTerms_homotopy ..).trans ?_)
  all_goals simp

/-- Composite maps of cospans induce composites. -/
theorem mapTerms_comp (a' : X' ⟶ X'') (b' : U' ⟶ U'') (c' : V' ⟶ V'') (ha' : f' ≫ c' = a' ≫ f'')
    (hb' : g' ≫ c' = b' ≫ g'') :
    mapTerms (a ≫ a') (b ≫ b') (c ≫ c') (by rw [reassoc_of% ha, ha', Category.assoc])
        (by rw [reassoc_of% hb, hb', Category.assoc]) =
      mapTerms a b c ha hb ≫ mapTerms a' b' c' ha' hb' := by
  have h₁ : (mapTerms a b c ha hb ≫ mapTerms a' b' c' ha' hb') ≫ fst f'' g'' =
      fst f g ≫ a ≫ a' := by
    rw [Category.assoc, mapTerms_fst, mapTerms_fst_assoc]
  have h₂ : (mapTerms a b c ha hb ≫ mapTerms a' b' c' ha' hb') ≫ snd f'' g'' =
      snd f g ≫ b ≫ b' := by
    rw [Category.assoc, mapTerms_snd, mapTerms_snd_assoc]
  ext1
  refine hom_ext (f := f'') (g := g'')
    (congrArg CommaMorphism.left ((mapTerms_fst ..).trans h₁.symm))
    (congrArg CommaMorphism.left ((mapTerms_snd ..).trans h₂.symm)) ?_
  rw [mapTerms_homotopy, Over.comp_left, Over.comp_left, comp_whiskerRight, Category.assoc,
    mapTerms_homotopy, mapTerms_homotopy_assoc]

/-- A strict cone goes on fibres to the comparison by constant paths. -/
theorem toFibreHoPullback_lift {T : Over B} (a : T ⟶ X) (b : T ⟶ U) (h : a ≫ f = b ≫ g)
    (s : B _⦋0⦌) :
    pullbackFibreMap (lift a b h).left (Over.w _) (SSet.const (X := Δ[0]) s) ≫
        toFibreHoPullback f g s =
      hoPullback.lift (fibreMap_comm h s) := by
  obtain ⟨h₁, h₂, h₃⟩ := lift_projections a b h
  refine hoPullback.hom_ext ?_ ?_ (uncurry_injective ?_)
  · rw [Category.assoc, toFibreHoPullback, hoPullback.mk_fst, hoPullback.lift_fst, ← fibreMap_comp]
    congr 1
  · rw [Category.assoc, toFibreHoPullback, hoPullback.mk_snd, hoPullback.lift_snd, ← fibreMap_comp]
    congr 1
  · rw [Category.assoc, toFibreHoPullback, hoPullback.mk_path, hoPullback.lift_path]
    simp only [uncurry_natural_left, uncurry_curry]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [fibrePath, Category.assoc, pullback.lift_fst]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      pullbackFibreMap_fst, comp_whiskerRight_assoc, h₃]
    simp [pathSpace.const, pullbackFibreMap_fst, pullbackFibreMap_fst_assoc]

variable (f g) in
/-- The fibres of a strict cone are weakly equivalent to those of the fibre product by paths
exactly when the fibres form a homotopy pullback square, for left fibrations. -/
theorem isWeakEquivalence_fibre_lift_iff {T : Over B} (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) (a : T ⟶ X) (b : T ⟶ U)
    (h : a ≫ f = b ≫ g) (s : B _⦋0⦌) :
    HigherCat.IsWeakEquivalence
        (pullbackFibreMap (lift a b h).left (Over.w _) (SSet.const (X := Δ[0]) s)) ↔
      IsHomotopyPullback (pullbackFibreMap a.left (Over.w a) (SSet.const (X := Δ[0]) s))
        (pullbackFibreMap b.left (Over.w b) _) (pullbackFibreMap f.left (Over.w f) _)
        (pullbackFibreMap g.left (Over.w g) _) := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU s
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV s
  rw [isHomotopyPullback_iff (fibreMap_comm h s), ← toFibreHoPullback_lift a b h s]
  exact ⟨fun hw => hw.comp (isWeakEquivalence_of_isIso _),
    fun hw => IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) hw⟩

end InfinityCat.pathFibreProduct

end
