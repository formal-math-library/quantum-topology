import Canon.Lemmas.InfinityCat.PathFibreProduct.ConnectedFibres

/-!
# Naturality of the fibres of fibre products by paths

A map of fibre products by paths that keeps the two points and the path, up to three maps of the
terms, is on fibres the induced map of homotopy fibre products.

## Main result

* `InfinityCat.pathFibreProduct.toFibreHoPullback_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open SSet HigherCat

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V X' U' V' : Over B} {f : X ⟶ V} {g : U ⟶ V} {f' : X' ⟶ V'}
  {g' : U' ⟶ V'} {a : X ⟶ X'} {b : U ⟶ U'} {c : V ⟶ V'}

/-- The map of fibres of a commuting square. -/
theorem fibreMap_comm {W Y Y' Z : Over B} {p : W ⟶ Y} {q : Y ⟶ Z} {p' : W ⟶ Y'} {q' : Y' ⟶ Z}
    (h : p ≫ q = p' ≫ q') (s : B _⦋0⦌) :
    pullbackFibreMap p.left (Over.w p) (SSet.const (X := Δ[0]) s) ≫
        pullbackFibreMap q.left (Over.w q) _ =
      pullbackFibreMap p'.left (Over.w p') _ ≫ pullbackFibreMap q'.left (Over.w q') _ := by
  rw [← fibreMap_comp, ← fibreMap_comp]
  congr 1
  rw [h]

/-- **Naturality of the fibres of fibre products by paths.** -/
theorem toFibreHoPullback_map (m : pathFibreProduct f g ⟶ pathFibreProduct f' g')
    (hm₁ : m ≫ fst f' g' = fst f g ≫ a) (hm₂ : m ≫ snd f' g' = snd f g ≫ b)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy f' g' = homotopy f g ≫ c.left)
    (ha : f ≫ c = a ≫ f') (hb : g ≫ c = b ≫ g') (s : B _⦋0⦌) :
    pullbackFibreMap m.left (Over.w m) (SSet.const (X := Δ[0]) s) ≫ toFibreHoPullback f' g' s =
      toFibreHoPullback f g s ≫ hoPullback.map (pullbackFibreMap a.left (Over.w a) _)
        (pullbackFibreMap b.left (Over.w b) _) (pullbackFibreMap c.left (Over.w c) _)
        (fibreMap_comm ha s) (fibreMap_comm hb s) := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [toFibreHoPullback, Category.assoc, hoPullback.mk_fst, hoPullback.map_fst,
      hoPullback.mk_fst_assoc]
    exact fibreMap_comm hm₁ s
  · simp only [toFibreHoPullback, Category.assoc, hoPullback.mk_snd, hoPullback.map_snd,
      hoPullback.mk_snd_assoc]
    exact fibreMap_comm hm₂ s
  · simp only [toFibreHoPullback, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
      hoPullback.mk_path_assoc]
    rw [← curry_natural_left, ← curry_natural_right]
    refine congrArg MonoidalClosed.curry (pullback.hom_ext ?_
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
    simp only [fibrePath, Category.assoc, pullback.lift_fst, pullbackFibreMap_fst,
      pullback.lift_fst_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc, ← comp_whiskerRight_assoc,
      pullbackFibreMap_fst, comp_whiskerRight_assoc, hm₃]

end InfinityCat.pathFibreProduct

end
