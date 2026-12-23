import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibreAlong

/-!
# Loops at a section of a pulled back left fibration

For a section `s` of `D` over `B` and a map `w : A ⟶ B`, the loops at `s`, pulled back to `A`,
are the loops at the pulled back section of the pulled back map.

## Main definitions

* `LanglandsSpectral.pullbackSection`, `LanglandsSpectral.loopsAlong`.

## Main results

* `LanglandsSpectral.isIso_loopsAlong`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open InfinityCat.pathFibreProduct (ofPath)

noncomputable section

namespace LanglandsSpectral

variable {A B : SSet.{u}} (w : A ⟶ B) {D : Over B} (s : Over.mk (𝟙 B) ⟶ D)

/-- The pulled back map. -/
abbrev pullbackOver (D : Over B) : Over A := Over.mk (pullback.snd D.hom w)

/-- The fibres of a pulled back map are those of the map. -/
instance isIso_fibreMapAlong_fst (D : Over B) (a : A _⦋0⦌) :
    IsIso (fibreMapAlong (X := pullbackOver w D) (Y := D) (pullback.fst D.hom w)
      (pullback.condition (f := D.hom)) a) := by
  have sq := (IsPullback.of_hasPullback (pullback.snd D.hom w)
    (SSet.const (X := Δ[0]) a)).paste_horiz
    (IsPullback.of_hasPullback D.hom w)
  rw [SSet.const_comp] at sq
  refine (congrArg (fun f => IsIso f) ?_).mp (Iso.isIso_hom (sq.isoIsPullback _ _
    (IsPullback.of_hasPullback D.hom (SSet.const (X := Δ[0]) (w.app _ a)))))
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (sq.isoIsPullback_hom_fst _ _ _).trans
    (fibreMapAlong_fst (X := pullbackOver w D) (Y := D) _ _ a).symm

/-- The pulled back section. -/
def pullbackSection : Over.mk (𝟙 A) ⟶ pullbackOver w D :=
  Over.homMk (pullback.lift (w ≫ s.left) (𝟙 A)
    (by simp))
    (pullback.lift_snd _ _ _)

/-- The first projection of the pulled back section. -/
@[reassoc (attr := simp)]
theorem pullbackSection_fst :
    (pullbackSection w s).left ≫ pullback.fst D.hom w = w ≫ s.left :=
  pullback.lift_fst _ _ _

/-- Both legs of a loop at a section are its parameter. -/
theorem loops_legs :
    (pathFibreProduct.fst s s).left = (pathFibreProduct s s).hom ∧
      (pathFibreProduct.snd s s).left = (pathFibreProduct s s).hom :=
  ⟨(Category.comp_id _).symm.trans (Over.w (pathFibreProduct.fst s s)),
    (Category.comp_id _).symm.trans (Over.w (pathFibreProduct.snd s s))⟩

/-- The pulled back loops go to the loops at the pulled back section. -/
def loopsAlong : pullbackOver w (pathFibreProduct s s) ⟶
    pathFibreProduct (pullbackSection w s) (pullbackSection w s) :=
  ofPath (Over.homMk (pullback.snd _ _) (Category.comp_id _))
    (Over.homMk (pullback.snd _ _) (Category.comp_id _))
    (pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ pathFibreProduct.homotopy s s)
      (CartesianMonoidalCategory.fst _ _ ≫ pullback.snd _ _) (by
        rw [Category.assoc, pathFibreProduct.homotopy_hom, whiskerRight_fst_assoc, Category.assoc,
          pullback.condition]
        rfl))
    (pullback.lift_snd _ _ _)
    (by
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, pathFibreProduct.ι₀_homotopy,
          (loops_legs s).1, Category.assoc]
        exact ((pullback.condition_assoc _).trans (congrArg _ (pullbackSection_fst w s).symm))
      · erw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc]
        erw [Over.w (pullbackSection w s), Category.comp_id]
        rfl)
    (by
      refine pullback.hom_ext ?_ ?_
      · erw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, pathFibreProduct.ι₁_homotopy,
          (loops_legs s).2, Category.assoc]
        exact ((pullback.condition_assoc _).trans (congrArg _ (pullbackSection_fst w s).symm))
      · erw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.assoc]
        erw [Over.w (pullbackSection w s), Category.comp_id]
        rfl)

/-- The path of a pulled back loop. -/
theorem loopsAlong_homotopy :
    ((loopsAlong w s).left ▷ Δ[1]) ≫
        pathFibreProduct.homotopy (pullbackSection w s) (pullbackSection w s) ≫ pullback.fst _ _ =
      pullback.fst _ _ ▷ Δ[1] ≫ pathFibreProduct.homotopy s s := by
  rw [← Category.assoc, loopsAlong, pathFibreProduct.ofPath_homotopy, pullback.lift_fst]

/-- The loops at the pulled back section, as loops at the section. -/
def loopsOfAlong : Over.mk ((pathFibreProduct (pullbackSection w s)
    (pullbackSection w s)).hom ≫ w) ⟶
    pathFibreProduct s s :=
  ofPath (Over.homMk ((pathFibreProduct (pullbackSection w s) (pullbackSection w s)).hom ≫ w)
      (Category.comp_id _))
    (Over.homMk ((pathFibreProduct (pullbackSection w s) (pullbackSection w s)).hom ≫ w)
      (Category.comp_id _))
    (pathFibreProduct.homotopy (pullbackSection w s) (pullbackSection w s) ≫ pullback.fst _ _)
    (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (congrArg (· ≫ w) (pathFibreProduct.homotopy_hom _ _)).trans (Category.assoc _ _ _))
    (by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst D.hom w) (pathFibreProduct.ι₀_homotopy
          (pullbackSection w s) (pullbackSection w s))).trans ?_)
      rw [(loops_legs (pullbackSection w s)).1]
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullbackSection_fst w s))).trans
        (Category.assoc _ _ _).symm)
    (by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst D.hom w) (pathFibreProduct.ι₁_homotopy
          (pullbackSection w s) (pullbackSection w s))).trans ?_)
      rw [(loops_legs (pullbackSection w s)).2]
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullbackSection_fst w s))).trans
        (Category.assoc _ _ _).symm)

instance isIso_loopsAlong : IsIso (loopsAlong w s) := by
  let P := pathFibreProduct (pullbackSection w s) (pullbackSection w s)
  let g : P ⟶ pullbackOver w (pathFibreProduct s s) :=
    Over.homMk (pullback.lift (loopsOfAlong w s).left P.hom (Over.w (loopsOfAlong w s)))
      (pullback.lift_snd _ _ _)
  have hg : g.left ≫ pullback.fst _ _ = (loopsOfAlong w s).left := pullback.lift_fst _ _ _
  have hΦ : (loopsAlong w s).left ≫ P.hom = pullback.snd _ _ := Over.w (loopsAlong w s)
  refine ⟨⟨g, Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_⟩⟩
  · refine pullback.hom_ext (pathFibreProduct.hom_ext ?_ ?_ ?_) ?_
    · simp only [(loops_legs s).1, Over.comp_left, Over.id_left, Category.assoc, hg]
      exact (congrArg (_ ≫ ·) (Over.w (loopsOfAlong w s))).trans
        ((reassoc_of% hΦ) w |>.trans (by rw [Category.id_comp, pullback.condition]))
    · simp only [(loops_legs s).2, Over.comp_left, Over.id_left, Category.assoc, hg]
      exact (congrArg (_ ≫ ·) (Over.w (loopsOfAlong w s))).trans
        ((reassoc_of% hΦ) w |>.trans (by rw [Category.id_comp, pullback.condition]))
    · rw [Over.comp_left, Over.id_left, Category.id_comp, Category.assoc, hg, comp_whiskerRight,
        Category.assoc, loopsOfAlong, pathFibreProduct.ofPath_homotopy, loopsAlong_homotopy]
    · simp only [Over.comp_left, Over.id_left, Category.assoc]
      exact ((congrArg (_ ≫ ·) (Over.w g)).trans hΦ).trans (Category.id_comp _).symm
  · refine pathFibreProduct.hom_ext ?_ ?_ (pullback.hom_ext ?_ ?_)
    · rw [(loops_legs _).1]
      exact (Over.w (g ≫ loopsAlong w s)).trans (Category.id_comp _).symm
    · rw [(loops_legs _).2]
      exact (Over.w (g ≫ loopsAlong w s)).trans (Category.id_comp _).symm
    · rw [Over.comp_left, Over.id_left, comp_whiskerRight, Category.assoc, Category.assoc,
        loopsAlong_homotopy, ← comp_whiskerRight_assoc, hg, loopsOfAlong,
        pathFibreProduct.ofPath_homotopy, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, Category.assoc]
      erw [pathFibreProduct.homotopy_hom]
      rw [whiskerRight_fst_assoc]
      exact congrArg (_ ≫ ·) (Over.w (g ≫ loopsAlong w s))

end LanglandsSpectral

end
