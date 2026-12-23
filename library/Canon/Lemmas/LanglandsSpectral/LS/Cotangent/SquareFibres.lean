import Canon.Lemmas.InfinityCat.CospanApexLoops
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareComponents
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareLocality

/-!
# Fibres over the corners of a square

Let `W` be a left fibration local along a square.  When the fibres over the end and over the right
foot are weakly contractible the fibre over the apex is that over the left foot; when both feet
have weakly contractible fibres it is the loops of the fibre over the end at the value of a
section.  Both are natural in `W`.

## Main definitions

* `LanglandsSpectral.sectionPointAt`: the value of a section, as a point of a fibre.
* `LanglandsSpectral.diagramSectionPoint`: a section along a map to the base.

## Main results

* `LanglandsSpectral.exists_isWeakEquivalence_apex_leg`.
* `LanglandsSpectral.exists_isWeakEquivalence_apex_loops`.
* `LanglandsSpectral.isWeakEquivalence_overFibreMap_apex`.
* `LanglandsSpectral.surjective_mapπ₀_pathsMap_end`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet InfinityCat InfinityCat.mapOver
open scoped SSet.modelCategoryQuillen

namespace LanglandsSpectral

variable {B : SSet.{u + 1}} {W W' : Over B}

/-- The value of a section at a vertex, as a point of the fibre there. -/
def sectionPointAt (s : Over.mk (𝟙 B) ⟶ W) (b : B _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ pullback W.hom (SSet.const (X := Δ[0]) b) :=
  pullback.lift (SSet.const (X := Δ[0]) b ≫ s.left) (𝟙 _)
    ((Category.assoc _ _ _).trans ((congrArg (SSet.const (X := Δ[0]) b ≫ ·) (Over.w s)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- Maps over the base take values of sections to values of sections. -/
theorem sectionPointAt_overFibreMap (s : Over.mk (𝟙 B) ⟶ W) (g : W ⟶ W') (b : B _⦋0⦌) :
    sectionPointAt s b ≫ overFibreMap g b = sectionPointAt (s ≫ g) b := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, overFibreMap, SSet.pullbackFibreMap_fst, sectionPointAt,
    pullback.lift_fst_assoc, sectionPointAt, pullback.lift_fst]
  · rfl
  · exact Over.w g

/-- A section along a map to the base. -/
def diagramSectionPoint (s : Over.mk (𝟙 B) ⟶ W) {K : SSet.{u + 1}} (p : K ⟶ B) :
    (Δ[0] : SSet.{u + 1}) ⟶ mapOver p W.hom :=
  mapOver.curry p W.hom (fst _ _ ≫ p ≫ s.left)
    ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (p ≫ ·) (Over.w s)).trans (Category.comp_id p))))))

/-- Its values are those of the section. -/
theorem diagramSectionPoint_evalTo (s : Over.mk (𝟙 B) ⟶ W) {K : SSet.{u + 1}} (p : K ⟶ B)
    {v : K _⦋0⦌} {b : B _⦋0⦌} (hv : p.app _ v = b) :
    diagramSectionPoint s p ≫ evalTo W.hom hv = sectionPointAt s b := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, diagramSectionPoint, curry_evalTo_fst, lift_fst_assoc, sectionPointAt,
    pullback.lift_fst, ← Category.assoc, SSet.const_comp, hv]

variable {d : nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) ⟶ B}
  {b bl br bo : B _⦋0⦌} (hb : d.app (op ⦋0⦌) squareApex = b)
  (hbl : d.app (op ⦋0⦌) (footVertex WalkingCospan.left) = bl)
  (hbr : d.app (op ⦋0⦌) (footVertex WalkingCospan.right) = br)
  (hbo : d.app (op ⦋0⦌) (footVertex WalkingCospan.one) = bo)
  (hW : leftFibrations W.hom)
  (hloc : IsLocalAlong (Over.homMk cospanShape rfl :
    Over.mk (cospanShape ≫ d) ⟶ Over.mk d) W)

include hb hbl hbr hbo hW hloc

/-- **Over a contractible end and right foot the apex is the left foot.** -/
theorem exists_isWeakEquivalence_apex_leg
    (ho : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0]) bo))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0]) br)))) :
    ∃ φ : pullback W.hom (SSet.const (X := Δ[0]) b) ⟶ pullback W.hom (SSet.const (X := Δ[0]) bl),
      HigherCat.IsWeakEquivalence φ := by
  subst hb hbl hbr hbo
  have := fun {A : SSet.{u + 1}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun c => kanComplex_fibre_of_leftFibration hW c
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u + 1}
  have ha : leftAnodyne (SSet.const squareApex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hloc
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u + 1} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ cospanShape ≫ d = _)
  have ev : ∀ {S : (nerve (AsSmall.{u + 1} WalkingCospan)).Subcomplex} {c : WalkingCospan}
      {v : (S : SSet.{u + 1}) _⦋0⦌}, v.1 = ComposableArrows.mk₀ (AsSmall.up.obj c) →
      (S.ι ≫ cospanShape ≫ d).app _ v = d.app (op ⦋0⦌) (footVertex c) := fun h =>
    congrArg (fun z => d.app (op ⦋0⦌) (cospanShape.app (op ⦋0⦌) z)) h
  have hmeet : HigherCat.IsWeakEquivalence (toUnit (mapOver
      ((leftLeg.{u + 1} ⊓ rightLeg).ι ≫ cospanShape ≫ d) W.hom)) :=
    (HigherCat.isWeakEquivalence_toUnit_iff (isWeakEquivalence_evalTo hW (ev hvo) ao)).2 ho
  have hright : HigherCat.IsWeakEquivalence (toUnit (mapOver
      (rightLeg.{u + 1}.ι ≫ cospanShape ≫ d) W.hom)) :=
    (HigherCat.isWeakEquivalence_toUnit_iff (isWeakEquivalence_evalTo hW (ev hvr) ar)).2 hr
  have sq := isPullback_precomp_union W.hom (cospanShape ≫ d) leftLeg_sup_rightLeg
    (rfl : _ ≫ leftLeg.ι ≫ cospanShape ≫ d = _) (rfl : _ ≫ rightLeg.ι ≫ cospanShape ≫ d = _)
  have hγ : HigherCat.IsWeakEquivalence (precomp
      (Subcomplex.homOfLE (inf_le_right : leftLeg.{u + 1} ⊓ rightLeg ≤ _))
      (rfl : _ ≫ rightLeg.ι ≫ cospanShape ≫ d = _) W.hom) :=
    HigherCat.IsWeakEquivalence.of_comp_right hmeet
      ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr hright)
  have hlift := HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hleg : HigherCat.IsWeakEquivalence (precomp leftLeg.{u + 1}.ι
      (rfl : leftLeg.ι ≫ cospanShape ≫ d = _) W.hom) :=
    (congrArg HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift_fst _)).mp
      (hlift.comp (HigherCat.isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ hγ))
  obtain ⟨ψ, h₁, h₂⟩ := (isWeakEquivalence_evalTo hW
    (rfl : d.app (op ⦋0⦌) squareApex = _) ha).exists_homotopyInverse
  exact ⟨_, (HigherCat.isWeakEquivalence_of_homotopyInverse ψ _ h₂ h₁).comp ((hloc.comp hleg).comp
    (isWeakEquivalence_evalTo hW (ev hvl) al))⟩

variable (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0]) bl))))
  (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0]) br))))

include hl hr

/-- **Over contractible feet the apex is the loops of the end at the value of a section.** -/
theorem exists_isWeakEquivalence_apex_loops (s : Over.mk (𝟙 B) ⟶ W) :
    ∃ φ : pullback W.hom (SSet.const (X := Δ[0]) b) ⟶
        HigherCat.hoPullback (sectionPointAt s bo) (sectionPointAt s bo),
      HigherCat.IsWeakEquivalence φ := by
  subst hb hbl hbr hbo
  have := fun {A : SSet.{u + 1}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun c => kanComplex_fibre_of_leftFibration hW c
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have ha : leftAnodyne (SSet.const squareApex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial
  obtain ⟨hlift, hE₁, hE₂⟩ := IsLocalAlong.apexSquare (D := cospanShape ≫ d) hW hloc hl hr
  let z := diagramSectionPoint s d
  let j : Over.mk (cospanShape ≫ d) ⟶ Over.mk d := Over.homMk cospanShape rfl
  let e : B _⦋0⦌ :=
    (cospanShape ≫ d).app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
  have hq : z ≫ toLeftLeg j W ≫ leftLegEval (cospanShape ≫ d) W = sectionPointAt s e :=
    (congrArg (z ≫ ·) (toLeftLeg_eval (j := j))).trans (diagramSectionPoint_evalTo s d _)
  have := HigherCat.kanComplex_hoPullback (leftLegEval (cospanShape ≫ d) W)
    (rightLegEval (cospanShape ≫ d) W)
  have := HigherCat.kanComplex_hoPullback (sectionPointAt s e) (sectionPointAt s e)
  obtain ⟨ψ, h₁, h₂⟩ := (isWeakEquivalence_evalTo hW
    (rfl : d.app (op ⦋0⦌) squareApex = _) ha).exists_homotopyInverse
  have hloops : HigherCat.IsWeakEquivalence
      (HigherCat.loopsToSides (apexSquare_w (j := j) (W := W)) z hq) :=
    HigherCat.isWeakEquivalence_loops_toHoPullback hE₁ hE₂ _ _
  obtain ⟨χ, k₁, k₂⟩ := hloops.exists_homotopyInverse
  exact ⟨_, (HigherCat.isWeakEquivalence_of_homotopyInverse ψ _ h₂ h₁).comp
    (hlift.comp (HigherCat.isWeakEquivalence_of_homotopyInverse χ _ k₂ k₁))⟩

variable (hW' : leftFibrations W'.hom)
  (hloc' : IsLocalAlong (Over.homMk cospanShape rfl :
    Over.mk (cospanShape ≫ d) ⟶ Over.mk d) W')
  (hl' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0]) bl))))
  (hr' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0]) br))))

include hW' hloc' hl' hr'

/-- **Over contractible feet a weak equivalence at the end is one at the apex.** -/
theorem isWeakEquivalence_overFibreMap_apex (g : W ⟶ W')
    (h : HigherCat.IsWeakEquivalence (overFibreMap g bo)) :
    HigherCat.IsWeakEquivalence (overFibreMap g b) := by
  subst hb hbl hbr hbo
  have := fun {A : SSet.{u + 1}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u + 1}} (g : A ⟶ B) => hW'.kanComplex_mapOver g
  have := fun c => kanComplex_fibre_of_leftFibration hW c
  have := fun c => kanComplex_fibre_of_leftFibration hW' c
  have ha : leftAnodyne (SSet.const squareApex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial
  obtain ⟨hlift, hE₁, hE₂⟩ := IsLocalAlong.apexSquare hW hloc hl hr
  obtain ⟨hlift', hE₁', hE₂'⟩ := IsLocalAlong.apexSquare hW' hloc' hl' hr'
  have hpt : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y), HigherCat.IsWeakEquivalence (toUnit X) →
      HigherCat.IsWeakEquivalence (toUnit Y) → HigherCat.IsWeakEquivalence f := fun f hX hY =>
    HigherCat.IsWeakEquivalence.of_comp_right hY
      ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr hX)
  have hmap := HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (f := leftLegEval (cospanShape ≫ d) W) (g := rightLegEval (cospanShape ≫ d) W)
    (f' := leftLegEval (cospanShape ≫ d) W') (g' := rightLegEval (cospanShape ≫ d) W')
    (α := postcomp _ g.left (Over.w g)) (β := postcomp _ g.left (Over.w g))
    (hpt _ hE₁ hE₁') (hpt _ hE₂ hE₂') h (postcomp_evalTo W.hom g.left (Over.w g) _).symm
    (postcomp_evalTo W.hom g.left (Over.w g) _).symm
  have hpost : HigherCat.IsWeakEquivalence (postcomp d g.left (Over.w g)) := by
    refine hlift'.of_comp_right ((congrArg HigherCat.IsWeakEquivalence ?_).mp (hlift.comp hmap))
    refine (HigherCat.hoPullback.lift_map _ _ _ _ _ _).trans
      ((HigherCat.hoPullback.lift_congr _ ?_ ?_).trans (HigherCat.hoPullback.comp_lift _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (postcomp_precomp _ _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (postcomp_precomp _ _ _ _).symm).trans
          (Category.assoc _ _ _))))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (postcomp_precomp _ _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (postcomp_precomp _ _ _ _).symm).trans
          (Category.assoc _ _ _))))
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_evalTo hW (rfl : d.app (op ⦋0⦌) squareApex = _) ha) ?_
  rw [← postcomp_evalTo W.hom g.left (Over.w g) (rfl : d.app (op ⦋0⦌) squareApex = _)]
  exact hpost.comp (isWeakEquivalence_evalTo hW' rfl ha)

/-- **Over contractible feet a surjection of components at the apex is one of the loops at the
end.** -/
theorem surjective_mapπ₀_pathsMap_end (s : Over.mk (𝟙 B) ⟶ W) (g : W ⟶ W')
    (h : Function.Surjective (mapπ₀ (overFibreMap g b))) :
    Function.Surjective (mapπ₀ (HigherCat.pathsMap (overFibreMap g bo) (sectionPointAt s bo)
      (sectionPointAt s bo))) := by
  subst hb hbl hbr hbo
  have ha : leftAnodyne (SSet.const squareApex.{u} : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    CategoryTheory.leftAnodyne_const_asSmall WithInitial.starInitial
  let j : Over.mk (cospanShape ≫ d) ⟶ Over.mk d := Over.homMk cospanShape rfl
  let e := IsLocalAlong.apexLoopsEquiv hW hloc hl hr ha (diagramSectionPoint s d)
  let e' := IsLocalAlong.apexLoopsEquiv hW' hloc' hl' hr' ha
    (diagramSectionPoint s d ≫ postcomp d g.left (Over.w g))
  -- the comparison of the loops, with the value of the section in general form
  have key : ∀ (x : (Δ[0] : SSet.{u + 1}) ⟶ _) (x' : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (h₁ h₂ : x ≫ overFibreMap g _ = 𝟙 _ ≫ x'),
      x = sectionPointAt s (d.app (op ⦋0⦌) (footVertex WalkingCospan.one)) →
      Function.Surjective (mapπ₀ (HigherCat.hoPullback.map (f := x) (g := x) (f' := x') (g' := x')
        (𝟙 _) (𝟙 _) (overFibreMap g _) h₁ h₂)) →
      Function.Surjective (mapπ₀ (HigherCat.pathsMap (overFibreMap g
        (d.app (op ⦋0⦌) (footVertex WalkingCospan.one))) (sectionPointAt s _)
        (sectionPointAt s _))) := by
    intro x x' h₁ h₂ hx hs
    obtain rfl : x' = x ≫ overFibreMap g _ := (h₁.trans (Category.id_comp _)).symm
    subst hx
    exact hs
  refine key (coneEndPoint j (diagramSectionPoint s d))
    (coneEndPoint j (diagramSectionPoint s d ≫ postcomp d g.left (Over.w g)))
    (coneEndPoint_postcomp j g _) (coneEndPoint_postcomp j g _)
    (diagramSectionPoint_evalTo s d _) fun y => ?_
  obtain ⟨c, hc⟩ := h (e'.symm y)
  exact ⟨e c, (IsLocalAlong.apexLoopsEquiv_map hW hloc hl hr ha hW' hloc' hl' hr' g _ c).symm.trans
    ((congrArg e' hc).trans (e'.apply_symm_apply y))⟩

end LanglandsSpectral

end
