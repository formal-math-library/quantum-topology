import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.NonzeroSpectrum
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.FoundationalLemmas.Spectrification.LocalizationBelowExistence
import Canon.Lemmas.FoundationalLemmas.SpectrificationBelow.SupportedObject
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension

/-!
# `L_n` on pointed spaces is not truncation

Pointed spaces form a pointed quasicategory with finite limits, so `L_n` exists on their
prespectrum objects. An Eilenberg–MacLane space `K(ℤ/2, 1)` has the nonzero loop object `ℤ/2`, so
for the prespectrum object with this entry at `(n, n)` and zero elsewhere, `L_n` has a nonzero
entry at `(n - 1, n - 1)`: below `n` it puts loop objects, not zero.

## Main results

* `FoundationalLemmas.SpectrificationBelow.hasFiniteColimits_op_pointedSpaces`
* `FoundationalLemmas.SpectrificationBelow.exists_isLocalizationBelow_nonzero_below`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat.EilenbergMacLaneSquares (stage)

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

/-- The opposite of pointed spaces has finite colimits: pointed spaces have finite limits. -/
theorem hasFiniteColimits_op_pointedSpaces :
    SSet.HasFiniteColimits infinityCategoryOfPointedSpaces.{w}.op := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := quasicategory_infinityCategoryOfPointedSpaces.{w}
  intro K hK p
  have : Quasicategory infinityCategoryOfPointedSpaces.{w}.op := SSet.JoyalHorn.quasicategory_op
  have hC : InfinityCat.HasColimitsOfShape K infinityCategoryOfPointedSpaces.{w}.op :=
    SigmaInfinity.hasColimitsOfShape_op_of_isFinalCone fun q =>
      InfinityCat.exists_isFinalCone_pointedObject
        (fun p => SigmaInfinity.exists_isFinalCone_spaces_of_cospans
          SigmaInfinity.exists_isFinalCone_spaces_cospan K.op
          (fun m => have := Finite.of_equiv _ (opObjEquiv (X := K) (n := m)).symm
            Countable.toSmall _) p)
        ⟨_, isHomTerminal_pt⟩ q
  obtain ⟨h, y, hp, hh⟩ := hC p
  obtain ⟨c, hc, ha⟩ := SSet.exists_coconeCylinder_eq (p := p) h y hp hh.1
  exact ⟨c, InfinityCat.IsColimitCocone.sset (by rwa [hc, ha])⟩

/-- There is at most one morphism of the homotopy category into a final object. -/
theorem subsingleton_hom_of_isHomTerminal {C : SSet.{w}} [Quasicategory C] {t : C _⦋0⦌}
    (ht : IsHomTerminal C t) (x : C _⦋0⦌) : Subsingleton (hoObj x ⟶ hoObj t) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine ⟨fun f g => ?_⟩
  obtain ⟨F, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq f
  obtain ⟨G, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq g
  exact (InfinityCat.homotopyHom_eq_iff_opposite F G).2
    ((InfinityCat.subsingleton_hom_of_isHomInitial
      ((isHomTerminal_iff_isHomInitial_op _ _).1 ht) _).elim _ _)

/-- A pullback square of pointed spaces with zero off-diagonal corners and a nonzero first
corner: the loop space of `K(ℤ/2, 1)` is `ℤ/2`. -/
theorem exists_loopSquare_ne_zero :
    ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfPointedSpaces.{w},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsZeroVertex _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsZeroVertex _ (s.app _ (unitSquareVertex 0 1)) ∧
        ¬ IsZeroVertex _ (s.app _ (unitSquareVertex 0 0)) := by
  let A := ULift.{w} (ZMod 2)
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := quasicategory_infinityCategoryOfPointedSpaces.{w}
  let π := pointedObjectCategory.forget infinityCategoryOfSpaces.{w}
  obtain ⟨e⟩ := InfinityCat.EilenbergMacLaneSquares.nonempty_edge_point_stage.{w} A 0
  let x₀ : infinityCategoryOfPointedSpaces.{w} _⦋0⦌ :=
    ⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{w} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((SSet.yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr isHomTerminal_pt)⟩
  have hx₀ : π.app _ x₀ = CoherentNerve.vertexOf (stage A 0) :=
    (evalAt_app_diagramVertex (yonedaEquiv.symm e.edge)
      (stdSimplex.obj₀Equiv.symm 1)).trans
      ((SSet.yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)
  obtain ⟨s, hs, h₁₀, h₀₁, h₀₀, -⟩ := InfinityCat.EilenbergMacLaneSquares.exists_loopSquare A 0
  obtain ⟨t, ht, hz₁₀, hz₀₁, htx, -⟩ :=
    InfinityCat.exists_pointedSquare_of_isPullbackSquare s hs h₁₀ h₀₁ x₀ (hx₀.trans h₀₀.symm)
  refine ⟨t, ht, hz₁₀, hz₀₁, fun hzero => ?_⟩
  rw [htx] at hzero
  obtain ⟨a, b, hab⟩ := SigmaInfinity.exists_two_classes_stage_zero.{w}
  have hpt := InfinityCat.isZeroVertex_constPointedObject
    (isHomTerminal_pt : IsHomTerminal infinityCategoryOfSpaces.{w} _)
  let i : hoObj x₀ ≅ _ := (InfinityCat.isZero_hoObj hzero).iso (InfinityCat.isZero_hoObj hpt)
  let j : hoObj (CoherentNerve.vertexOf (stage A 0)) ≅ _ :=
    eqToIso (congrArg hoObj hx₀.symm) ≪≫ (hoFunctor.map π).toFunctor.mapIso i
  refine hab ((cancel_mono j.hom).1
    ((subsingleton_hom_of_isHomTerminal ?_ _).elim _ _))
  change IsHomTerminal infinityCategoryOfSpaces.{w}
    ((evalAt _ (stdSimplex.obj₀Equiv.symm 1)).app _
      (diagramVertex (SSet.const kanComplexNerve.point.{w} : Δ[1] ⟶ infinityCategoryOfSpaces)))
  rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  exact isHomTerminal_pt

/-- `L_n` keeps the entries on and above `n`. -/
theorem gridValue_app_of_isLocalizationBelow {C : SSet.{w}} {n : ℤ}
    {L : (prespectrumObjects C : SSet.{w}) ⟶ (prespectrumObjects C : SSet.{w})}
    (h : IsLocalizationBelow C n L) (X : (prespectrumObjects C : SSet.{w}) _⦋0⦌) :
    gridValue C (L.app _ X).1 (n, n) = gridValue C X.1 (n, n) := by
  have e : belowInclusion n ≫ homOfVertex (L.app _ X).1 =
      belowInclusion n ≫ homOfVertex X.1 := by
    rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
    exact congrArg homOfVertex
      (congrArg (fun f : (prespectrumObjects C : SSet.{w}) ⟶ _ ↦ f.app _ X) h.2.1)
  exact congrArg (fun f : _ ⟶ C => f.app _ (gridVertex ⟨(n, n), Or.inr le_rfl⟩)) e

/-- **`L_n` on pointed spaces is not zero below `n`**: it exists, and some prespectrum object goes
to one with a nonzero entry at `(n - 1, n - 1)`. -/
theorem exists_isLocalizationBelow_nonzero_below (n : ℤ) :
    infinityCategoryOfPointedSpaces.{w}.Quasicategory ∧
      SSet.HasFiniteColimits infinityCategoryOfPointedSpaces.{w}.op ∧
      (∃ L, IsLocalizationBelow infinityCategoryOfPointedSpaces.{w} n L) ∧
      ∃ X : (prespectrumObjects infinityCategoryOfPointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌,
        ∀ L, IsLocalizationBelow infinityCategoryOfPointedSpaces.{w} n L →
          ¬ IsZeroVertex _
            (gridValue infinityCategoryOfPointedSpaces.{w} (L.app _ X).1 (n - 1, n - 1)) := by
  have := quasicategory_infinityCategoryOfPointedSpaces.{w}
  obtain ⟨L, hL, -⟩ := Spectrification.exists_isLocalizationBelow
    hasFiniteColimits_op_pointedSpaces.{w} n
  obtain ⟨s, hs, h₁₀, h₀₁, h₀₀⟩ := exists_loopSquare_ne_zero.{w}
  obtain ⟨X, hX⟩ := exists_prespectrum_gridValue ⟨_, h₁₀⟩ n (s.app _ (unitSquareVertex 1 1))
  refine ⟨this, hasFiniteColimits_op_pointedSpaces, ⟨L, hL⟩, X, fun L h hz => h₀₀ ?_⟩
  let Z := homOfVertex (L.app _ X).1
  have hsq := (Spectrification.hasPullbackSquaresBelow_iff n Z).2
    (Spectrification.isPullbackSquareOf_of_isLocalizationBelow
      hasFiniteColimits_op_pointedSpaces h X) (n - 1) (by omega)
  have hv : ∀ i j : Fin 2, (Spectrification.squareMap (n - 1) ≫ Z).app _ (unitSquareVertex i j) =
      gridValue infinityCategoryOfPointedSpaces.{w} (L.app _ X).1
        (n - 1 + ((i : Fin 2) : ℤ), n - 1 + ((j : Fin 2) : ℤ)) := fun i j =>
    congrArg (Z.app _) (Spectrification.gridChain_ext fun l =>
      (Spectrification.stageSquare_obj (n - 1) _ l).trans (by
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl))
  have hoff := (vertex_mem_fullSubcomplex_iff_pred _ _).1 (L.app _ X).2
  have hkeep := gridValue_app_of_isLocalizationBelow h X
  refine isZeroVertex_corner (C := infinityCategoryOfPointedSpaces.{w}) ?_ ?_ h₁₀ h₀₁ ?_ hsq hs ?_
  · rw [hv]; exact hoff _ _ (by simp; omega)
  · rw [hv]; exact hoff _ _ (by simp)
  · rw [hv]
    simpa using hkeep.trans hX
  · rw [hv]
    simpa using hz

end FoundationalLemmas.SpectrificationBelow

end
