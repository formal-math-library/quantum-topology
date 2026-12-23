import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialBaseChange
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SatakeTheory.DerivedFoundations.SpectrumShifts
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration

/-!
# Mapping spaces of the zero infinity-category, and spectra without points

The functors of mapping spaces of the zero infinity-category are those with contractible values.  A
spectrum with a contractible infinite loop space need not be zero: the point is the loop space of a
discrete space, so it can be put in front of the terms of an Eilenberg–MacLane spectrum.

## Main results

* `FurtherNotions.MappingSpectrum.isClassifiedBySpaces_twistedDiagonal_point`.
* `FurtherNotions.MappingSpectrum.exists_spectrum_of_loopSquares`: spectra from sequences of spaces.
* `FurtherNotions.MappingSpectrum.exists_isHomTerminal_not_isZeroVertex`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen SSet.cofreeCochains SSet.ZeroCategory InfinityCat
  InfinityCat.EilenbergMacLaneSquares

open InfinityFoundations (IsClassifiedBySpaces classifiedFibration spectra omegaInfinity staircase
  staircaseSquare staircaseVertex)

noncomputable section

namespace FurtherNotions.MappingSpectrum

/-- Every vertex of a contractible simplicial set is initial. -/
theorem isStronglyInitial_of_trivialFibrations {X : SSet.{w}} (hX : trivialFibrations (toUnit X))
    (x : X _⦋0⦌) : IsStronglyInitial x :=
  have := (isStableCategory_of_isTerminal (isTerminalTensorUnit (C := SSet.{w}))).quasicategory
  .of_trivialFibrations hX
    (isStronglyInitial_of_isHomInitial (isZeroVertex_of_isTerminal isTerminalTensorUnit _).1)

/-- **The mapping spaces of the zero infinity-category are contractible**, and every functor with
contractible values is its functor of mapping spaces. -/
theorem isClassifiedBySpaces_twistedDiagonal_point
    {F : (Δ[0] : SSet.{w + 1}).op ⊗ Δ[0] ⟶ kanComplexNerve.{w}}
    (hF : ∀ b, IsHomTerminal kanComplexNerve.{w} (F.app _ b)) :
    IsClassifiedBySpaces (twistedDiagonal Δ[0]) F := by
  have hB : IsTerminal ((Δ[0] : SSet.{w + 1}).op ⊗ Δ[0]) :=
    isTerminalTensor isTerminalStdSimplexZeroOp stdSimplex.isTerminalObj₀
  have hE : IsTerminal (edgewiseSubdivision.obj (Δ[0] : SSet.{w + 1})) :=
    IsTerminal.isTerminalObj ((Functor.whiskeringLeft _ _ _).obj _) _ stdSimplex.isTerminalObj₀
  have := (isStableCategory_of_isTerminal hB).quasicategory
  have := isIso_of_isTerminal hE hB (twistedDiagonal Δ[0])
  let b : ((Δ[0] : SSet.{w + 1}).op ⊗ Δ[0]) _⦋0⦌ := yonedaEquiv (hB.from _)
  have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ hB (SSet.const b : Δ[0] ⟶ _)
  obtain ⟨e⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre F b
  have hT : trivialFibrations (toUnit (classifiedFibration F)) := by
    rw [toUnit_unique (toUnit (classifiedFibration F))
      ((inv (pullback.fst (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ _)) ≫ e.hom) ≫
        toUnit _)]
    exact (MorphismProperty.cancel_left_of_respectsIso (MorphismProperty.monomorphisms _).rlp _ _).2
      (hF b _)
  obtain ⟨y⟩ := nonempty_hom_of_trivialFibrations_toUnit hT
  have hp : leftFibrations (twistedDiagonal (Δ[0] : SSet.{w + 1})) :=
    MorphismProperty.rlp_of_isIso _ _
  exact ⟨hp, (SatakeTheory.ClassifiedFibration.exists_isEquivalenceOver_iff hp
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj F) (isStronglyInitial_of_trivialFibrations
      (trivialFibrations_toUnit_of_isTerminal hE) (yonedaEquiv (hE.from _)))).2
        ⟨yonedaEquiv y, simplex_eq hB _ _, isStronglyInitial_of_trivialFibrations hT _⟩⟩

/-- **A sequence of spaces, each the loop space of the next, is the sequence of terms of a
spectrum.** -/
theorem exists_spectrum_of_loopSquares {X : ℕ → infinityCategoryOfSpaces.{w} _⦋0⦌}
    (e : Edge kanComplexNerve.point.{w} (X 0))
    (hX : ∀ n, ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 0 1)) ∧
        s.app _ (unitSquareVertex 0 0) = X n ∧ s.app _ (unitSquareVertex 1 1) = X (n + 1)) :
    ∃ E : spectra.{w} _⦋0⦌, ∀ n, (pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _
        ((evalAt _ (staircaseVertex n)).app _ E.1) = X n := by
  let P : SSet.{w + 1} := pointedObjectCategory infinityCategoryOfSpaces.{w}
  let π : P ⟶ infinityCategoryOfSpaces.{w} := pointedObjectCategory.forget _
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory P := fullSubcomplex_isQuasicategory _
  let x₀ : P _⦋0⦌ := ⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{w} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr isHomTerminal_pt)⟩
  have step : ∀ n (x : {x : P _⦋0⦌ // π.app _ x = X n}),
      ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ P,
        (IsZeroVertex P (s.app _ (unitSquareVertex 0 1)) ∧
          IsZeroVertex P (s.app _ (unitSquareVertex 1 0)) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) ∧
        s.app _ (unitSquareVertex 0 0) = x.1 ∧
          π.app _ (s.app _ (unitSquareVertex 1 1)) = X (n + 1) := fun n x => by
    obtain ⟨s, hs, h₁₀, h₀₁, h₀₀, h₁₁⟩ := hX n
    obtain ⟨s', hs', hz₁₀, hz₀₁, h', h''⟩ :=
      exists_pointedSquare_of_isPullbackSquare s hs h₁₀ h₀₁ x.1 (x.2.trans h₀₀.symm)
    exact ⟨s', ⟨hz₀₁, hz₁₀, hs'⟩, h', h''.trans h₁₁⟩
  choose sq hl h₀ h₁ using step
  let x : (n : ℕ) → {x : P _⦋0⦌ // π.app _ x = X n} :=
    Nat.rec ⟨x₀, (evalAt_app_diagramVertex _ _).trans
      ((yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)⟩ fun n x ↦ ⟨_, h₁ n x⟩
  obtain ⟨G, hG⟩ := InfinityFoundations.staircase.exists_desc (T := Δ[0])
    (fun n => fst _ _ ≫ sq n (x n)) fun n => by
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg (_ ≫ SSet.const ·) (h₀ (n + 1) (x (n + 1))).symm
  let J : (staircase.{w + 1} : SSet.{w + 1}) ⟶ staircase.{w + 1} ⊗ Δ[0] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hJ : ∀ n, staircaseSquare n ≫ J ≫ G = sq n (x n) := fun n => by
    have e : staircaseSquare n ≫ J =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ staircaseSquare n ▷ Δ[0] := by
      rw [lift_whiskerRight]
      exact (comp_lift _ _ _).trans (by
        rw [Category.comp_id, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) _])
    rw [reassoc_of% e, hG, lift_fst_assoc, Category.id_comp]
  refine ⟨⟨diagramVertex (J ≫ G), (InfinityFoundations.spectra.objects.mem_iff _).2 fun n => by
    rw [homOfVertex_diagramVertex_eq, hJ]
    exact hl n (x n)⟩, fun n => (congrArg (π.app _) ?_).trans (x n).2⟩
  refine (evalAt_app_diagramVertex _ _).trans ?_
  have hv : (staircaseSquare.{w + 1} n).app _ (unitSquareVertex 0 0) = staircaseVertex n :=
    Subtype.ext (ComposableArrows.ext₀ rfl)
  rw [← hv]
  exact (congrArg (fun φ => φ.app _ (unitSquareVertex 0 0)) (hJ n)).trans (h₀ n (x n))

variable (A : Type w) [AddCommGroup A]

/-- The inclusion of the component of zero in the stage `0` is a Kan fibration. -/
theorem fibration_zeroComponent :
    Fibration (lift (cocycleSpace.lift 0 coboundary_zero) (𝟙 _) :
      allDegrees A ⟶ cocycleSpace A 0 ⊗ allDegrees A) := by
  refine (fibration_iff _).2 fun X Y j hj => ?_
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  refine ⟨fun {f g} sq => ⟨⟨⟨g ≫ snd _ _, ?_, ?_⟩⟩⟩⟩
  · rw [← reassoc_of% sq.w, lift_snd, Category.comp_id]
  · refine CartesianMonoidalCategory.hom_ext _ _ (cocycleSpace.hom_ext (funext fun v => ?_))
      (by rw [Category.assoc, lift_snd, Category.comp_id])
    rw [Category.assoc, lift_fst, pullCochain_comp, cocycleSpace.pullCochain_lift]
    have hk : stdSimplex.obj₀Equiv.symm k ∈ Λ[m + 1, k].obj (op ⦋0⦌) :=
      (mem_horn_iff_notMem_range _ _).2 (by
        obtain ⟨l, hl⟩ := exists_ne k
        exact ⟨l, hl, by rintro ⟨_, h⟩; exact hl h.symm⟩)
    have h := congrArg (fun φ : (Λ[m + 1, k] : SSet.{w}) ⟶ cocycleSpace A 0 ⊗ allDegrees A =>
      pullCochain (φ ≫ fst _ _) cocycleSpace.gen ⟨_, hk⟩) sq.w
    rw [Category.assoc, lift_fst, Category.assoc, pullCochain_comp, cocycleSpace.pullCochain_lift,
      pullCochain_comp] at h
    exact h.trans (cocycle_zero_apply_eq _ (cocycleSpace.coboundary_pullCochain_gen _) _ _)

/-- **The loop space of the stage `0`**, which is discrete up to homotopy, is contractible. -/
theorem exists_loopSquare_total :
    ∃ s : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w},
      IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 1 0)) ∧
        IsHomTerminal _ (s.app _ (unitSquareVertex 0 1)) ∧
        s.app _ (unitSquareVertex 0 0) = CoherentNerve.vertexOf (total A) ∧
        s.app _ (unitSquareVertex 1 1) = CoherentNerve.vertexOf (stage A 0) := by
  let p : total A ⟶ stage A 0 :=
    ObjectProperty.homMk (lift (cocycleSpace.lift 0 coboundary_zero) (𝟙 _))
  have : Fibration p.hom := fibration_zeroComponent A
  have : Mono p.hom := (SplitMono.mk (snd _ _) (lift_snd _ _)).mono
  obtain ⟨s, hs, h₀₀, h₁₀, h₀₁, h₁₁⟩ := exists_isPullbackSquare_spaces p p (𝟙 _) (𝟙 _)
    (IsKernelPair.id_of_mono p.hom)
  exact ⟨s, hs, h₁₀.symm ▸ isHomTerminal_total A, h₀₁.symm ▸ isHomTerminal_total A, h₀₀, h₁₁⟩

/-- **Some spectrum other than zero has a contractible infinite loop space.** -/
theorem exists_isHomTerminal_not_isZeroVertex : ∃ E : spectra.{w} _⦋0⦌,
    IsHomTerminal infinityCategoryOfSpaces.{w} (omegaInfinity.{w}.app _ E) ∧
      ¬ IsZeroVertex spectra.{w} E := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  let A := ULift.{w} (ZMod 2)
  let X : ℕ → infinityCategoryOfSpaces.{w} _⦋0⦌ := fun n =>
    Nat.casesOn n (CoherentNerve.vertexOf (total A)) fun n => CoherentNerve.vertexOf (stage A n)
  let e := (mapEdge (K := kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩) (L := total A)
    (ObjectProperty.homMk (cofreeCochains.lift fun _ => 0))).ofEq (SpacesPoint.vertex_ext _ _ rfl)
      rfl
  obtain ⟨E, hE⟩ := exists_spectrum_of_loopSquares (X := X) e fun n =>
    Nat.casesOn n (exists_loopSquare_total A) (exists_loopSquare A)
  refine ⟨E, (hE 0).symm ▸ isHomTerminal_total A, fun h => not_isHomTerminal_stage_zero.{w} ?_⟩
  exact (congrArg (IsHomTerminal _) (hE 1)).mp ((isZeroVertex_pointedObject_iff _).1
    (SatakeTheory.DerivedFoundations.isZeroVertex_term
      ⟨_, isZeroVertex_constPointedObject isHomTerminal_pt⟩ h 1))

end FurtherNotions.MappingSpectrum
