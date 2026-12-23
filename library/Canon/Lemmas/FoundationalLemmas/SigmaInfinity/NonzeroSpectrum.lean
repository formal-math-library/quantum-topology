import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.Spectra
import Canon.Lemmas.InfinityCat.CoherentNerveInitial
import Canon.Lemmas.InfinityCat.EilenbergMacLaneSquares
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.PointedSquareLift
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumObjectsLimits
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.Staircase
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.ZeroSpectrum

/-!
# An initial spectrum does not corepresent the infinite loop space

Some spectrum, the Eilenberg–MacLane spectrum of a group with two elements, has two homotopy
classes of points in its infinite loop space, while an initial spectrum has one class of maps to
it.  So no arrow from the point to the infinite loop space of an initial spectrum is universal,
and a functor constant at a spectrum with a universal arrow does not preserve small colimits.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_eilenbergMacLane_spectrum`.
* `FoundationalLemmas.SigmaInfinity.exists_spectrum_two_classes`.
* `FoundationalLemmas.SigmaInfinity.not_isUniversalArrow_of_isStronglyInitial`.
* `FoundationalLemmas.SigmaInfinity.not_preservesSmallColimits_const`.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
  InfinityCat.EilenbergMacLaneSquares

open InfinityFoundations (spectra omegaInfinity staircase staircaseSquare staircaseVertex)

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- Edges with equal classes after their targets are renamed have equal classes. -/
theorem homMk_eq_of_ofEq {X : SSet.{u}} {x y y' : X _⦋0⦌} (h : y = y') (a b : Edge x y) :
    Truncated.HomotopyCategory.homMk (a.ofEq rfl h).toTruncated =
        Truncated.HomotopyCategory.homMk (b.ofEq rfl h).toTruncated →
      Truncated.HomotopyCategory.homMk a.toTruncated =
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  subst h
  exact fun e => e

/-- The stage `0` of a group with two elements has two homotopy classes of points. -/
theorem exists_two_classes_stage_zero :
    ∃ a b : Edge (X := kanComplexNerve.{u}) kanComplexNerve.point.{u}
        (CoherentNerve.vertexOf (stage (ULift.{u} (ZMod 2)) 0)),
      Truncated.HomotopyCategory.homMk a.toTruncated ≠
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  have : Quasicategory kanComplexNerve.{u} := SSet.quasicategory_infinityCategoryOfSpaces
  let B := ULift.{u} (ZMod 2)
  let K : InfinityCat.Kan.{u} := DerivedGeometry.discreteKanComplex.obj B
  let s : K ⟶ stage B 0 := ObjectProperty.homMk
    (CartesianMonoidalCategory.lift (SSet.cocycleSpace.ofConst B)
      (SSet.cofreeCochains.lift fun _ => 0))
  let r : stage B 0 ⟶ K :=
    ObjectProperty.homMk (CartesianMonoidalCategory.fst _ _ ≫ SSet.cocycleSpace.toConst B)
  have hsr : s ≫ r = 𝟙 K := ObjectProperty.hom_ext _
    ((CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans
      (SSet.cocycleSpace.zeroIso B).inv_hom_id)
  have hv : CoherentNerve.vertexOf K = SpacesPoint.twoPoints.{u} :=
    SpacesPoint.vertex_ext _ _ rfl
  let S := (mapEdge s).ofEq hv rfl
  let R := (mapEdge r).ofEq rfl hv
  have hc : Truncated.HomotopyCategory.homMk S.toTruncated ≫
      Truncated.HomotopyCategory.homMk R.toTruncated =
        Truncated.HomotopyCategory.homMk (Edge.id SpacesPoint.twoPoints.{u}).toTruncated := by
    obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff s r (𝟙 K)).2 hsr
    rw [nerve.edgeMk_id] at c
    refine Truncated.HomotopyCategory.homMk_comp_homMk
      (((c.map (CoherentNerve.ofNerve InfinityCat.Kan.{u})).ofEq (f₀₁ := S) (f₁₂ := R)
        (f₀₂ := Edge.id _) rfl rfl ?_).toTruncated)
    exact (congrArg Edge.edge (Edge.map_id _ _)).trans
      (congrArg (kanComplexNerve.{u}.σ 0) (SpacesPoint.vertex_ext _ _ rfl))
  obtain ⟨e₀, e₁, he⟩ := SpacesPoint.exists_edges_ne.{u}
  let S' := Truncated.HomotopyCategory.homMk S.toTruncated
  let p₀ := Truncated.HomotopyCategory.homMk e₀.toTruncated
  let p₁ := Truncated.HomotopyCategory.homMk e₁.toTruncated
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{u}) (p₀ ≫ S')
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := kanComplexNerve.{u}) (p₁ ≫ S')
  refine ⟨a, b, fun hab => he.false (Classical.choice
    ((TwoCells.nonempty_compStruct_iff e₀ (Edge.id _) e₁).2 ?_))⟩
  have h := congrArg (· ≫ Truncated.HomotopyCategory.homMk R.toTruncated)
    ((ha.symm.trans hab).trans hb)
  simp only [Category.assoc] at h
  have hid := hc.trans (Truncated.HomotopyCategory.homMk_id _)
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans
    (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm)).trans
      (h.trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _)))))

/-- The Eilenberg–MacLane spectrum of a group with two elements: its term `n` is the stage
`n`. -/
theorem exists_eilenbergMacLane_spectrum :
    ∃ E : spectra.{u} _⦋0⦌, ∀ n, (pointedObjectCategory.forget infinityCategoryOfSpaces.{u}).app _
        ((evalAt _ (staircaseVertex n)).app _ E.1) =
      CoherentNerve.vertexOf (stage (ULift.{u} (ZMod 2)) n) := by
  let A := ULift.{u} (ZMod 2)
  let P : SSet.{u + 1} := pointedObjectCategory infinityCategoryOfSpaces.{u}
  let π : P ⟶ infinityCategoryOfSpaces.{u} := pointedObjectCategory.forget _
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory P := fullSubcomplex_isQuasicategory _
  obtain ⟨e⟩ := nonempty_edge_point_stage.{u} A 0
  let x₀ : P _⦋0⦌ := ⟨diagramVertex (yonedaEquiv.symm e.edge),
    (InfinityCat.mem_pointedObjectCategory_iff _).2 ((congrArg (IsHomTerminal _)
      ((congrArg (fun φ : Δ[1] ⟶ infinityCategoryOfSpaces.{u} ↦
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (homOfVertex_diagramVertex_eq _)).trans
          ((yonedaEquiv_symm_app_vertex_zero _).trans e.src_eq))).mpr isHomTerminal_pt)⟩
  have hx₀ : π.app _ x₀ = CoherentNerve.vertexOf (stage A 0) :=
    (evalAt_app_diagramVertex _ _).trans ((yonedaEquiv_symm_app_vertex_one _).trans e.tgt_eq)
  have step : ∀ n (x : {x : P _⦋0⦌ // π.app _ x = CoherentNerve.vertexOf (stage A n)}),
      ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ P,
        (IsZeroVertex P (s.app _ (unitSquareVertex 0 1)) ∧
          IsZeroVertex P (s.app _ (unitSquareVertex 1 0)) ∧
          IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) ∧
        s.app _ (unitSquareVertex 0 0) = x.1 ∧
          π.app _ (s.app _ (unitSquareVertex 1 1)) = CoherentNerve.vertexOf (stage A (n + 1)) := by
    intro n x
    obtain ⟨s, hs, h₁₀, h₀₁, h₀₀, h₁₁⟩ := exists_loopSquare A n
    obtain ⟨s', hs', hz₁₀, hz₀₁, h', h''⟩ :=
      exists_pointedSquare_of_isPullbackSquare s hs h₁₀ h₀₁ x.1 (x.2.trans h₀₀.symm)
    exact ⟨s', ⟨hz₀₁, hz₁₀, hs'⟩, h', h''.trans h₁₁⟩
  choose sq hl h₀ h₁ using step
  let x : (n : ℕ) → {x : P _⦋0⦌ // π.app _ x = CoherentNerve.vertexOf (stage A n)} :=
    Nat.rec ⟨x₀, hx₀⟩ fun n x ↦ ⟨_, h₁ n x⟩
  obtain ⟨G, hG⟩ := InfinityFoundations.staircase.exists_desc (T := Δ[0])
    (fun n => CartesianMonoidalCategory.fst _ _ ≫ sq n (x n)) (fun n => by
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, SSet.const_comp, SSet.const_comp]
      exact congrArg (_ ≫ SSet.const ·) (h₀ (n + 1) (x (n + 1))).symm)
  let J : (staircase.{u + 1} : SSet.{u + 1}) ⟶ staircase.{u + 1} ⊗ Δ[0] :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have hJ : ∀ n, staircaseSquare n ≫ J ≫ G = sq n (x n) := fun n => by
    have e : staircaseSquare n ≫ J = CartesianMonoidalCategory.lift (𝟙 _)
        (stdSimplex.isTerminalObj₀.from _) ≫ staircaseSquare n ▷ Δ[0] := by
      rw [CartesianMonoidalCategory.lift_whiskerRight]
      exact (CartesianMonoidalCategory.comp_lift _ _ _).trans (by
        rw [Category.comp_id, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) _])
    rw [reassoc_of% e, hG, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  let E : spectra.{u} _⦋0⦌ := ⟨diagramVertex (J ≫ G),
    (InfinityFoundations.spectra.objects.mem_iff _).2 fun n => by
    rw [homOfVertex_diagramVertex_eq, hJ]
    exact hl n (x n)⟩
  refine ⟨E, fun n => (congrArg (π.app _) ?_).trans (x n).2⟩
  refine (evalAt_app_diagramVertex _ _).trans ?_
  have hv : (staircaseSquare.{u + 1} n).app _ (unitSquareVertex 0 0) = staircaseVertex n :=
    Subtype.ext (ComposableArrows.ext₀ rfl)
  rw [← hv]
  exact (congrArg (fun φ => φ.app _ (unitSquareVertex 0 0)) (hJ n)).trans (h₀ n (x n))

/-- Some spectrum has two homotopy classes of points in its infinite loop space. -/
theorem exists_spectrum_two_classes :
    ∃ (E : spectra.{u} _⦋0⦌)
      (a b : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ E)),
      Truncated.HomotopyCategory.homMk a.toTruncated ≠
        Truncated.HomotopyCategory.homMk b.toTruncated := by
  obtain ⟨E, hE⟩ := exists_eilenbergMacLane_spectrum.{u}
  obtain ⟨a, b, hab⟩ := exists_two_classes_stage_zero.{u}
  exact ⟨E, a.ofEq rfl (hE 0).symm, b.ofEq rfl (hE 0).symm,
    fun h => hab (homMk_eq_of_ofEq (hE 0).symm a b h)⟩

/-- An arrow from the point to the infinite loop space of an initial spectrum is not universal. -/
theorem not_isUniversalArrow_of_isStronglyInitial {S : spectra.{u} _⦋0⦌}
    (hS : IsStronglyInitial S)
    (e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S)) :
    ¬ IsUniversalArrow omegaInfinity.{u} e := fun he => by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨E, a, b, hab⟩ := exists_spectrum_two_classes.{u}
  obtain ⟨g, hg⟩ := he.exists_compStruct a
  obtain ⟨g', hg'⟩ := he.exists_compStruct b
  obtain ⟨hu⟩ := nonempty_unique_hom_of_isStronglyInitial (y := E) hS
  have hgg : Truncated.HomotopyCategory.homMk g.toTruncated =
      Truncated.HomotopyCategory.homMk g'.toTruncated := (hu.uniq _).trans (hu.uniq _).symm
  refine hab (((TwoCells.nonempty_compStruct_iff _ _ _).1 hg).symm.trans
    (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 hg')))
  exact congrArg (_ ≫ ·) (congrArg ((hoFunctor.map omegaInfinity.{u}).toFunctor.map) hgg)

/-- The ∞-category of spaces has an initial object, the empty space. -/
theorem exists_isHomInitial_spaces :
    ∃ x : infinityCategoryOfSpaces.{u} _⦋0⦌, IsHomInitial infinityCategoryOfSpaces.{u} x := by
  have : Quasicategory kanComplexNerve.{u} := SSet.quasicategory_infinityCategoryOfSpaces
  let Z : SSet.{u} := (CategoryTheory.Functor.const _).obj PEmpty
  have hZ : ∀ m, IsEmpty (Z.obj m) := fun _ => inferInstanceAs (IsEmpty PEmpty)
  let K : InfinityCat.Kan.{u} := ⟨Z, kanComplex_of_isEmpty_vertices (hZ _)⟩
  refine ⟨CoherentNerve.vertexOf K, IsStronglyInitial.isHomInitial
    (CoherentNerve.isStronglyInitial_of_initial (C := InfinityCat.Kan.{u}) K (fun y d => ?_) _ rfl)⟩
  exact
    { default := ⟨fun m _ => ↾fun z => (hZ m).elim z, fun _ _ => by ext z; exact (hZ _).elim z⟩
      uniq := fun a => CategoryTheory.Functor.HomObj.ext (funext fun m => funext fun f => by
        ext z
        exact (hZ m).elim z) }

/-- A functor constant at a spectrum with a universal arrow from the point does not preserve small
colimits. -/
theorem not_preservesSmallColimits_const {S : spectra.{u} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (omegaInfinity.{u}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{u} e) :
    ¬ SSet.PreservesSmallColimits.{u}
      (SSet.const S : infinityCategoryOfSpaces.{u} ⟶ spectra.{u}) := fun h => by
  have := InfinityFoundations.quasicategory_spectra.{u}
  obtain ⟨x, hx⟩ := exists_isHomInitial_spaces.{u}
  have hS := isHomInitial_app_of_preservesSmallColimits h hx
  rw [SSet.const_app_vertex] at hS
  exact not_isUniversalArrow_of_isStronglyInitial (isStronglyInitial_of_isHomInitial hS) e he

end FoundationalLemmas.SigmaInfinity
