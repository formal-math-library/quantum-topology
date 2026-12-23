import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SpectrificationBelow
import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalKanExtension
import Canon.Lemmas.FoundationalLemmas.Spectrification.GridExtension
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FinalOverCalculus
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Stable.BiCartesianCriterion
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The localizations `L_n` exist in every quasi-category with finite limits

Let `C` be a quasi-category. A diagram on `ℤ × ℤ` whose squares at the diagonal points below `n`
are pullback squares is, with the identity as counit, the right Kan extension of its restriction
to `Q_n`. If moreover the opposite of `C` has finite colimits, every diagram on `Q_n` extends to
one with this property, functorially; so a localization `L_n` exists, and conversely the right Kan
extensions from `Q_n` have pullback squares below `n`.

## Main results

* `FoundationalLemmas.Spectrification.isRightKanExtension_of_isPullbackSquareOf`: the right Kan
  extensions.
* `FoundationalLemmas.Spectrification.isPullbackSquareOf_of_isRightKanExtension`: their squares are
  pullbacks.
* `FoundationalLemmas.Spectrification.exists_isLocalizationBelow`: existence of `L_n`.
* `FoundationalLemmas.Spectrification.isPullbackSquareOf_of_isLocalizationBelow`: the values of
  every `L_n`
  have pullback squares below `n`.
* `FoundationalLemmas.Spectrification.mem_essImage_iff_isPullbackSquareOf`: the essential image of
  `L_n`
  consists of the prespectrum objects with pullback squares below `n`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat
open MonoidalClosed (curry uncurry pre)

noncomputable section

namespace FoundationalLemmas.Spectrification

open SSet

variable {C : SSet.{u}}

/-- A map restricted to a full part of final vertices over it that meets every fibre lifts
against the boundary inclusions. -/
theorem hasLiftingProperty_fullSubcomplex_of_isFinalOver {X Y : SSet.{u}} {π : X ⟶ Y}
    {P : Set (X _⦋0⦌)} (hP : ∀ z ∈ P, IsFinalOver π z)
    (hsurj : ∀ c : Y _⦋0⦌, ∃ z ∈ P, π.app _ z = c) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      ((InfinityCat.fullSubcomplex X P).ι ≫ π) := by
  refine ⟨fun {σ τ} sq => ?_⟩
  match n with
  | 0 =>
    obtain ⟨z, hz, hzc⟩ := hsurj (SSet.yonedaEquiv τ)
    have : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) := ⟨fun w => absurd w.2 (by simp [boundary_zero])⟩
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
               fac_left := hom_ext_of_isEmpty_vertex _ _
               fac_right := SSet.yonedaEquiv.injective ?_ }⟩⟩
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hzc)
  | k + 1 =>
    obtain ⟨l, hl, hlπ⟩ := hP (σ.app _ (boundaryVertex k (Fin.last _))).1
      ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ _).2) k
      (σ ≫ (InfinityCat.fullSubcomplex X P).ι) τ ((Category.assoc _ _ _).trans sq.w) rfl
    have hrange : Subcomplex.range l ≤ InfinityCat.fullSubcomplex X P :=
      range_le_fullSubcomplex _ fun y => by
        have hy : y ∈ (∂Δ[k + 1] : (Δ[k + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
          simp [boundary_obj_eq_univ]
        exact (congrArg (fun φ => φ.app _ ⟨y, hy⟩) hl).symm ▸
          (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨y, hy⟩).2
    exact ⟨⟨{ l := Subcomplex.lift l hrange
              fac_left := by
                rw [← cancel_mono (InfinityCat.fullSubcomplex X P).ι, Category.assoc,
                  Subcomplex.lift_ι, hl]
              fac_right := by rw [Subcomplex.lift_ι_assoc, hlπ] }⟩⟩

/-- A diagram with pullback squares below `n` is final over its restriction to `Q_n`. -/
theorem isFinalOver_pre_belowInclusion [Quasicategory C] {n : ℤ}
    (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C) (hZ : HasPullbackSquaresBelow n Z) :
    IsFinalOver ((pre (belowInclusion.{u} n)).app C) (homVertexEquiv _ C Z) := by
  rw [← belowStageIso_hom_ι, pre_app_comp]
  refine IsFinalOver.comp (isFinalOver_pre_belowStage Z hZ)
    (isFinalOver_of_hasLiftingProperty (fun k => ?_) _)
  have : IsIso ((pre (belowStageIso.{u} n).hom).app C) :=
    ⟨(pre (belowStageIso.{u} n).inv).app C,
      by rw [← pre_app_comp, Iso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app],
      by rw [← pre_app_comp, Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]⟩
  infer_instance

/-- Diagrams as vertices of simplicial sets of maps. -/
theorem homVertexEquiv_eq_diagramVertex {A : SSet.{u}} (p : A ⟶ C) :
    homVertexEquiv A C p = diagramVertex p := by
  apply Functor.functorHom_ext
  intro _ _
  rfl

/-- **A diagram on the grid with pullback squares at all diagonal points below `n` is, with the
identity as counit, the right Kan extension of its restriction to `Q_n`.** -/
theorem isRightKanExtension_of_isPullbackSquareOf [Quasicategory C] {n : ℤ}
    (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C)
    (hZ : ∀ i < n, IsPullbackSquareOf C
      (Z.app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      (Z.app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))) :
    IsRightKanExtension (belowInclusion.{u} n) (belowInclusion n ≫ Z) Z
      (snd _ _ ≫ belowInclusion n ≫ Z) := by
  refine isRightKanExtension_of_isFinalOver _ _ ?_
  rw [← homVertexEquiv_eq_diagramVertex]
  exact isFinalOver_pre_belowInclusion Z ((hasPullbackSquaresBelow_iff n Z).2 hZ)

/-- The objects under two terminal vertices of a comma over a vertex are equivalent. -/
theorem exists_invertible_of_isHomTerminal {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (p : X ⟶ Y) (q : (Δ[0] : SSet.{u}) ⟶ Y) (v v' : (comma p q) _⦋0⦌)
    (hv : IsHomTerminal _ v) (hv' : IsHomTerminal _ v') :
    ∃ e : Edge ((comma.toProd p q ≫ fst _ _).app _ v) ((comma.toProd p q ≫ fst _ _).app _ v'),
      X.IsInvertibleEdge e.edge := by
  obtain ⟨y, rfl⟩ : ∃ y, const y = q :=
    ⟨SSet.yonedaEquiv q, (yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩
  have := quasicategory_comma_const p y
  have h := (isStronglyFinal_iff_isHomTerminal v).2 hv
  have h' := (isStronglyFinal_iff_isHomTerminal v').2 hv'
  obtain ⟨e⟩ := h'.nonempty_edge v
  exact ⟨e.map _, LocalizationExistence.isInvertibleEdge_app (comma.toProd p (const y) ≫ fst _ _)
    ((isInvertibleEdge_iff_edge e).1 (h.isInvertibleEdge h' e))⟩

variable [Quasicategory C] (hC : HasFiniteColimits C.op)

include hC in
/-- Every diagram on `Q_n` extends to the grid with pullback squares below `n`. -/
theorem exists_extension_belowInclusion {n : ℤ}
    (τ : nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}) ⟶ C) :
    ∃ Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C,
      belowInclusion n ≫ Z = τ ∧ HasPullbackSquaresBelow n Z := by
  obtain ⟨Z, hZ, hsq⟩ := exists_hasPullbackSquaresBelow hC ((belowStageIso n).inv ≫ τ)
  refine ⟨Z, ?_, hsq⟩
  rw [← belowStageIso_hom_ι, Category.assoc, hZ, Iso.hom_inv_id_assoc]

include hC in
/-- **Localizations `L_n` exist** on the prespectrum objects of a quasi-category whose opposite
has finite colimits, with pullback squares at the diagonal points below `n` in their values. -/
theorem exists_isLocalizationBelow (n : ℤ) :
    ∃ L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u}),
      IsLocalizationBelow C n L ∧
      ∀ (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌), ∀ i < n, IsPullbackSquareOf C
        ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
        ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) := by
  let P : Set (((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌) :=
    {Z | HasPullbackSquaresBelow n ((homVertexEquiv _ C).symm Z)}
  obtain ⟨g, -, hg, -⟩ := exists_section_homotopy_over
    ((InfinityCat.fullSubcomplex _ P).ι ≫ (pre (belowInclusion.{u} n)).app C)
    (hasLiftingProperty_fullSubcomplex_of_isFinalOver
      (fun z hz => by
        rw [← (homVertexEquiv _ C).apply_symm_apply z]
        exact isFinalOver_pre_belowInclusion _ hz)
      fun c => by
        obtain ⟨Z, hZ, hsq⟩ := exists_extension_belowInclusion hC
          ((homVertexEquiv _ C).symm c)
        refine ⟨homVertexEquiv _ C Z, ?_, ?_⟩
        · change HasPullbackSquaresBelow n ((homVertexEquiv _ C).symm _)
          rwa [Equiv.symm_apply_apply]
        · rw [pre_app_homVertexEquiv, hZ, Equiv.apply_symm_apply])
  let Φ : (prespectrumObjects C : SSet.{u}) ⟶ (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C :=
    (prespectrumObjects C).ι ≫ (pre (belowInclusion.{u} n)).app C ≫ g ≫
      (InfinityCat.fullSubcomplex _ P).ι
  have hΦ : Φ ≫ (pre (belowInclusion.{u} n)).app C =
      (prespectrumObjects C).ι ≫ (pre (belowInclusion.{u} n)).app C := by
    simp only [Φ, Category.assoc]
    rw [hg, Category.comp_id]
  have hres : ∀ X : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
      belowInclusion n ≫ homOfVertex (Φ.app _ X) = belowInclusion n ≫ homOfVertex X.1 := by
    intro X
    rw [← homOfVertex_pre_app_vertex, ← homOfVertex_pre_app_vertex]
    exact congrArg homOfVertex (congrArg (fun f => f.app (op ⦋0⦌) X) hΦ)
  have hmem : Subcomplex.range Φ ≤ prespectrumObjects C :=
    InfinityCat.range_le_fullSubcomplex
      (P := {X | ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))}) Φ fun X i j hij => by
      have e : gridValue C (Φ.app _ X) (i, j) = gridValue C X.1 (i, j) :=
        congrArg (fun f : nerve (ULift.{u} {q : ℤ × ℤ // q.1 ≠ q.2 ∨ n ≤ q.1}) ⟶ C =>
          f.app _ (gridVertex ⟨(i, j), Or.inl hij⟩)) (hres X)
      exact e ▸ (vertex_mem_fullSubcomplex_iff_pred _ _).1 X.2 i j hij
  have hsq : ∀ X : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
      HasPullbackSquaresBelow n (homOfVertex (Φ.app _ X)) := by
    intro X
    have h := (vertex_mem_fullSubcomplex_iff _).1
      (g.app _ (((pre (belowInclusion.{u} n)).app C).app _ X.1)).2
    have e : (homVertexEquiv _ C).symm (Φ.app _ X) = homOfVertex (Φ.app _ X) := by
      rw [Equiv.symm_apply_eq, homVertexEquiv_eq_diagramVertex, diagramVertex_homOfVertex_eq]
    exact e ▸ h
  refine ⟨Subcomplex.lift Φ hmem, ⟨‹_›, ?_, fun X => ?_⟩, fun X => ?_⟩
  · rw [Subcomplex.lift_ι_assoc, hΦ]
  · rw [← hres X]
    exact isRightKanExtension_of_isPullbackSquareOf _
      ((hasPullbackSquaresBelow_iff _ _).1 (hsq X))
  · exact (hasPullbackSquaresBelow_iff _ _).1 (hsq X)

include hC in
/-- **The right Kan extensions from `Q_n`, with the identity as counit, have pullback squares at
the diagonal points below `n`**, when the opposite of `C` has finite colimits. -/
theorem isPullbackSquareOf_of_isRightKanExtension {n : ℤ}
    (Z : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C)
    (hZ : IsRightKanExtension (belowInclusion.{u} n) (belowInclusion n ≫ Z) Z
      (snd _ _ ≫ belowInclusion n ≫ Z)) :
    ∀ i < n, IsPullbackSquareOf C
      (Z.app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      (Z.app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) := by
  obtain ⟨Z', hres, hsq⟩ := exists_extension_belowInclusion hC (belowInclusion n ≫ Z)
  have hZ' := isRightKanExtension_of_isPullbackSquareOf Z'
    ((hasPullbackSquaresBelow_iff n Z').1 hsq)
  rw [hres] at hZ'
  refine (hasPullbackSquaresBelow_iff n Z).1 fun k hk => ?_
  obtain ⟨-, -, -, hu⟩ := hZ
  obtain ⟨-, -, -, hu'⟩ := hZ'
  rw [IsUniversalCounit, FoundationalLemmas.SpectrificationBelow.eHomWhiskerRight_eq_pre] at hu hu'
  obtain ⟨v, -, hv, hvt⟩ := hu
  obtain ⟨v', -, hv', hvt'⟩ := hu'
  obtain ⟨e, he⟩ := exists_invertible_of_isHomTerminal _ _ v v' hvt hvt'
  let q : (Δ[0] : SSet.{u}) ⟶
      (ihom (nerve (ULift.{u} {p : ℤ × ℤ // p.1 ≠ p.2 ∨ n ≤ p.1}))).obj C :=
    curry (fst _ Δ[0] ≫ belowInclusion n ≫ Z)
  let F : comma ((pre (belowInclusion.{u} n)).app C) q ⟶
      (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C :=
    comma.toProd _ _ ≫ fst _ _
  have hend : ∀ (w : (comma ((pre (belowInclusion.{u} n)).app C) q) _⦋0⦌)
      (W : nerve (ULift.{u} (ℤ × ℤ)) ⟶ C),
      SSet.yonedaEquiv.symm w ≫ F = curry (fst _ Δ[0] ≫ W) →
        ((pre (squareMap k)).app C).app _ (F.app _ w) =
          homVertexEquiv _ C (squareMap k ≫ W) := by
    intro w W h
    have h' : F.app _ w = homVertexEquiv _ C W := by
      rw [homVertexEquiv_eq_diagramVertex]
      exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))).symm.trans
        (congrArg SSet.yonedaEquiv h)
    rw [h', pre_app_homVertexEquiv]
  exact isPullbackSquare_of_invertible ((e.map _).ofEq (hend v Z hv) (hend v' Z' hv'))
    (LocalizationExistence.isInvertibleEdge_app _ he) (hsq k hk)

include hC in
/-- **The values of every localization `L_n` have pullback squares below `n`**, when the opposite
of `C` has finite colimits. -/
theorem isPullbackSquareOf_of_isLocalizationBelow {n : ℤ}
    {L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}
    (h : IsLocalizationBelow C n L) (X : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    ∀ i < n, IsPullbackSquareOf C
      ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      ((homOfVertex (L.app _ X).1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) :=
  isPullbackSquareOf_of_isRightKanExtension hC _
    (FoundationalLemmas.SpectrificationBelow.isRightKanExtension_value h X)

open FoundationalLemmas.SpectrificationBelow in
include hC in
/-- **The essential image of `L_n`**, in the homotopy category of prespectrum objects, consists of
the prespectrum objects with pullback squares at all diagonal points below `n`. -/
theorem mem_essImage_iff_isPullbackSquareOf {n : ℤ}
    {L : (prespectrumObjects C : SSet.{u}) ⟶ (prespectrumObjects C : SSet.{u})}
    (h : IsLocalizationBelow C n L) (Z : (prespectrumObjects C : SSet.{u}) _⦋0⦌) :
    (hoMap L).essImage (FoundationalLemmas.SpectrificationBelow.hoVertex Z) ↔
      ∀ i < n, IsPullbackSquareOf C
      ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      ((homOfVertex Z.1).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1))) := by
  obtain ⟨-, -, -, himg, -⟩ := exists_reflection_of_isLocalizationBelow h
  rw [himg]
  refine ⟨?_, fun hZ => ⟨Z, isRightKanExtension_of_isPullbackSquareOf _ hZ, ⟨Iso.refl _⟩⟩⟩
  rintro ⟨Z', hZ', ⟨i⟩⟩
  have : Quasicategory (prespectrumObjects C : SSet.{u}) :=
    InfinityCat.quasicategory_fullSubcomplex (X := (ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C)
      {X | ∀ i j : ℤ, i ≠ j → IsZeroVertex C (gridValue C X (i, j))}
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq i.inv
  have he' := (isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ i.isIso_inv)
  have hsq := (hasPullbackSquaresBelow_iff n (homOfVertex Z'.1)).2
    (isPullbackSquareOf_of_isRightKanExtension hC _ hZ')
  refine (hasPullbackSquaresBelow_iff n (homOfVertex Z.1)).1 fun k hk => ?_
  have hend : ∀ W : (prespectrumObjects C : SSet.{u}) _⦋0⦌,
      ((prespectrumObjects C).ι ≫ (pre (squareMap k)).app C).app _ W =
        homVertexEquiv _ C (squareMap k ≫ homOfVertex W.1) := fun W => by
    rw [← pre_app_homVertexEquiv, homVertexEquiv_eq_diagramVertex, diagramVertex_homOfVertex_eq]
    rfl
  exact isPullbackSquare_of_invertible ((e.map _).ofEq (hend Z) (hend Z'))
    (LocalizationExistence.isInvertibleEdge_app
      ((prespectrumObjects C).ι ≫ (pre (squareMap k)).app C) he') (hsq k hk)

end FoundationalLemmas.Spectrification
