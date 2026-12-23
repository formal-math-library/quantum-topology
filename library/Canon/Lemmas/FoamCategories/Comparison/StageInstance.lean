/-
The complex of a diagram at a stage against the factors of its stage.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.StageComplex
import Canon.Lemmas.FoamCategories.Comparison.StateRescale
import Canon.Lemmas.FoamCategories.Comparison.StepSigns

/-!
# The image of a diagram and the family of its stage

The tuples of states of the mirror diagram are those of the family of the stage of the diagram.
So a linear functor that has on the summands of the mirror diagram the homology of the glued webs
and on the maps that change one layer the steps of the family, up to units of the layers, gives
its complex the homology of the family, moved by the constants of the diagram.

* `FoamCat.stageSplit`, `FoamCat.stageTupleEquiv`: the split family and its tuples of states.
* `FoamCat.nonempty_homology_stage`: **the homology of the image**.
* `FoamCat.nonempty_homology_stage_op`: the same after the reflection, on the diagram itself.
-/

open CategoryTheory CategoryTheory.Bicategory KacMoody FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FoamCat

variable {n s : ℕ} (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
  (hL : 0 < (stageLayers s D.1).length) (k : Type) [Field k]

/-- The places of the stage of a diagram, with the ends at zero. -/
abbrev stageDiagramPlaces (l : Fin (pieceCount (stageLayers s D.1))) :
    MappedPlace k (Σ x, Fin (innerColour (stageTokens (n := n) s []) (stageLayers s D.1) x))
      (Sum.elim (endColour ((stageTokens (n := n) s []).map tokenLabel)
        ((stageTokens (n := n) s []).map tokenLabel))
        (innerColour (stageTokens (n := n) s []) (stageLayers s D.1))) :=
  stagePlaces (isTokenPath_stageLayers D.2 hf) hL (exists_fitting_stageLayers s D.1 hD) k n l

/-- The tuples of states of the mirror diagram are those of the family of the stage. -/
abbrev stageTupleEquiv :
    PathState (mirrorDiagram D).1 ≃ ∀ l, (stageDiagramPlaces D hD hf hL k l).State :=
  (mirrorStateEquiv D.1).symm.trans ((diagramStateEquiv s D.1).trans
    (stageStateEquiv (isTokenPath_stageLayers D.2 hf) hL (exists_fitting_stageLayers s D.1 hD) k n))

/-- The ends of the stage at zero. -/
abbrev stageKill : MvPolynomial (Σ x, Fin (Sum.elim
    (endColour ((stageTokens (n := n) s []).map tokenLabel)
      ((stageTokens (n := n) s []).map tokenLabel))
    (innerColour (stageTokens (n := n) s []) (stageLayers s D.1)) x)) k →+*
      MvPolynomial (Σ x, Fin (innerColour (stageTokens (n := n) s []) (stageLayers s D.1) x)) k :=
  (killEnds k (endColour ((stageTokens (n := n) s []).map tokenLabel)
    ((stageTokens (n := n) s []).map tokenLabel))
    (innerColour (stageTokens (n := n) s []) (stageLayers s D.1))).toRingHom

variable [CharZero k]

/-- The factors of the stage of a diagram, split by their states. -/
abbrev stageSplit (l : Fin (pieceCount (stageLayers s D.1))) :
    StateSplit (mappedFamily n (crossingDifferential k n) (stageKill D k)
      (stageDiagramPlaces D hD hf hL k) l) (stageDiagramPlaces D hD hf hL k l).State :=
  (stageDiagramPlaces D hD hf hL k l).split n (crossingDifferential k n) (stageKill D k)

variable {k}

/-- **The homology of the image of the mirror diagram** is that of the family of the stage of the
diagram, moved by the constants of the diagram. -/
theorem nonempty_homology_stage
    (G : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{0} k) [G.Additive]
    (hsmul : ∀ (X Z : killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) (r : k) (f : X ⟶ Z),
      G.map (r • f) = r • G.map f)
    (ε : ZMod 2) (j : ℤ)
    (w : ∀ c : Fin D.1.length, LayerState D.1[(c : ℕ)] → LayerState D.1[(c : ℕ)] → kˣ)
    (value : ∀ τ, G.obj (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ) ≃ₗ[k]
      homologyPart (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))
        MarkedWeb.varDegree ε 0 (j + pathDegree τ))
    (hmap : ∀ τ τ' (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length),
      (∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d) →
      layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
        layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1 →
      ∀ (y : G.obj (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ))
        (x : Total (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))),
        (value τ y).1 = Submodule.Quotient.mk x →
        (value τ' (G.map (pathMap k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ'
            (layerStepFamily τ τ' ⟨c, hc⟩)) y)).1 =
          Submodule.Quotient.mk (((w c ((mirrorStateEquiv D.1).symm τ c)
              ((mirrorStateEquiv D.1).symm τ' c) : k) *
              ((∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
                (stageDiagramPlaces D hD hf hL k l).degree
                  (stageTupleEquiv D hD hf hL k τ l)).negOnePow : ℤ)) •
            splitStep (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)
              (stageTupleEquiv D hD hf hL k τ') x))
    (i : ℤ) :
    Nonempty ((((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (killedDiagram k s (mirrorDiagram D)).1).homology i) ≃ₗ[k]
      totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
          (stageDiagramPlaces D hD hf hL k))
        MarkedWeb.varDegree (ε - (diagramConstants n D.1).2.2) (i + (diagramConstants n D.1).1)
        (j + (diagramConstants n D.1).2.1)) := by
  classical
  have hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (crossingDifferential k n a b positive t t') 1 :=
    fun a b positive t t' h =>
      ((isCrossingDifferential_crossingDifferential k n a b positive).1 t t' h).1
  have hpar : ε - (diagramConstants n D.1).2.2 +
      ∑ l, (stageDiagramPlaces D hD hf hL k l).parityShift = ε := by
    obtain ⟨σ⟩ : Nonempty (PathState D.1) :=
      ⟨(diagramStateEquiv s D.1).symm fun c => (exists_fitting_stageLayers s D.1 hD c).choose⟩
    rw [sum_parityShift_stagePlaces, (diagramShifts n s D.1 hD σ).2.2, sub_add_cancel]
  have hdeg : ∀ τ, ∑ l, (stageDiagramPlaces D hD hf hL k l).degree
      (stageTupleEquiv D hD hf hL k τ l) = pathDegree τ + (diagramConstants n D.1).1 := fun τ => by
    obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
    show ∑ l, (stagePlaces _ hL _ k n l).degree (stageStateEquiv _ hL _ k n (diagramStateEquiv s D.1
      ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ))) l) = _
    rw [Equiv.symm_apply_apply, sum_degree_stagePlaces, (diagramShifts n s D.1 hD σ).1]
    exact congrArg (· + _) (pathDegree_mirrorStateEquiv D.1 σ).symm
  have hq : ∀ τ, j + (diagramConstants n D.1).2.1 +
      ∑ l, -(stageSplit D hD hf hL k l).qShift (stageTupleEquiv D hD hf hL k τ l) =
        j + pathDegree τ := fun τ => by
    obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
    rw [Finset.sum_neg_distrib]
    show _ + -∑ l, (stagePlaces _ hL _ k n l).qShift n (stageStateEquiv _ hL _ k n
      (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ))) l) = _
    rw [Equiv.symm_apply_apply, sum_qShift_stagePlaces, (diagramShifts n s D.1 hD σ).2.1]
    refine Eq.trans ?_ (congrArg (j + ·) (pathDegree_mirrorStateEquiv D.1 σ).symm)
    ring
  obtain ⟨u, r, hr, hw⟩ := exists_stepSigns (isTokenPath_stageLayers D.2 hf) hL
    (exists_fitting_stageLayers s D.1 hD) hD k n w
  have hlen : (mirrorDiagram D).1.length = D.1.length := List.length_map _
  have hzero : ∀ τ τ', (∀ c : Fin D.1.length,
      ¬((∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d) ∧
        layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
          layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1)) →
      splitStep (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)
          (stageTupleEquiv D hD hf hL k τ') = 0 ∧
        pathStep k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ' = 0 := by
    intro τ τ' hne
    obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
    obtain ⟨σ', rfl⟩ := (mirrorStateEquiv D.1).surjective τ'
    simp only [Equiv.symm_apply_apply] at hne
    constructor
    · refine splitStep_eq_zero (isDeltaGraded_stage _ hL _ hχ) ?_
      rintro ⟨l, hl, hl'⟩
      change ∀ l' ≠ l, stageTuple (isTokenPath_stageLayers D.2 hf) hL _ k n
        ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ')) l' = stageTuple _ hL _ k n
          ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ)) l' at hl
      change (stagePlaces _ hL _ k n l).degree (stageTuple (isTokenPath_stageLayers D.2 hf) hL
        (exists_fitting_stageLayers s D.1 hD) k n
        ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ')) l) =
          (stagePlaces _ hL _ k n l).degree (stageTuple _ hL _ k n
            ((mirrorStateEquiv D.1).symm (mirrorStateEquiv D.1 σ)) l) + 1 at hl'
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl hl'
      obtain ⟨hoff, hmid⟩ := stageTuple_apply (isTokenPath_stageLayers D.2 hf) hL
        (exists_fitting_stageLayers s D.1 hD) hD k n σ σ'
      obtain ⟨hoff', hmid'⟩ := stageTuple_apply (isTokenPath_stageLayers D.2 hf) hL
        (exists_fitting_stageLayers s D.1 hD) hD k n σ' σ
      by_cases hm : l ∈ Set.range (stageMiddle (s := s) (ls := D.1))
      · obtain ⟨c, rfl⟩ := hm
        rw [(hmid c).1, (hmid' c).1] at hl'
        refine hne c ⟨fun d hd => (hmid' d).2.1 (hl _ fun e => hd ?_), by omega⟩
        exact ((strictMono_middlePiece.comp (strictMono_stageIndex s D.1)).injective e)
      · rw [(hoff l hm).2, (hoff' l hm).2] at hl'
        omega
    · refine pathStep_eq_zero ?_
      rintro ⟨⟨c, hc⟩, hl, hl'⟩
      refine hne ⟨c, hlen ▸ hc⟩ ⟨fun d hd => ?_, ?_⟩
      · exact (mirrorStateEquiv_apply_eq_iff D.1 σ' σ d (hlen.symm ▸ d.isLt)).1
          (hl ⟨d, hlen.symm ▸ d.isLt⟩ fun e => hd (Fin.ext (congrArg Fin.val e :)))
      · have e₁ := layerDegree_mirrorStateEquiv D.1 σ ⟨c, hlen ▸ hc⟩ hc
        have e₂ := layerDegree_mirrorStateEquiv D.1 σ' ⟨c, hlen ▸ hc⟩ hc
        have e : -layerDegree _ (σ' ⟨c, hlen ▸ hc⟩) = -layerDegree _ (σ ⟨c, hlen ▸ hc⟩) + 1 :=
          (e₂.symm.trans hl').trans (congrArg (· + 1) e₁)
        omega
  let V := fun τ => (value τ).trans (LinearEquiv.ofEq _ _ (congrArg₂ (fun e d => homologyPart
    (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)) MarkedWeb.varDegree
      e 0 d) hpar.symm (hq τ).symm))
  refine nonempty_homology_of_values (P := stageSplit D hD hf hL k) (mirrorDiagram D)
    (isForwardLayer_mirrorDiagram hD) G (fun l => MappedPlace.exists_stateUnits _)
    (isTotalComplex_stage _ hL _ hχ) (parity_d_mappedFamily (parity_d_stagePlaces _ hL _ k n))
    (isDeltaGraded_stage _ hL _ hχ) (fun l t g => ?_) (stageTupleEquiv D hD hf hL k) _ hdeg _ _
    u Fin.val_injective r hr V (fun τ τ' _ y x hy => ?_) i
  · revert t g
    show ∀ t g, (MappedPlace.web n _ (stagePlaces _ hL _ k n l) t).homDegree g = 0
    rcases stagePlaces _ hL _ k n l with F | C
    · exact fun _ g => F.2 g
    · exact fun _ _ => rfl
  show (value τ' (G.map _ y)).1 = _
  replace hy : (value τ y).1 = Submodule.Quotient.mk x := hy
  by_cases hex : ∃ c : Fin D.1.length,
      (∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d) ∧
        layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
          layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1
  · obtain ⟨c, hc₁, hc₂⟩ := hex
    have hc : (c : ℕ) < (mirrorDiagram D).1.length := hlen.symm ▸ c.isLt
    have hm := hmap τ τ' c hc hc₁ hc₂ y x hy
    have hne : τ' ⟨c, hc⟩ ≠ τ ⟨c, hc⟩ := fun e => by
      obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
      obtain ⟨σ', rfl⟩ := (mirrorStateEquiv D.1).surjective τ'
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hc₂
      rw [(mirrorStateEquiv_apply_eq_iff D.1 σ' σ c hc).1 e] at hc₂
      omega
    have hB : degreeBefore τ ⟨c, hc⟩ = -degreeBefore ((mirrorStateEquiv D.1).symm τ) c := by
      obtain ⟨σ, rfl⟩ := (mirrorStateEquiv D.1).surjective τ
      rw [Equiv.symm_apply_apply]
      exact degreeBefore_mirrorStateEquiv D.1 σ c hc
    rw [pathStep_eq_smul (i := ⟨c, hc⟩) hne, Units.smul_def, ← Int.cast_smul_eq_zsmul k, hsmul]
    refine (congrArg Subtype.val (map_smul (value τ') _ _)).trans ?_
    refine (Submodule.coe_smul _ _).trans ((congrArg (_ • ·) hm).trans ?_)
    rw [← Submodule.Quotient.mk_smul, smul_smul]
    refine congrArg (fun a : k => Submodule.Quotient.mk (a • _)) ?_
    refine Eq.trans ?_ (hw _ _ c hc₁ hc₂).symm
    rw [hB, Int.negOnePow_add (-degreeBefore _ c), Units.val_mul, Int.cast_mul]
    exact mul_left_comm _ _ _
  · obtain ⟨hS, hP⟩ := hzero τ τ' fun c hc => hex ⟨c, hc⟩
    rw [hP, Functor.map_zero]
    refine (congrArg Subtype.val (map_zero (value τ'))).trans ?_
    refine Eq.trans ?_ (congrArg Submodule.Quotient.mk
      ((congrArg (_ • ·) (LinearMap.congr_fun hS x)).trans (smul_zero _))).symm
    exact (Submodule.Quotient.mk_zero _).symm

open Opposite in
/-- **The homology after the reflection** on the complex of the diagram itself is that of the
family of its stage. -/
theorem nonempty_homology_stage_op
    (G : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{0} k) [G.Additive]
    (hsmul : ∀ (X Z : killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) (r : k) (f : X ⟶ Z),
      G.map (r • f) = r • G.map f)
    (ε : ZMod 2) (j : ℤ)
    (w : ∀ c : Fin D.1.length, LayerState D.1[(c : ℕ)] → LayerState D.1[(c : ℕ)] → kˣ)
    (value : ∀ τ, G.obj (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ) ≃ₗ[k]
      homologyPart (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))
        MarkedWeb.varDegree ε 0 (j + pathDegree τ))
    (hmap : ∀ τ τ' (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length),
      (∀ d ≠ c, (mirrorStateEquiv D.1).symm τ' d = (mirrorStateEquiv D.1).symm τ d) →
      layerDegree _ ((mirrorStateEquiv D.1).symm τ c) =
        layerDegree _ ((mirrorStateEquiv D.1).symm τ' c) + 1 →
      ∀ (y : G.obj (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ))
        (x : Total (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))),
        (value τ y).1 = Submodule.Quotient.mk x →
        (value τ' (G.map (pathMap k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ τ'
            (layerStepFamily τ τ' ⟨c, hc⟩)) y)).1 =
          Submodule.Quotient.mk (((w c ((mirrorStateEquiv D.1).symm τ c)
              ((mirrorStateEquiv D.1).symm τ' c) : k) *
              ((∑ l ∈ Finset.univ.filter (· < stageMiddle (s := s) c),
                (stageDiagramPlaces D hD hf hL k l).degree
                  (stageTupleEquiv D hD hf hL k τ l)).negOnePow : ℤ)) •
            splitStep (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ)
              (stageTupleEquiv D hD hf hL k τ') x))
    (i : ℤ) :
    Nonempty ((((killedReflect n _ _ ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj (op (killedDiagram k s D).1))).homology i
          ≃ₗ[k]
      totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
          (stageDiagramPlaces D hD hf hL k))
        MarkedWeb.varDegree (ε - (diagramConstants n D.1).2.2) (i + (diagramConstants n D.1).1)
        (j + (diagramConstants n D.1).2.1)) := by
  obtain ⟨e⟩ := nonempty_homology_image_killedDiagram (k := k) s D G i
  obtain ⟨e'⟩ := nonempty_homology_stage D hD hf hL G hsmul ε j w value hmap i
  exact ⟨e.trans e'⟩

end FoamCat

end
