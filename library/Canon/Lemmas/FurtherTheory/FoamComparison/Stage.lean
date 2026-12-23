/-
A coloured model at a stage of a diagram from the homology of the family of the stage.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.Model
import Canon.Lemmas.FoamCategories.Comparison.DiagramStep
import Canon.Lemmas.FoamCategories.Comparison.ModelUnit
import Canon.Lemmas.FoamCategories.Comparison.StageHomology
import Canon.Lemmas.FoamCategories.Comparison.StageInstance

/-!
# The model at a stage

The functors of the factorizations at the augmentation of the ends, after the reflection, are
linear, kill the maps between different shifts of the identity and have the values of the
straight web on them.  At a stage that a forward diagram fits they have on the complex of the
diagram the homology of the family of the stage, which is the coloured homology beside straight
webs.  So they are a coloured model of the diagram.

* `FurtherTheory.FoamComparison.nonempty_modelFunctor_homology`: the homology of the image.
* `FurtherTheory.FoamComparison.exists_isColouredModel_stage`: **the model**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
  FoamCat.ColouredKR

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **The homology of the image of the complex of a diagram at a stage** is that of the family of
the stage, moved by the constants of the diagram. -/
theorem nonempty_modelFunctor_homology {s M : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k M)}
    (h : IsFoamation M Φ) (hb : IsBounded M (stageWeight s ([] : List (Strand n))))
    {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
    (hl : (eraseZeros (labels (stageWeight s ([] : List (Strand n))))).sum ≤ M)
    (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
    (hL : 0 < (stageLayers s D.1).length) (hn : 0 < n) (hM : n ≤ M) (ε : ZMod 2) (i j : ℤ) :
    Nonempty ((((h.modelFunctor (n := n) hb hx hl ε j).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((CochainComplex.opEquivalence _).functor.obj
          (Opposite.op (killedDiagram k s D).1))).homology i ≃ₗ[k]
      totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
        (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree
        (ε - (diagramConstants n D.1).2.2) (i + (diagramConstants n D.1).1)
        (j + (diagramConstants n D.1).2.1)) := by
  obtain ⟨ι, hι⟩ := h.exists_isCoherent
  suffices key : ∀ (l : List ℕ) (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj
      (glWeight k (stageWeight s ([] : List (Strand n))))))) = some l) (hl' : l.sum ≤ M),
      l = (stageTokens (n := n) s []).map tokenLabel →
      ∀ (G : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
          killedWeight n (stageWeight s ([] : List (Strand n)))) ⥤ ModuleCat.{0} k) [G.Additive],
      G = h.modelPiece (n := n) ha ha (RingHom.ker MvPolynomial.constantCoeff) hx hl' ε j →
      Nonempty ((((killedReflect n _ _ ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj
          (Opposite.op (killedDiagram k s D).1))).homology i ≃ₗ[k]
      totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
        (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree
        (ε - (diagramConstants n D.1).2.2) (i + (diagramConstants n D.1).1)
        (j + (diagramConstants n D.1).2.1)) by
    have conv : ∀ (F F' : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
          killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k)
        [F.Additive] [F'.Additive], F = F' → ∀ (T : Type) [AddCommGroup T] [Module k T],
        Nonempty (((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence _).functor.obj
            (Opposite.op (killedDiagram k s D).1))).homology i ≃ₗ[k] T) →
        Nonempty (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.opEquivalence _).functor.obj
            (Opposite.op (killedDiagram k s D).1))).homology i ≃ₗ[k] T) := by
      rintro F F' _ _ rfl T _ _ h'
      exact h'
    have hk := key _ (h.eraseObject_label_obj hb) hl
      (by simp [eraseZeros_labels_stageWeight_empty hn.ne', stageTokens, tokenLabel])
      (h.augmentedPiece (n := n) hb hx hl ε j) (by delta IsFoamation.augmentedPiece; rfl)
    exact conv (h.modelFunctor (n := n) hb hx hl ε j) _ (by rfl) _ hk
  rintro _ ha hl' rfl G _ rfl
  obtain ⟨value, w, hmap⟩ := h.exists_pathSteps hx hι ha hl' hn hM D hD hf hL ε j
  exact nonempty_homology_stage_op D hD hf hL _
    (fun X Z a f => h.modelPiece_map_smul ha ha _ hx hl' ε j X Z a f) ε j w value hmap i

/-- **A coloured model at a stage**: the images of the complex of the diagram have the homology of
the family of its stage, which is, tensor one space, the coloured homology tensor the values on
the identity.  The degrees move by the constants of the diagram. -/
theorem exists_isColouredModel_stage {s M : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k M)}
    (h : IsFoamation M Φ) (hb : IsBounded M (stageWeight s ([] : List (Strand n))))
    {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)
    (hl : (eraseZeros (labels (stageWeight s ([] : List (Strand n))))).sum ≤ M)
    (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
    (hL : 0 < (stageLayers s D.1).length) (hn : n ≠ 0) (hM : n ≤ M) :
    ∃ G, IsColouredModel (k := k) D (-(diagramConstants n D.1).1) (-(diagramConstants n D.1).2.1) s
      ((straightWeb (eraseZeros (labels (stageWeight s ([] : List (Strand n)))))).genDegree n)
      G := by
  have hX := fun ε i j => nonempty_modelFunctor_homology h hb hx hl D hD hf hL
    (Nat.pos_of_ne_zero hn) hM ε i j
  set c₁ := (diagramConstants n D.1).1
  set c₂ := (diagramConstants n D.1).2.1
  set c₃ := (diagramConstants n D.1).2.2
  have hlab : ∀ l : List ℕ, l = List.replicate s n → ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
      (w : W → ℤ), ∀ i j, Nonempty
      ((∀ e ε, totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
        (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree ε i (j - w e)) ≃ₗ[k]
      ∀ e (c : Finset (Fin (straightWeb l).numRows)),
        colouredKRHomology k D 0 i (j - w e - (straightWeb l).genDegree n c) ×
        colouredKRHomology k D 1 i (j - w e - (straightWeb l).genDegree n c)) := by
    rintro _ rfl
    exact ⟨_, inferInstance, inferInstance, _, fun i j => nonempty_stageFamily_equiv_colouredKR s D
      hf hD hL (exists_fitting_stageLayers s D.1 hD)
      (fun a b positive t t' ht =>
        ((isCrossingDifferential_crossingDifferential k n a b positive).1 t t' ht).1) i j⟩
  obtain ⟨W, _, _, w, hW⟩ := hlab _ (eraseZeros_labels_stageWeight_empty hn)
  refine exists_isColouredModel D (-c₁) (-c₂) _ (fun ε j => h.modelFunctor (n := n) hb hx hl ε j)
    (fun ε j X Z r f => h.modelFunctor_map_smul hb hx hl ε j r f)
    (fun ε j _ _ ht f => h.modelFunctor_map_eq_zero hb hx hl ε j ht f)
    (fun j t => h.nonempty_modelFunctor_unit hb hx hl isBounded_stageWeight_empty j t) w
    (fun ε i j => ModuleCat.of k (totalHomology (mappedFamily n (crossingDifferential k n)
      (stageKill D k) (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree
        (ε - c₃) (i + c₁) (j + c₂))) hX fun i j => ?_
  obtain ⟨e⟩ := hW (i + c₁) (j + c₂)
  have hj : ∀ e, j - w e + c₂ = j + c₂ - w e := fun e => by ring
  have hq : ∀ (ε : ZMod 2) (e c : ℤ), colouredKRHomology k D ε (i + c₁) (j + c₂ - e - c) =
      colouredKRHomology k D ε (i - -c₁) (j - e - c - -c₂) := fun ε e c => by
    congr 1 <;> ring
  have hT : ∀ ε (j j' : ℤ), j = j' → Nonempty
      (totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
          (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree ε (i + c₁) j ≃ₗ[k]
        totalHomology (mappedFamily n (crossingDifferential k n) (stageKill D k)
          (stageDiagramPlaces D hD hf hL k)) MarkedWeb.varDegree ε (i + c₁) j') :=
    fun _ _ _ h => h ▸ ⟨LinearEquiv.refl k _⟩
  exact ⟨((LinearEquiv.piCongrRight fun e' : W =>
      (LinearEquiv.piCongrLeft k (fun ε => totalHomology (mappedFamily n
        (crossingDifferential k n) (stageKill D k) (stageDiagramPlaces D hD hf hL k))
          MarkedWeb.varDegree ε (i + c₁) (j - w e' + c₂)) (Equiv.subRight c₃)).trans
        (LinearEquiv.piCongrRight fun ε => (hT ε _ _ (hj e')).some)).trans e).trans
    (LinearEquiv.piCongrRight fun e' => LinearEquiv.piCongrRight fun c =>
      (eqToIso (hq 0 (w e') _)).toLinearEquiv.prodCongr
        (eqToIso (hq 1 (w e') _)).toLinearEquiv)⟩

end FurtherTheory.FoamComparison

end
