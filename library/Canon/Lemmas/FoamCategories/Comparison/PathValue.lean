/-
The values of the functor of the factorizations at the summands of a mirror diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramForms
import Canon.Lemmas.FoamCategories.Comparison.ModelDifferential
import Canon.Lemmas.FoamCategories.Comparison.ModelFunctor
import Canon.Lemmas.FoamCategories.Comparison.StageChain
import Canon.Lemmas.FoamCategories.Comparison.StageInstance
import Canon.Lemmas.FoamCategories.Comparison.StageStepUnit
import Canon.Lemmas.FoamCategories.Comparison.VanishingStates

/-!
# The value of a summand

A summand of the complex of the mirror diagram has the form of the product of the letters of the
stage of the diagram.  So the functor of the factorizations takes it to the pieces of the homology
of the glued web of the stage with the ends at zero, moved by the degree of the summand.  At
states with a label above `n` both are zero.

* `FoamCat.isZero_pathTerm`: a summand with a zero layer is zero.
* `FoamCat.wordStageEquiv`: the equivalence of a stage at an equal word.
* `FoamCat.IsFoamation.exists_pathValue`: **the values**, on representatives.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits MvPolynomial
  PresentedBicategory KacMoody FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FoamCat

/-- The homology of equal families in equal degrees, on representatives. -/
theorem ColouredKR.exists_homologyPart_cast {k σ : Type} [CommRing k] {m : ℕ}
    {F F' : Fin m → Factor k σ} (e : F = F') (wt : σ → ℤ) (ε : ZMod 2) (d : ℤ) {j j' : ℤ}
    (hj : j = j') :
    ∃ Q : homologyPart F' wt ε d j ≃ₗ[k] homologyPart F wt ε d j', ∀ q x,
      (Q q).1 = Submodule.Quotient.mk x ↔ q.1 = Submodule.Quotient.mk (totalCast e x) := by
  subst e hj
  refine ⟨LinearEquiv.refl k _, fun q x => ?_⟩
  rw [show totalCast (rfl : F = F) x = x from Finsupp.ext fun g => rfl]
  rfl

variable {n : ℕ}

/-- A composite of layers of which one has the zero term is zero. -/
theorem isZero_pathTerm {k : Type} [Field k] {s : ℕ} {ls : List (LinkLayer n)}
    {u v : List (Strand n)} {h : IsTanglePath u ls v} {τ : PathState ls} (i : Fin ls.length)
    (hz : IsZero (layerTerm k s _ (τ i))) : IsZero (pathTerm k s ls u v h τ) :=
  (IsZero.iff_id_eq_zero _).2 ((pathMap_delta_self ls u v h τ).symm.trans
    (pathMap_eq_zero ls u v h τ τ _ i (hz.eq_of_src _ _)))

/-- The bound on the labels of a state does not see which strand is in front. -/
theorem stateBounded_mirrorStateEquiv : ∀ (ls : List (LinkLayer n)) (σ : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length),
    StateBounded _ (mirrorStateEquiv ls σ ⟨c, hc⟩) ↔ StateBounded _ (σ c)
  | [], _, c, _ => c.elim0
  | (_, .inl f, _) :: _, _, ⟨0, _⟩, _ => f.elim
  | (_, .inr (.inl _), _) :: _, _, ⟨0, _⟩, _ => Iff.rfl
  | (_, .inr (.inr (.inl _)), _) :: _, _, ⟨0, _⟩, _ => Iff.rfl
  | (_, .inr (.inr (.inr (_, _, _))), _) :: _, _, ⟨0, _⟩, _ => Iff.rfl
  | _ :: ls, σ, ⟨c + 1, hc⟩, hc' => stateBounded_mirrorStateEquiv ls (fun i => σ i.succ)
      ⟨c, Nat.lt_of_succ_lt_succ hc⟩ (Nat.lt_of_succ_lt_succ hc')

/-- Every layer of a path from an even word starts at an even word. -/
theorem IsTanglePath.even_dom : ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)},
    IsTanglePath u ls v → Even u.length →
      ∀ l ∈ ls, Even (l.dom Strand.reverse PEmpty.elim).length
  | [], _, _, _, _, _, hl => by simp at hl
  | l :: ls, _, _, ⟨rfl, hp⟩, he, l', hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact he
    · exact IsTanglePath.even_dom hp
        ((IsTanglePath.even_length_iff (ls := [l]) ⟨rfl, rfl⟩).1 he) l' hl

/-- The equivalence of a stage with the web of an equal word. -/
def wordStageEquiv {M : ℕ} {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
    (h : IsTokenPath u ls v) (hL : 0 < ls.length) (τ : StageStates ls)
    (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) (hn : 0 < n) (hM : n ≤ M) :
    ∀ {W : List WebStep} (_ : W = stageWord ls τ)
      (hW : wordAct (webAct M) W (some (u.map tokenLabel)) = some (v.map tokenLabel)),
      MarkedWeb.SegmentEquiv (wordWeb hW) (stageWeb h hL τ hτ)
  | _, rfl, hW => stageEquiv h hL τ hτ hn hM hW

/-- The term of the mirror diagram at a state with a label above `n` is zero. -/
theorem isZero_layerTerm_mirror {k : Type} [Field k] {s : ℕ} {D : LinkDiagram n}
    (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1) (c : Fin D.1.length)
    (hc : (c : ℕ) < (mirrorDiagram D).1.length) (t : LayerState (mirrorDiagram D).1[(c : ℕ)])
    (ht : ¬ StateBounded _ t) : IsZero (layerTerm k s _ t) := by
  have key : ∀ l : LinkLayer n, IsForwardLayer l →
      (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s →
      Even (l.dom Strand.reverse PEmpty.elim).length → ∀ t : LayerState l,
      ¬ StateBounded l t → IsZero (layerTerm k s l t) := by
    rintro ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ hfw hd he t ht
    · exact g.elim
    · exact absurd trivial ht
    · exact absurd trivial ht
    · exact isZero_layerTerm_of_lt k s hfw.1 hfw.2 hd he t (not_le.1 ht)
  exact key _ (isForwardLayer_mirrorDiagram hD _ (List.getElem_mem hc))
    (fitsStage_mirrorDiagram (s := s) (D := D) hf _ (List.getElem_mem hc)).1
    (IsTanglePath.even_dom (mirrorDiagram D).2 Even.zero _ (List.getElem_mem hc)) t ht

variable {k : Type} [Field k] [CharZero k] {s M : ℕ}

/-- At a tuple that fits, the word of the summand of the mirror diagram is the word of the stage
of the diagram and passes through bounded weights. -/
theorem mirrorWord_spec (hn : 0 < n) (hM : n ≤ M) {D : LinkDiagram n} (hf : FitsStage s D.1)
    (τ : PathState (mirrorDiagram D).1)
    (hτ : ∀ i, TokenLayer.Fitting _
      (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)) :
    WordBounded M (plainWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)))
        (stageWeight s ([] : List (Strand n))) ∧
      wordAct (webAct M) (thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
          (stageWeight s ([] : List (Strand n))))
          (some ((stageTokens (n := n) s []).map tokenLabel)) =
        some ((stageTokens (n := n) s []).map tokenLabel) ∧
      thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
          (stageWeight s ([] : List (Strand n))) =
        stageWord _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (mirrorStateEquiv D.1).symm τ := ⟨_, rfl⟩
  have hlet : diagramLetters s (mirrorDiagram D).1 τ = diagramLetters s D.1 σ :=
    (congrArg (diagramLetters s _) ((mirrorStateEquiv D.1).apply_symm_apply τ).symm).trans
      ((diagramLetters_mirrorStateEquiv s D.1 _).trans (congrArg _ hσ.symm))
  rw [← hσ] at hτ ⊢
  have hlen : (stageObject s ([] : List (Strand n))).length = 2 * s := by
    simp [stageObject]
    omega
  obtain ⟨hlab, hthick⟩ := thickWord_diagramLetters hn s D.2 hf σ hτ hlen
  have hlam : labelsWeight (2 * s) (stageObject s ([] : List (Strand n))) =
      stageWeight s ([] : List (Strand n)) := rfl
  rw [hlet, ← hlam, hthick]
  refine ⟨(wordBounded_nodeWord hM hlen (fun c hc => ?_) hlab).1,
    wordAct_webAct_mono hM (wordAct_stageWord hn (isTokenPath_stageLayers D.2 hf) _ hτ), rfl⟩
  simp [stageObject] at hc
  rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- At a tuple that does not fit the family and the summand are zero. -/
theorem subsingleton_of_not_fitting {D : LinkDiagram n} (hD : ∀ l ∈ D.1, IsForwardLayer l)
    (hf : FitsStage s D.1) (hL : 0 < (stageLayers s D.1).length)
    (τ : PathState (mirrorDiagram D).1) (ε : ZMod 2) (j : ℤ)
    (hτ : ¬ ∀ i, TokenLayer.Fitting _
      (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)) :
    Subsingleton (homologyPart (splitTerms (stageSplit D hD hf hL k)
        (stageTupleEquiv D hD hf hL k τ)) MarkedWeb.varDegree ε 0 j) ∧
      IsZero (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ) := by
  obtain ⟨i, hi⟩ := not_forall.1 hτ
  refine ⟨?_, ?_⟩
  · rw [Submodule.subsingleton_iff_eq_bot]
    exact homologyPart_stage_eq_bot (isTokenPath_stageLayers D.2 hf) hL
      (exists_fitting_stageLayers s D.1 hD) _ hi ε _ _
  · obtain ⟨c, hc⟩ := not_forall.1 fun hb =>
      hτ ((fitting_diagramStateEquiv s D.1 hD _).2 hb)
    have hc' : (c : ℕ) < (mirrorDiagram D).1.length := (List.length_map _).symm ▸ c.isLt
    refine isZero_pathTerm ⟨c, hc'⟩ (isZero_layerTerm_mirror hD hf c hc' _ fun e =>
      hc ((stateBounded_mirrorStateEquiv D.1 _ c hc').1 ?_))
    exact (congrArg (fun f => StateBounded _ (f ⟨(c : ℕ), hc'⟩))
      ((mirrorStateEquiv D.1).apply_symm_apply τ)).mpr e

/-- Four equivalences in a row, with a condition carried along the last one. -/
theorem exists_trans_spec {R A B C C' C'' X : Type} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid B] [Module R B] [AddCommMonoid C] [Module R C] [AddCommMonoid C'] [Module R C']
    [AddCommMonoid C''] [Module R C''] (a : A ≃ₗ[R] B) (f : A → B) (ha : ∀ y, a y = f y)
    (b : B ≃ₗ[R] C) (c : C ≃ₗ[R] C') (d : C' ≃ₗ[R] C'') {P : C'' → X → Prop} {S : C' → X → Prop}
    (hd : ∀ q x, P (d q) x ↔ S q x) :
    ∃ v : A ≃ₗ[R] C'', ∀ y x, P (v y) x ↔ S (c (b (f y))) x :=
  ⟨a.trans (b.trans (c.trans d)), fun y x => ha y ▸ hd (c (b (a y))) x⟩

variable {Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k M)} {ι : FoamationIso Φ}
  {K : Type} [Field K] [Algebra k K] {x : Fin M → K} (hx : AlgebraicIndependent k x)

/-- **The value at a summand of the mirror diagram**, on representatives the value of the stage
through the form of the summand. -/
theorem IsFoamation.exists_pathValue (h : IsFoamation M Φ) (hι : IsCoherent ι)
    (ha : eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k
      (stageWeight s ([] : List (Strand n))))))) =
        some ((stageTokens (n := n) s []).map tokenLabel))
    (hl : ((stageTokens (n := n) s []).map tokenLabel).sum ≤ M) (hn : 0 < n) (hM : n ≤ M)
    (D : LinkDiagram n) (hD : ∀ l ∈ D.1, IsForwardLayer l) (hf : FitsStage s D.1)
    (hL : 0 < (stageLayers s D.1).length) (ε : ZMod 2) (j : ℤ)
    (τ : PathState (mirrorDiagram D).1)
    (hw : stageWeight s ([] : List (Strand n)) +
      QuantumGroup.Udot.wtDiv (glRoot (2 * s))
        (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) = stageWeight s [])
    (φ : pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ ≅
      (toKilled (k := k) n _ _).obj (glDivPowObj
        (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)) _ _ hw (-pathDegree τ))) :
    ∃ value : (h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).obj
        (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ) ≃ₗ[k]
      homologyPart (splitTerms (stageSplit D hD hf hL k) (stageTupleEquiv D hD hf hL k τ))
        MarkedWeb.varDegree ε 0 (j + pathDegree τ),
      ∀ (hτ : ∀ i, TokenLayer.Fitting _
          (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i))
        (hbd : WordBounded M
          (plainWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ)))
          (stageWeight s ([] : List (Strand n))))
        (hW : wordAct (webAct M)
          (thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
            (stageWeight s ([] : List (Strand n))))
          (some ((stageTokens (n := n) s []).map tokenLabel)) =
            some ((stageTokens (n := n) s []).map tokenLabel))
        (hWτ : thickWord (nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 τ))
            (stageWeight s ([] : List (Strand n))) =
          stageWord _ (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ)))
        y x', (value y).1 = Submodule.Quotient.mk x' ↔
          (stageValue (isTokenPath_stageLayers D.2 hf) hL hτ hn hM n hWτ hW
            (wordStageEquiv (isTokenPath_stageLayers D.2 hf) hL _ hτ hn hM hWτ hW) ε
            (j - -pathDegree τ)
            (h.thickValueEquiv ha ha (RingHom.ker constantCoeff) hx hl ε j hι hw hbd hW
              (-pathDegree τ)
              ((h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j).map
                φ.hom y))).1 =
          Submodule.Quotient.mk (totalCast (mappedResolution_stage (isTokenPath_stageLayers D.2 hf)
            hL (exists_fitting_stageLayers s D.1 hD) k n _ hτ) x') := by
  classical
  let G := h.modelPiece (n := n) ha ha (RingHom.ker constantCoeff) hx hl ε j
  by_cases hτ : ∀ i, TokenLayer.Fitting _
      (diagramStateEquiv s D.1 ((mirrorStateEquiv D.1).symm τ) i)
  · have key := mirrorWord_spec (M := M) hn hM hf τ hτ
    have hbd := key.1
    have hW := key.2.1
    have hWτ := key.2.2
    refine (exists_homologyPart_cast (mappedResolution_stage
      (isTokenPath_stageLayers D.2 hf) hL (exists_fitting_stageLayers s D.1 hD) k n _ hτ)
      MarkedWeb.varDegree ε 0 (sub_neg_eq_add j (pathDegree τ))).elim fun Q hQ => ?_
    refine (exists_trans_spec (G.mapIso φ).toLinearEquiv (fun y => (G.map φ.hom) y)
      (fun _ => rfl) (h.thickValueEquiv ha ha (RingHom.ker constantCoeff) hx hl ε j hι hw hbd hW _)
      (stageValue (isTokenPath_stageLayers D.2 hf) hL hτ hn hM n hWτ hW
        (wordStageEquiv (isTokenPath_stageLayers D.2 hf) hL _ hτ hn hM hWτ hW) ε _)
      Q (P := fun z x' => z.1 = Submodule.Quotient.mk x') (S := fun q x' => q.1 =
        Submodule.Quotient.mk (totalCast (mappedResolution_stage (isTokenPath_stageLayers D.2 hf)
          hL (exists_fitting_stageLayers s D.1 hD) k n _ hτ) x')) hQ).elim fun v hv =>
        ⟨v, fun _ _ _ _ y x' => hv y x'⟩
  · have key := subsingleton_of_not_fitting (k := k) hD hf hL τ ε (j + pathDegree τ) hτ
    have hsub := key.1
    have hz := key.2
    have hsub' : Subsingleton
        (G.obj (pathTerm k s (mirrorDiagram D).1 [] [] (mirrorDiagram D).2 τ)) :=
      ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 ((G.map_id _).symm.trans
        ((congrArg G.map (((IsZero.iff_id_eq_zero _).1 hz).trans
          (zero_smul k (𝟙 _)).symm)).trans
          ((h.modelPiece_map_smul _ _ _ hx hl ε j _ _ 0 _).trans (zero_smul _ _)))))
    exact ⟨LinearEquiv.ofSubsingleton _ _, fun hτ' => absurd hτ' hτ⟩

end FoamCat

end
