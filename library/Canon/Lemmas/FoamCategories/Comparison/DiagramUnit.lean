/-
The units of the steps of the layers of a diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramForms
import Canon.Lemmas.FoamCategories.Comparison.PathValue
import Canon.Lemmas.FoamCategories.Comparison.StageNaturality
import Canon.Lemmas.FoamCategories.Comparison.StageStepLift
import Canon.Lemmas.FoamCategories.Comparison.StageStepUnit

/-!
# Units of the steps of a diagram

For a layer of a forward diagram, two neighbouring states and a non-zero scalar one unit describes
the foam of the mirrored step in every place where that layer occurs with these states: through
the equivalence of its stage layer it is that unit times the differential of the crossing.  So on
the values of a stage the whiskered foam is that multiple of the step of the family.

* `FoamCat.crossingLayer_words`: the weight and the words of a crossing layer of a stage.
* `FoamCat.exists_layerUnit`: **the unit of a layer**.
* `FoamCat.IsGluing.mk_linearCombination_congr`: products of morphisms keep boundaries.
* `FoamCat.stageValue_step_mk`: a step of a stage on values, at any representative.
* `FoamCat.stageValue_foam`: **a foam at one layer on values**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory KacMoody Diagram.Layered ColouredKR

variable {k : Type} [Field k] [CharZero k] {K : Type} [Field K] [Algebra k K] {n M s : ℕ}

omit [CharZero k] in
/-- The weight and the words of a crossing layer of a stage. -/
theorem crossingLayer_words {p q : List (Strand n)} {x y : Strand n} {over : Bool} (hn : 0 < n)
    (hnM : n ≤ M) (hp : p.length < 2 * s - 1) (hd : (p ++ [x, y] ++ q).length ≤ 2 * s)
    (he : Even (p ++ [x, y] ++ q).length) (hx : x.forward = true) (hy : y.forward = true) :
    weightLabels M (stageWeight s (p ++ [x, y] ++ q)) =
        some ((TokenLayer.dom ((p.map some, Piece.cross x y over,
          q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) :
            TokenLayer n)).map tokenLabel) ∧
      ∀ t : CrossingState y.colour x.colour, y.colour + t.1 ≤ n →
        WordBounded M
            (plainWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t.1))
            (stageWeight s (p ++ [x, y] ++ q)) ∧
          thickWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t.1)
              (stageWeight s (p ++ [x, y] ++ q)) =
            TokenLayer.word ((p.map some, Piece.cross x y over,
              q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) :
                TokenLayer n) t := by
  have hlen := length_stageObject (s := s) he hd
  have hob : ∀ c ∈ stageObject s (p ++ [x, y] ++ q), c ≤ n := fun c hc =>
    le_of_mem_stageObject _ hc
  refine ⟨?_, fun t htn => ?_⟩
  · have hu : (TokenLayer.dom ((p.map some, Piece.cross x y over,
        q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) :
          TokenLayer n)).map tokenLabel = eraseZeros (stageObject s (p ++ [x, y] ++ q)) := by
      rw [← map_tokenLabel_stageTokens hn]
      refine congrArg _ ?_
      simp [TokenLayer.dom, TokenLayer.tokensIn, Piece.cross, stageTokens,
        show p.length + (q.length + 1 + 1) = p.length + 2 + q.length by omega]
    rw [weightLabels, if_pos, show labels (stageWeight s (p ++ [x, y] ++ q)) =
      stageObject s (p ++ [x, y] ++ q) from labels_labelsWeight hlen, hu]
    exact ((wordBounded_nodeWord hnM (w := []) hlen hob rfl).1 :)
  · rw [← nodeWord_crossingLetters hp]
    exact ⟨(wordBounded_nodeWord hnM hlen hob (wordLabels_crossing s p x y q hx hy t htn)).1,
      thickWord_crossing s p x y over q _ hx hy t htn hlen⟩

variable (k s) in
/-- The foam between the words of a layer at two states of a multiple of the step of the mirrored
layer. -/
def layerFoam (M : ℕ) (l : LinkLayer n) (r : k) (t t' : LayerState l) : FoamCell k :=
  retractUp k M (nodeWord (2 * s) (stateLetters s l t))
      (stageWeight s (l.dom Strand.reverse PEmpty.elim)) *
    diagramFoam M k (stageWeight s (l.dom Strand.reverse PEmpty.elim))
      (r • stateStepDiagram k s (mirrorLayer l) (layerMirrorEquiv l t) (layerMirrorEquiv l t')) *
    retractDown k M (nodeWord (2 * s) (stateLetters s l t'))
      (stageWeight s (l.dom Strand.reverse PEmpty.elim))

/-- **The unit of a layer.** -/
theorem exists_layerUnit {z : Fin M → K} {hz : AlgebraicIndependent k z} (hn : 0 < n) (hnM : n ≤ M)
    (l : LinkLayer n) (hd : (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s)
    (he : Even (l.dom Strand.reverse PEmpty.elim).length) {r : k} (hr : r ≠ 0) (t t' : LayerState l)
    (htt : layerDegree l t = layerDegree l t' + 1) :
    ∃ c : kˣ, ∀ (L : TokenLayer n) (T T' : TokenLayer.State L),
      (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
        ⟨_, (layerStateEquiv s l).toFun t ⟨0, length_layerTokens_pos s l⟩,
          (layerStateEquiv s l).toFun t' ⟨0, length_layerTokens_pos s l⟩⟩ →
      ∀ (hT : TokenLayer.Fitting L T) (hT' : TokenLayer.Fitting L T')
        (hm : ((TokenLayer.dom L).map tokenLabel).sum ≤ M)
        (hρ : layerFoam k s M l r t t' ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
          (some ((TokenLayer.dom L).map tokenLabel)) (TokenLayer.word L T) (TokenLayer.word L T'))
        (P : MvPolynomial (TokenLayer.pieceWeb L T (.inr (.inr ()))).Var k),
        foamQuotMap (wordAct_layer hn hnM L T hT) (wordAct_layer hn hnM L T' hT') hz hm n
            (layerFoam k s M l r t t') hρ
            (bimoduleClass _ n (layerPieceHom hn hnM L T hT (.inr (.inr ())) P)) =
          bimoduleClass _ n (layerPieceHom hn hnM L T' hT' (.inr (.inr ()))
            (TokenLayer.pieceStep (fun a b pos u u' =>
                (c : k) • crossingDifferential k n a b pos u u') L T T' (.inr (.inr ()))
              (Finsupp.single ∅ P) ∅)) := by
  obtain ⟨p, f | x | x | ⟨x, y, over⟩, q⟩ := l
  · exact f.elim
  · simp [layerDegree] at htt
  · simp [layerDegree] at htt
  have hp : p.length < 2 * s - 1 := by
    simp [Layer.dom, Piece.dom] at hd
    omega
  let L₀ : TokenLayer n := (p.map some, Piece.cross x y over,
    q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none)
  by_cases hc : TokenLayer.Fitting L₀ t ∧ TokenLayer.Fitting L₀ t' ∧
      ((TokenLayer.dom L₀).map tokenLabel).sum ≤ M ∧
      layerFoam k s M (p, Sum.inr (Sum.inr (Sum.inr (x, y, over))), q) r t t' ∈
        cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
          (some ((TokenLayer.dom L₀).map tokenLabel)) (TokenLayer.word L₀ t)
          (TokenLayer.word L₀ t')
  swap
  · refine ⟨1, fun L T T' heq hT hT' hm hρ => absurd ?_ hc⟩
    cases heq
    exact ⟨hT, hT', hm, hρ⟩
  obtain ⟨ht, ht', hl, hρ₀⟩ := hc
  have hpos : decide (strandCrossingSign x y over = 1) = !over :=
    decide_strandCrossingSign_forward ht.1 ht.2.1
  have hs : CrossingStep (!over) t t' := by
    cases over <;> simp [layerDegree, signOf, CrossingStep] at htt ⊢ <;> omega
  have hfoam : layerFoam k s M (p, Sum.inr (Sum.inr (Sum.inr (x, y, over))), q) r t t' =
      retractUp k M (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t.1)
          (stageWeight s (p ++ [x, y] ++ q)) *
        diagramFoam M k (stageWeight s (p ++ [x, y] ++ q))
          (r • crossingStepDiagram k (!over) ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
            (stageWeight s (p ++ [x, y] ++ q))) *
        retractDown k M (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour t'.1)
          (stageWeight s (p ++ [x, y] ++ q)) := by
    rw [← nodeWord_crossingLetters hp, ← nodeWord_crossingLetters hp]
    simp only [layerFoam, mirrorLayer, stateStepDiagram, dif_pos hp]
    rfl
  obtain ⟨hlam, key⟩ := crossingLayer_words (p := p) (q := q) (x := x) (y := y) (M := M)
    (over := over) hn hnM hp hd he ht.1 ht.2.1
  obtain ⟨hw, eX⟩ := key t ht.2.2
  obtain ⟨hw', eX'⟩ := key t' ht'.2.2
  have hD : r • crossingStepDiagram k (!over) ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ) (t'.1 : ℕ)
      (stageWeight s (p ++ [x, y] ++ q)) ∈ glCells k (stageWeight s (p ++ [x, y] ++ q))
        (plainWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (t.1 : ℕ)))
        (plainWord (crossingBlocks (m := 2 * s) ⟨p.length, hp⟩ y.colour x.colour (t'.1 : ℕ))) := by
    have ht₂ := t.2
    have ht₂' := t'.2
    refine Submodule.smul_mem _ r (crossingStepDiagram_mem ht₂ ht₂' ?_ _)
    cases over <;> simp [CrossingStep] at hs ⊢ <;> omega
  have e₀ := foamEq_retract_sandwich (k := k) hw hw' hD
  rw [hlam, eX, eX', ← hfoam] at e₀
  obtain ⟨c, hc⟩ := exists_unit_layerStep (k := k) (hz := hz) (hm := hl) hn hnM hp hd he
    (l := L₀) rfl ht ht' (HEq.refl t) (HEq.refl t') (by rw [hpos]; exact hs) hr
    (e₀.symm.mem_cells hρ₀)
  refine ⟨c, fun L T T' heq => ?_⟩
  have e₁ : (⟨L, T, T'⟩ : Σ L : TokenLayer n, TokenLayer.State L × TokenLayer.State L) =
      ⟨L₀, t, t'⟩ := heq.trans rfl
  cases e₁
  intro hT hT' hm hρ P
  exact (LinearMap.congr_fun (foamQuotMap_congr _ _ e₀.symm) _).trans (hc P)

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} [Fintype I] {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {P P' : ∀ i, MarkedWeb (B i) (col i)} {μ : ∀ i, B i → E ⊕ I}
  (G : IsGluing colE colI P μ) (G' : IsGluing colE colI P' μ) {N : ℕ}
  {f : ∀ i, (P i).Space k →ₗ[k] (P' i).Space k} {d : Fin m → ℤ}

omit [CharZero k] in
include G in
/-- With the ends at zero a product of morphisms takes representatives of one class to
representatives of one class. -/
theorem mk_linearCombination_congr (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (d i))
    {y y' : ReducedTensors k colI P}
    (e : (Submodule.Quotient.mk y : _ ⧸ ColouredKR.boundaryPart (G.reducedFactors k N)) =
      Submodule.Quotient.mk y') :
    (Submodule.Quotient.mk (Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) k)
      (fun g : Gens P => G'.reduce k
        (G'.tensor k fun i => f i (ColouredKR.basisElement k (P i) (g i)))) y) :
          _ ⧸ ColouredKR.boundaryPart (G'.reducedFactors k N)) =
      Submodule.Quotient.mk (Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) k)
        (fun g : Gens P => G'.reduce k
          (G'.tensor k fun i => f i (ColouredKR.basisElement k (P i) (g i)))) y') := by
  refine (Submodule.Quotient.eq _).2 ?_
  obtain ⟨u, hu⟩ := (Submodule.Quotient.eq _).1 e
  refine ⟨G'.reduce k (G.glueMap G' f (G.lift k u)), ?_⟩
  exact (G'.reduce_differential N _).symm.trans
    ((congrArg (G'.reduce k) (G.glueMap_differential G' hf _).symm).trans
      ((G.reduce_glueMap G' _).trans ((congrArg _ ((G.reduce_differential N _).trans
        ((congrArg (ColouredKR.totalD (G.reducedFactors k N)) (G.reduce_lift u)).trans hu))).trans
          (map_sub _ y y'))))

end IsGluing

/-- A step of a stage on values, at any representative. -/
theorem stageValue_step_mk {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
    (h : IsTokenPath u ls v) (hL : 0 < ls.length)
    (hf : ∀ i : Fin ls.length, ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
    {τ τ' : StageStates ls} {c : Fin ls.length} (he : ∀ i ≠ c, τ' i = τ i)
    (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))
    (hn : 0 < n) (hnM : n ≤ M) {W W' : List WebStep}
    (hWτ : W = stageWord ls τ) (hWτ' : W' = stageWord ls τ')
    {hW : wordAct (webAct M) W (some (u.map tokenLabel)) = some (v.map tokenLabel)}
    {hW' : wordAct (webAct M) W' (some (u.map tokenLabel)) = some (v.map tokenLabel)}
    (hc : TokenLayer.crossingDegree _ (τ' c) = TokenLayer.crossingDegree _ (τ c) + 1)
    (e : MarkedWeb.SegmentEquiv (wordWeb hW) (isGluing_stagePieces h hL τ hτ).web)
    (e' : MarkedWeb.SegmentEquiv (wordWeb hW') (isGluing_stagePieces h hL τ' hτ').web)
    {φ : ((wordWeb hW).stabilisation n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW)
        (sum_rowLeft_mul_rowRight_wordWeb hW n)).Quot
          →ₗ[MvPolynomial (Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b)) k]
      ((wordWeb hW').stabilisation n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW')
        (sum_rowLeft_mul_rowRight_wordWeb hW' n)).Quot}
    {r : k}
    (hφ : ∀ (q : MvPolynomial
        (Σ p, Fin (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel))
          (innerColour u ls) p)) k)
      (p : ∀ i, MvPolynomial (stagePieces ls τ i).Var k),
      φ (bimoduleClass hW n (e.invMap.polyMap k ((isGluing_stagePieces h hL τ hτ).markHom k q *
            ∏ i, (isGluing_stagePieces h hL τ hτ).pieceHom k i (p i)))) =
        bimoduleClass hW' n (e'.invMap.polyMap k ((isGluing_stagePieces h hL τ' hτ').markHom k q *
            ∏ i, (isGluing_stagePieces h hL τ' hτ').pieceHom k i
              (stageStep (fun a b p s s' => r • crossingDifferential k n a b p s s') he i
                (Finsupp.single ∅ (p i)) ∅))))
    (ε : ZMod 2) {j : ℤ}
    (q : (wordWeb hW).homologyPiece n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW)
      (sum_rowLeft_mul_rowRight_wordWeb hW n) (RingHom.ker constantCoeff) ε j)
    (q' : (wordWeb hW').homologyPiece n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW')
      (sum_rowLeft_mul_rowRight_wordWeb hW' n) (RingHom.ker constantCoeff) ε (j + 1))
    (hq' : q'.1 = Koszul.Stabilisation.homologyMap (RingHom.ker (constantCoeff (R := k)
      (σ := Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b)))) φ q.1)
    (x : Total (mappedResolution n
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k n) (stageStateEquiv h hL hf k n τ)))
    (hqx : (stageValue h hL hτ hn hnM n hWτ hW e ε j q).1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage h hL hf k n τ hτ) x)) :
    (stageValue h hL hτ' hn hnM n hWτ' hW' e' ε (j + 1)
        q').1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage h hL hf k n τ' hτ')
        ((r * ((∑ l ∈ Finset.univ.filter (· < middlePiece c),
            (stagePlaces h hL hf k n l).degree (stageStateEquiv h hL hf k n τ l)).negOnePow : ℤ)) •
          mappedStep n (crossingDifferential k n)
            (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
              (innerColour u ls)).toRingHom
            (stagePlaces h hL hf k n) (stageStateEquiv h hL hf k n τ)
            (stageStateEquiv h hL hf k n τ') x)) := by
  refine Exists.elim (stageValue h hL hτ hn hnM n hWτ hW e ε j q).2 fun x₀ hx₀ => ?_
  refine ((totalCast (mappedResolution_stage h hL hf k n τ hτ)).surjective x₀).elim fun y hy => ?_
  have lin := linearCombination_stageStep h hL hf (crossingDifferential k n) he hτ hτ'
    (fun a b p t t' hs => ((isCrossingDifferential_crossingDifferential k n a b p).1 t t' hs).1)
    hc r
  have hyq := (hx₀.2.symm.trans (congrArg Submodule.Quotient.mk hy.symm) :)
  exact (((stageValue_step he h hL hf hτ hτ' hn hnM hWτ hWτ' e e' hc r hφ ε j q q' hq' y
    (hy.symm ▸ hx₀.1.1) (hy.symm ▸ hx₀.1.2) hyq).trans
      (congrArg Submodule.Quotient.mk (lin y).symm)).trans
      ((isGluing_stagePieces h hL τ hτ).mk_linearCombination_congr
        (isGluing_stagePieces h hL τ' hτ') (fun i => (isMorphism_stageStep he hc r i).1)
        (hyq.symm.trans hqx))).trans (congrArg Submodule.Quotient.mk (lin x))

/-- **A foam at one layer on values.**  A foam whiskered by the words of a stage that acts on the
middle of its layer as `r` times the differential acts on values as that multiple of the step of
the family, up to the sign of the degrees before. -/
theorem stageValue_foam {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
    (h : IsTokenPath u ls v) (hL : 0 < ls.length)
    (hf : ∀ i : Fin ls.length, ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
    {τ τ' : StageStates ls} {c : Fin ls.length} (he : ∀ i ≠ c, τ' i = τ i)
    (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))
    (hn : 0 < n) (hnM : n ≤ M) {W W' : List WebStep}
    (hWτ : W = stageWord ls τ) (hWτ' : W' = stageWord ls τ')
    {hW : wordAct (webAct M) W (some (u.map tokenLabel)) = some (v.map tokenLabel)}
    {hW' : wordAct (webAct M) W' (some (u.map tokenLabel)) = some (v.map tokenLabel)}
    (hc : TokenLayer.crossingDegree _ (τ' c) = TokenLayer.crossingDegree _ (τ c) + 1)
    {z : Fin M → K} {hz : AlgebraicIndependent k z}
    {hm : ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel).sum ≤ M}
    {hl : (u.map tokenLabel).sum ≤ M} {ρ g : FoamCell k}
    {hρ : ρ ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod
      (some ((TokenLayer.dom ls[(c : ℕ)]).map tokenLabel)) (TokenLayer.word _ (τ c))
      (TokenLayer.word _ (τ' c))}
    {hg : g ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some (u.map tokenLabel))
      W W'}
    (hgρ : g = whisk k (wordsFrom τ (c + 1)) (wordsBefore τ c) ρ) {r : k}
    (hmid : ∀ P, foamQuotMap (wordAct_layer hn hnM _ _ (hτ c)) (wordAct_layer hn hnM _ _ (hτ' c))
        hz hm n ρ hρ
        (bimoduleClass _ n (layerPieceHom hn hnM _ _ (hτ c) (.inr (.inr ())) P)) =
      bimoduleClass _ n (layerPieceHom hn hnM _ _ (hτ' c) (.inr (.inr ()))
        (TokenLayer.pieceStep (fun a b p s s' => r • crossingDifferential k n a b p s s') _
          (τ c) (τ' c) (.inr (.inr ())) (Finsupp.single ∅ P) ∅)))
    (ε : ZMod 2) {j j' : ℤ} (hj : j + 1 = j')
    (q : (wordWeb hW).homologyPiece n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW)
      (sum_rowLeft_mul_rowRight_wordWeb hW n) (RingHom.ker constantCoeff) ε j)
    (q' : (wordWeb hW').homologyPiece n (endPotential k _ _ n) (isExact_rowRight_wordWeb hW')
      (sum_rowLeft_mul_rowRight_wordWeb hW' n) (RingHom.ker constantCoeff) ε j')
    (hq' : q'.1 = Koszul.Stabilisation.homologyMap (RingHom.ker (constantCoeff (R := k)
      (σ := Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b))))
        (foamQuotMap hW hW' hz hl n g hg) q.1)
    (x : Total (mappedResolution n
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k n) (stageStateEquiv h hL hf k n τ)))
    (hqx : (stageValue h hL hτ hn hnM n hWτ hW (wordStageEquiv h hL τ hτ hn hnM hWτ hW) ε j q).1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage h hL hf k n τ hτ) x)) :
    (stageValue h hL hτ' hn hnM n hWτ' hW' (wordStageEquiv h hL τ' hτ' hn hnM hWτ' hW') ε j'
        q').1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage h hL hf k n τ' hτ')
        ((r * ((∑ l ∈ Finset.univ.filter (· < middlePiece c),
            (stagePlaces h hL hf k n l).degree (stageStateEquiv h hL hf k n τ l)).negOnePow : ℤ)) •
          mappedStep n (crossingDifferential k n)
            (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
              (innerColour u ls)).toRingHom
            (stagePlaces h hL hf k n) (stageStateEquiv h hL hf k n τ)
            (stageStateEquiv h hL hf k n τ') x)) := by
  subst hWτ hWτ' hj
  exact stageValue_step_mk h hL hf he hτ hτ' hn hnM rfl rfl hc _ _
    (foamQuotMap_whisk_stageStep h hL hn hnM hτ hW hτ' hW' he n (hy := hz) (hl := hl) (hg := hg)
      hgρ _ hmid) ε q q' hq' x hqx

end FoamCat

end
