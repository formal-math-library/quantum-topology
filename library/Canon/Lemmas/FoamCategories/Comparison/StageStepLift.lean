/-
The maps of the pieces of a step of a stage lift the maps of modules.
-/
import Canon.Lemmas.FoamCategories.Comparison.StageSteps
import Canon.Lemmas.FoamCategories.Comparison.StageValue

/-!
# A step of a stage as a lift

The maps of the pieces at a step of a stage are morphisms that do not lower sizes: a multiple of
the differential of a crossing at the middle of one layer, of degree one, and identities
elsewhere.  So their product lifts every map of the modules with its values.

* `FoamCat.IsGluing.segmentValue_map_of_products`: **values from classes of products.**
* `FoamCat.isMorphism_stageStep`: **the maps of the pieces.**
* `FoamCat.stageValue_step`: **a step of a stage on values.**
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered PresentedBicategory

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} {k : Type} [CommRing k] {N : ℕ}

/-- A multiple of a morphism is a morphism. -/
theorem IsMorphism.smul {f : W.Space k →ₗ[k] W'.Space k} {j : ℤ} (hf : IsMorphism N f j) (r : k) :
    IsMorphism N (r • f) j := by
  refine ⟨fun p x => ?_, fun ε' j' x hx => Submodule.smul_mem _ r (hf.2.1 ε' j' x hx), ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 p x, smul_comm]
  · rw [LinearMap.smul_comp, hf.2.2, LinearMap.comp_smul]

/-- A multiple of a map that does not lower sizes does not lower them. -/
theorem atLeast_smul {f : W.Space k →ₗ[k] W'.Space k}
    (hf : ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (f x)) (r : k) (i : ℕ) (x : W.Space k)
    (hx : Koszul.InCard i x) : Koszul.AtLeast i ((r • f) x) := fun S hS => by
  rw [LinearMap.smul_apply, Finsupp.smul_apply, hf i x hx S hS, smul_zero]

/-- The identification of the modules of equal webs is a morphism of degree zero. -/
theorem isMorphism_spaceCast (e : W = W') :
    IsMorphism N (spaceCast (k := k) e) 0 := by
  subst e
  refine ⟨fun p x => rfl, fun ε' j' x hx => ?_, rfl⟩
  show x ∈ _
  rwa [add_zero, add_zero]

/-- The identification of the modules of equal webs keeps sizes. -/
theorem atLeast_spaceCast (e : W = W') {n : ℕ} {x : W.Space k} (hx : Koszul.InCard n x) :
    Koszul.AtLeast n (spaceCast (k := k) e x) := by
  subst e
  exact fun S hS => hx S hS.ne

end MarkedWeb

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} [Fintype I] {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {P P' : ∀ i, MarkedWeb (B i) (col i)} {μ : ∀ i, B i → E ⊕ I}
  (G : IsGluing colE colI P μ) {k : Type} [Field k] [CharZero k] (N : ℕ)
  {w : MvPolynomial (Σ b, Fin (colE b)) k} {W : MarkedWeb E colE}
  {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}
  {hexactG : Koszul.IsExact (G.web.rowRight k)}
  {hwG : ∑ r, G.web.rowLeft k N r * G.web.rowRight k r = G.web.boundaryInclusion k w}
  (e : MarkedWeb.SegmentEquiv W G.web) {ε : ZMod 2} {j : ℤ}
  (hs : j + (G.web.shift - W.shift) = j)
  (G' : IsGluing colE colI P' μ) {W' : MarkedWeb E colE}
  {hexact₁ : Koszul.IsExact (W'.rowRight k)}
  {hW₁ : ∑ r, W'.rowLeft k N r * W'.rowRight k r = W'.boundaryInclusion k w}
  {hexactG' : Koszul.IsExact (G'.web.rowRight k)}
  {hwG' : ∑ r, G'.web.rowLeft k N r * G'.web.rowRight k r = G'.web.boundaryInclusion k w}
  (e' : MarkedWeb.SegmentEquiv W' G'.web) {f : ∀ i, (P i).Space k →ₗ[k] (P' i).Space k}
  {d : Fin m → ℤ}

omit [CharZero k] in
/-- **The maps of values from classes of products.**  A map of modules that sends the class of a
product over the pieces to that of the product of the values of morphisms that do not lower sizes
is, between values, the product of the morphisms with the ends at zero. -/
theorem segmentValue_map_of_products (hf : ∀ i, MarkedWeb.IsMorphism N (f i) (d i))
    (hat : ∀ i n x, Koszul.InCard n x → Koszul.AtLeast n (f i x))
    {φ : (W.stabilisation N w hexact hW).Quot →ₗ[MvPolynomial (Σ b, Fin (colE b)) k]
      (W'.stabilisation N w hexact₁ hW₁).Quot}
    (hφ : ∀ (q : MvPolynomial (Σ p, Fin (Sum.elim colE colI p)) k)
      (p : ∀ i, MvPolynomial (P i).Var k),
      φ (Submodule.Quotient.mk (show (W.stabilisation N w hexact hW).P from
          e.invMap.polyMap k (G.markHom k q * ∏ i, G.pieceHom k i (p i)))) =
        Submodule.Quotient.mk (show (W'.stabilisation N w hexact₁ hW₁).P from
          e'.invMap.polyMap k
            (G'.markHom k q * ∏ i, G'.pieceHom k i (f i (Finsupp.single ∅ (p i)) ∅))))
    {j' : ℤ} (hj : j + ∑ i, d i = j') (hs' : j' + (G'.web.shift - W'.shift) = j')
    (q : W.homologyPiece N w hexact hW (RingHom.ker constantCoeff) ε j)
    (q' : W'.homologyPiece N w hexact₁ hW₁ (RingHom.ker constantCoeff) ε j')
    (hq' : q'.1 = Koszul.Stabilisation.homologyMap
      (RingHom.ker (constantCoeff (R := k) (σ := Σ b, Fin (colE b)))) φ q.1)
    {y : IsGluing.ReducedTensors k colI P}
    (hy : y ∈ ColouredKR.totalPiece (G.reducedFactors k N) MarkedWeb.varDegree ε 0 j)
    (hy0 : ColouredKR.totalD (G.reducedFactors k N) y = 0)
    (hqy : (G.segmentValue N (hexactG := hexactG) (hwG := hwG) e ε hs q).1 =
      Submodule.Quotient.mk y) :
    (G'.segmentValue N (hexactG := hexactG') (hwG := hwG') e' ε hs' q').1 = Submodule.Quotient.mk
      (Finsupp.linearCombination (MvPolynomial (Σ s, Fin (colI s)) k)
        (fun g : IsGluing.Gens P =>
          G'.reduce k (G'.tensor k fun i => f i (ColouredKR.basisElement k (P i) (g i)))) y) := by
  let ψ := (e'.toMap.quotMap : (W'.stabilisation N w hexact₁ hW₁).Quot →ₗ[_]
      (G'.web.stabilisation N w hexactG' hwG').Quot) ∘ₗ φ ∘ₗ
    (e.invMap.quotMap : (G.web.stabilisation N w hexactG hwG).Quot →ₗ[_]
      (W.stabilisation N w hexact hW).Quot)
  obtain ⟨F, hF, hFx⟩ := G.exists_isLift_glueMap G' hf hat ψ fun q p => by
    show e'.toMap.quotMap (φ (e.invMap.quotMap _)) = _
    rw [MarkedWeb.SegmentMap.quotMap_mk, hφ, ← MarkedWeb.SegmentMap.quotMap_mk e'.invMap]
    exact e'.symm.quotMap_quotMap _
  refine G.segmentValue_homologyMap N e hs G' e' hf (φ := φ) (ψ := ψ) ?_ hF hFx hj hs' q q' hq'
    hy hy0 hqy
  refine LinearMap.ext fun x => ?_
  exact congrArg e'.toMap.quotMap (congrArg φ (e.quotMap_quotMap x).symm)

end IsGluing

variable {k : Type} [Field k] [CharZero k] {n N : ℕ}

namespace TokenLayer

/-- A multiple of the differential at the middle of a step is a morphism of degree one that does
not lower sizes. -/
theorem pieceStep_middle : ∀ (l : TokenLayer n) (t t' : State l),
    crossingDegree l t' = crossingDegree l t + 1 → ∀ r : k,
      MarkedWeb.IsMorphism N (pieceStep
          (fun a b p s s' => r • crossingDifferential k N a b p s s') l t t' (.inr (.inr ()))) 1 ∧
        ∀ i x, Koszul.InCard i x → Koszul.AtLeast i (pieceStep
          (fun a b p s s' => r • crossingDifferential k N a b p s s') l t t' (.inr (.inr ())) x)
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inl _)), _), _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inr (x, y, over))), _), t, t', h => fun r => by
    have hs : CrossingStep (decide (strandCrossingSign x y over = 1)) t t' := by
      simp only [crossingDegree, stateDegree, CrossingStep, signOf] at h ⊢
      generalize decide (strandCrossingSign x y over = 1) = b at h ⊢
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega
    exact ⟨MarkedWeb.IsMorphism.smul
        ((isCrossingDifferential_crossingDifferential k N _ _ _).1 t t' hs).1 r,
      MarkedWeb.atLeast_smul (fun i z hz => crossingDifferential_atLeast k hs hz) r⟩

end TokenLayer

variable {ls : List (TokenLayer n)} {τ τ' : StageStates ls} {c : Fin ls.length}
  (he : ∀ i ≠ c, τ' i = τ i)

omit [CharZero k] in
include he in
/-- Away from the middle of the layer the pieces agree and their maps are identifications. -/
theorem stageStep_eq_spaceCast (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    {j : Fin (pieceCount ls)} (hj : j ≠ middlePiece c) :
    ∃ e : stagePieces ls τ j = stagePieces ls τ' j,
      stageStep χ he j = MarkedWeb.spaceCast e := by
  by_cases hc : (stagePieceEquiv ls j).1 = c
  · have hne : (stagePieceEquiv ls j).2 ≠ .inr (.inr ()) := fun e => hj <| by
      refine (stagePieceEquiv ls).eq_symm_apply.2 ?_
      generalize stagePieceEquiv ls j = x at hc e
      obtain ⟨i, idx⟩ := x
      subst hc
      exact congrArg _ e
    obtain ⟨e, he'⟩ := TokenLayer.pieceStep_eq_spaceCast χ _ (τ (stagePieceEquiv ls j).1)
      (τ' (stagePieceEquiv ls j).1) _ hne
    exact ⟨e, by rw [stageStep, dif_pos hc, he']⟩
  · exact ⟨_, by rw [stageStep, dif_neg hc]⟩

include he in
/-- **The maps of the pieces of a step are morphisms that do not lower sizes**, of degree one at
the middle of the layer and zero elsewhere. -/
theorem isMorphism_stageStep
    (hc : TokenLayer.crossingDegree _ (τ' c) = TokenLayer.crossingDegree _ (τ c) + 1) (r : k)
    (j : Fin (pieceCount ls)) :
    MarkedWeb.IsMorphism N
        (stageStep (fun a b p s s' => r • crossingDifferential k N a b p s s') he j)
        (if j = middlePiece c then 1 else 0) ∧
      ∀ i x, Koszul.InCard i x → Koszul.AtLeast i
        (stageStep (fun a b p s s' => r • crossingDifferential k N a b p s s') he j x) := by
  by_cases hj : j = middlePiece c
  · have hpiece : stagePieceEquiv ls j = ⟨c, .inr (.inr ())⟩ := by
      rw [hj]
      exact Equiv.apply_symm_apply _ _
    rw [if_pos hj, stageStep, dif_pos (congrArg Sigma.fst hpiece)]
    have key : ∀ x : StagePieceIndex ls, x = ⟨c, .inr (.inr ())⟩ →
        MarkedWeb.IsMorphism N (TokenLayer.pieceStep
            (fun a b p s s' => r • crossingDifferential k N a b p s s') _ (τ x.1) (τ' x.1) x.2) 1 ∧
          ∀ i z, Koszul.InCard i z → Koszul.AtLeast i (TokenLayer.pieceStep
            (fun a b p s s' => r • crossingDifferential k N a b p s s') _ (τ x.1) (τ' x.1) x.2
              z) := by
      rintro x rfl
      exact TokenLayer.pieceStep_middle _ _ _ hc r
    exact key _ hpiece
  · obtain ⟨e, he'⟩ := stageStep_eq_spaceCast he
      (fun a b p s s' => r • crossingDifferential k N a b p s s') hj
    rw [if_neg hj, he']
    exact ⟨MarkedWeb.isMorphism_spaceCast e, fun i x hx => MarkedWeb.atLeast_spaceCast e hx⟩

section Stage

variable {u v : List (Option (Strand n))} (h : IsTokenPath u ls v) (hL : 0 < ls.length)
  (hf : ∀ i : Fin ls.length, ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
  (hτ : ∀ i, TokenLayer.Fitting _ (τ i)) (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))
  (hn : 0 < n) {M : ℕ} (hM : n ≤ M) {W W' : List WebStep}
  (hWτ : W = stageWord ls τ) (hWτ' : W' = stageWord ls τ')
  {hW : wordAct (webAct M) W (some (u.map tokenLabel)) = some (v.map tokenLabel)}
  {hW' : wordAct (webAct M) W' (some (u.map tokenLabel)) = some (v.map tokenLabel)}
  (e : MarkedWeb.SegmentEquiv (wordWeb hW) (isGluing_stagePieces h hL τ hτ).web)
  (e' : MarkedWeb.SegmentEquiv (wordWeb hW') (isGluing_stagePieces h hL τ' hτ').web)
  {φ : ((wordWeb hW).stabilisation N (endPotential k _ _ N) (isExact_rowRight_wordWeb hW)
      (sum_rowLeft_mul_rowRight_wordWeb hW N)).Quot
        →ₗ[MvPolynomial (Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b)) k]
    ((wordWeb hW').stabilisation N (endPotential k _ _ N) (isExact_rowRight_wordWeb hW')
      (sum_rowLeft_mul_rowRight_wordWeb hW' N)).Quot}

/-- **A step of a stage on values.**  If the map of modules of a step sends the classes of products
over the pieces to those with `r` times the differential at the middle of the layer, then on
values it is that multiple of the step of the family, up to the sign of the degrees before. -/
theorem stageValue_step
    (hc : TokenLayer.crossingDegree _ (τ' c) = TokenLayer.crossingDegree _ (τ c) + 1) (r : k)
    (hφ : ∀ (q : MvPolynomial
        (Σ p, Fin (Sum.elim (endColour (u.map tokenLabel) (v.map tokenLabel))
          (innerColour u ls) p)) k)
      (p : ∀ i, MvPolynomial (stagePieces ls τ i).Var k),
      φ (Submodule.Quotient.mk (show ((wordWeb hW).stabilisation N _ _ _).P from
          e.invMap.polyMap k ((isGluing_stagePieces h hL τ hτ).markHom k q *
            ∏ i, (isGluing_stagePieces h hL τ hτ).pieceHom k i (p i)))) =
        Submodule.Quotient.mk (show ((wordWeb hW').stabilisation N _ _ _).P from
          e'.invMap.polyMap k ((isGluing_stagePieces h hL τ' hτ').markHom k q *
            ∏ i, (isGluing_stagePieces h hL τ' hτ').pieceHom k i
              (stageStep (fun a b p s s' => r • crossingDifferential k N a b p s s') he i
                (Finsupp.single ∅ (p i)) ∅))))
    (ε : ZMod 2) (j : ℤ)
    (q : (wordWeb hW).homologyPiece N (endPotential k _ _ N) (isExact_rowRight_wordWeb hW)
      (sum_rowLeft_mul_rowRight_wordWeb hW N) (RingHom.ker constantCoeff) ε j)
    (q' : (wordWeb hW').homologyPiece N (endPotential k _ _ N) (isExact_rowRight_wordWeb hW')
      (sum_rowLeft_mul_rowRight_wordWeb hW' N) (RingHom.ker constantCoeff) ε (j + 1))
    (hq' : q'.1 = Koszul.Stabilisation.homologyMap (RingHom.ker (constantCoeff (R := k)
      (σ := Σ b, Fin (endColour (u.map tokenLabel) (v.map tokenLabel) b)))) φ q.1)
    (x : Total (mappedResolution N
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k N) (stageStateEquiv h hL hf k N τ)))
    (hx : totalCast (mappedResolution_stage h hL hf k N τ hτ) x ∈ totalPiece
      ((isGluing_stagePieces h hL τ hτ).reducedFactors k N) MarkedWeb.varDegree ε 0 j)
    (hx0 : totalD ((isGluing_stagePieces h hL τ hτ).reducedFactors k N)
      (totalCast (mappedResolution_stage h hL hf k N τ hτ) x) = 0)
    (hqx : (stageValue h hL hτ hn hM N hWτ hW e ε j q).1 =
      Submodule.Quotient.mk (totalCast (mappedResolution_stage h hL hf k N τ hτ) x)) :
    (stageValue h hL hτ' hn hM N hWτ' hW' e' ε (j + 1) q').1 = Submodule.Quotient.mk
      (totalCast (mappedResolution_stage h hL hf k N τ' hτ')
        ((r * ((∑ l ∈ Finset.univ.filter (· < middlePiece c),
            (stagePlaces h hL hf k N l).degree (stageStateEquiv h hL hf k N τ l)).negOnePow : ℤ)) •
          mappedStep N (crossingDifferential k N)
            (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
              (innerColour u ls)).toRingHom
            (stagePlaces h hL hf k N) (stageStateEquiv h hL hf k N τ)
            (stageStateEquiv h hL hf k N τ') x)) := by
  refine ((isGluing_stagePieces h hL τ hτ).segmentValue_map_of_products N
    (hexactG := isExact_rowRight_stage h hL τ hτ k)
    (hwG := sum_rowLeft_mul_rowRight_stage h hL τ hτ k N) e
    (add_shift_stage_sub h hL hτ hn hM hWτ hW j) (isGluing_stagePieces h hL τ' hτ')
    (hexactG' := isExact_rowRight_stage h hL τ' hτ' k)
    (hwG' := sum_rowLeft_mul_rowRight_stage h hL τ' hτ' k N) e'
    (fun i => (isMorphism_stageStep he hc r i).1)
    (fun i => (isMorphism_stageStep he hc r i).2) hφ ?_
    (add_shift_stage_sub h hL hτ' hn hM hWτ' hW' (j + 1)) q q' hq' hx hx0 hqx).trans ?_
  · rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  · exact congrArg Submodule.Quotient.mk (linearCombination_stageStep h hL hf
      (crossingDifferential k N) he hτ hτ'
      (fun a b p t t' hs => ((isCrossingDifferential_crossingDifferential k N a b p).1 t t' hs).1)
      hc r x)

end Stage

end FoamCat

end
