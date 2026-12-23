/-
The maps of the pieces of a stage between two tuples of states.
-/
import Canon.Lemmas.FoamCategories.Comparison.SlotSteps
import Canon.Lemmas.FoamCategories.Comparison.StageFamily

/-!
# A step of a stage

Let two tuples of states of a stage differ at one layer, by one degree.  A family of maps at the
crossings gives maps of the pieces: the map of the step at the middle of that layer, identities at
the other pieces.  With the ends at zero their product is, up to the sign of the degrees before,
the step of the family of the stage.

* `FoamCat.TokenLayer.pieceStep`, `FoamCat.stageStep`: **the maps of the pieces**.
* `FoamCat.linearCombination_stageStep`: **their product is the step**.
-/

noncomputable section

namespace FoamCat

open MvPolynomial ColouredKR Diagram.Layered

variable {k : Type} [CommRing k] {n N : ℕ}

/-- The module of a web as that of an equal web. -/
def MarkedWeb.spaceCast {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col} (e : W = W') :
    W.Space k →ₗ[k] W'.Space k :=
  match e with
  | rfl => LinearMap.id

/-- It keeps the basis. -/
theorem MarkedWeb.spaceCast_basisElement {B : Type} {col : B → ℕ} {W W' : MarkedWeb B col}
    (e : W = W') (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) :
    MarkedWeb.spaceCast (k := k) e (basisElement k W g) =
      basisElement k W' (cast (by rw [e]) g) := by
  subst e
  rfl

/-- The bases of equal factors. -/
abbrev ColouredKR.genCast {σ : Type} {m : ℕ} {F F' : Fin m → Factor k σ} (e : F = F') :
    (∀ l, (F l).Gen) ≃ ∀ l, (F' l).Gen :=
  Equiv.piCongrRight fun l => Equiv.cast (congrArg Factor.Gen (congrFun e l))

/-- The tensor products of equal factors. -/
abbrev ColouredKR.totalCast {σ : Type} {m : ℕ} {F F' : Fin m → Factor k σ} (e : F = F') :
    Total F ≃ₗ[MvPolynomial σ k] Total F' :=
  Finsupp.domLCongr (genCast e)

/-- A change at one place seen through equivalences at the places. -/
theorem mapDomain_piCongrRight_update {m : ℕ} {α β : Fin m → Type} {R S : Type} [AddCommMonoid R]
    [AddCommMonoid S] (T : ∀ l, α l ≃ β l) (f : R →+ S) (v : ∀ l, β l) (i : Fin m)
    (X : β i →₀ R) :
    ((X.mapDomain (Function.update v i)).mapRange f (map_zero f)).mapDomain
        (Equiv.piCongrRight T).symm =
      ((X.mapRange f (map_zero f)).mapDomain (T i).symm).mapDomain
        (Function.update (fun l => (T l).symm (v l)) i) := by
  rw [← Finsupp.mapDomain_mapRange _ _ _ _ (map_add f), ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  refine congrArg₂ Finsupp.mapDomain (funext fun w => funext fun l => ?_) rfl
  rcases eq_or_ne l i with rfl | hl
  · simp
  · simp [hl]

namespace TokenLayer

variable (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
  (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)

/-- The maps of the pieces of a layer between two states: the map of the step at the middle of a
crossing and the identity elsewhere. -/
def pieceStep : ∀ (l : TokenLayer n) (t t' : State l) (j : Index l),
    (pieceWeb l t j).Space k →ₗ[k] (pieceWeb l t' j).Space k
  | _, _, _, .inl _ => LinearMap.id
  | _, _, _, .inr (.inl _) => LinearMap.id
  | (_, .inl f, _), _, _, .inr (.inr _) => f.elim
  | (_, .inr (.inl _), _), _, _, .inr (.inr _) => LinearMap.id
  | (_, .inr (.inr (.inl _)), _), _, _, .inr (.inr _) => LinearMap.id
  | (_, .inr (.inr (.inr (x, y, over))), _), t, t', .inr (.inr _) =>
    χ y.colour x.colour (decide (strandCrossingSign x y over = 1)) t t'

/-- A piece other than the middle is the same at all states, and its map is the identity. -/
theorem pieceStep_eq_spaceCast : ∀ (l : TokenLayer n) (t t' : State l) (j : Index l),
    j ≠ .inr (.inr ()) → ∃ e : pieceWeb l t j = pieceWeb l t' j,
      pieceStep χ l t t' j = MarkedWeb.spaceCast e
  | _, _, _, .inl _, _ => ⟨rfl, rfl⟩
  | _, _, _, .inr (.inl _), _ => ⟨rfl, rfl⟩
  | _, _, _, .inr (.inr ()), h => absurd rfl h

/-- A multiple of the maps at the crossings gives that multiple at a middle with two states. -/
theorem pieceStep_smul : ∀ (l : TokenLayer n) (t t' : State l),
    crossingDegree l t' = crossingDegree l t + 1 → ∀ u : k,
      pieceStep (fun a b p s s' => u • χ a b p s s') l t t' (.inr (.inr ())) =
        u • pieceStep χ l t t' (.inr (.inr ()))
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inl _)), _), _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inr _)), _), _, _, _ => fun _ => rfl

variable {P τ : Type} {colP : P → ℕ} (N : ℕ)
  (ψ : MvPolynomial (Σ p, Fin (colP p)) k →+* MvPolynomial τ k)

/-- Pieces other than the middle have one state. -/
theorem pieceState_eq : ∀ (l : TokenLayer n) (j : Index l) (φ : Fin (pieceEnds l j) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l j b) (t t' : State l), j ≠ .inr (.inr ()) →
    pieceState N ψ l j φ hφ t = pieceState N ψ l j φ hφ t'
  | _, .inl _, _, _, _, _, _ => rfl
  | _, .inr (.inl _), _, _, _, _, _ => rfl
  | _, .inr (.inr ()), _, _, _, _, h => absurd rfl h

/-- The degree of the middle is that of the layer. -/
theorem degree_pieceState : ∀ (l : TokenLayer n)
    (φ : Fin (pieceEnds l (.inr (.inr ()))) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l (.inr (.inr ())) b) (t : State l),
    (piecePlace N ψ l (.inr (.inr ())) φ hφ).degree
      (pieceState N ψ l (.inr (.inr ())) φ hφ t) = crossingDegree l t
  | (_, .inl f, _), _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, _ => rfl
  | (_, .inr (.inr (.inl _)), _), _, _, _ => rfl
  | (_, .inr (.inr (.inr _)), _), _, _, _ => rfl

/-- **`δ` at the middle of a layer is the expansion of its map**, carried along `ψ`. -/
theorem delta_piecePlace : ∀ (l : TokenLayer n) (φ : Fin (pieceEnds l (.inr (.inr ()))) → P)
    (hφ : ∀ b, colP (φ b) = pieceColour l (.inr (.inr ())) b) (t t' : State l),
    crossingDegree l t' = crossingDegree l t + 1 → ∀ u u',
      let C := piecePlace N ψ l (.inr (.inr ())) φ hφ
      (C.factor N χ ψ).δ
          ((C.stateEquiv N χ ψ (pieceState N ψ l (.inr (.inr ())) φ hφ t)).symm u).1
          ((C.stateEquiv N χ ψ (pieceState N ψ l (.inr (.inr ())) φ hφ t')).symm u').1 =
        ψ (expand (pieceWeb l t' (.inr (.inr ()))) φ hφ
          (pieceStep χ l t t' (.inr (.inr ())) (basisElement k (pieceWeb l t (.inr (.inr ())))
            (cast (congrArg Factor.Gen (web_piecePlace N ψ l (.inr (.inr ())) φ hφ t)) u)))
          (cast (congrArg Factor.Gen (web_piecePlace N ψ l (.inr (.inr ())) φ hφ t')) u'))
  | (_, .inl f, _), _, _, _, _, _ => f.elim
  | (_, .inr (.inl _), _), _, _, _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inl _)), _), _, _, _, _, h => absurd h (by simp [crossingDegree])
  | (_, .inr (.inr (.inr (x, y, over))), _), φ, hφ, t, t', h => fun u u' => by
    refine MappedPlace.delta_crossing_apply (N := N) (ψ := ψ) _ ?_ u u'
    change CrossingStep (decide (strandCrossingSign x y over = 1)) t t'
    simp only [crossingDegree, stateDegree, CrossingStep, signOf] at h ⊢
    generalize decide (strandCrossingSign x y over = 1) = b at h ⊢
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

end TokenLayer

variable {u v : List (Option (Strand n))} {ls : List (TokenLayer n)}
  (h : IsTokenPath u ls v) (hL : 0 < ls.length) (hf : ∀ i : Fin ls.length,
    ∃ t : TokenLayer.State ls[(i : ℕ)], TokenLayer.Fitting _ t)
  (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
    (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
  {τ τ' : StageStates ls} {c : Fin ls.length} (he : ∀ i ≠ c, τ' i = τ i)

open Classical in
/-- **The maps of the pieces between two tuples of states that agree away from the layer `c`.** -/
def stageStep (j : Fin (pieceCount ls)) :
    (stagePieces ls τ j).Space k →ₗ[k] (stagePieces ls τ' j).Space k :=
  if hj : (stagePieceEquiv ls j).1 = c then
    TokenLayer.pieceStep χ _ (τ (stagePieceEquiv ls j).1) (τ' (stagePieceEquiv ls j).1)
      (stagePieceEquiv ls j).2
  else MarkedWeb.spaceCast (congrArg
    (fun t => TokenLayer.pieceWeb _ t (stagePieceEquiv ls j).2) (he _ hj).symm)

variable [Fintype (InnerMark u ls)] (hτ : ∀ i, TokenLayer.Fitting _ (τ i))
  (hτ' : ∀ i, TokenLayer.Fitting _ (τ' i))

/-- The middle piece of a layer. -/
abbrev middlePiece (c : Fin ls.length) : Fin (pieceCount ls) :=
  (stagePieceEquiv ls).symm ⟨c, .inr (.inr ())⟩

omit [Fintype (InnerMark u ls)] in
include he in
/-- Away from the middle of the layer the states, the webs and the maps of the pieces agree. -/
theorem stageStep_of_ne {j : Fin (pieceCount ls)} (hj : j ≠ middlePiece c) :
    stageStateEquiv h hL hf k N τ' j = stageStateEquiv h hL hf k N τ j ∧
      ∃ e : stagePieces ls τ j = stagePieces ls τ' j,
        stageStep χ he j = MarkedWeb.spaceCast e := by
  rw [stageStateEquiv_apply, stageStateEquiv_apply]
  by_cases hc : (stagePieceEquiv ls j).1 = c
  · have hne : (stagePieceEquiv ls j).2 ≠ .inr (.inr ()) := fun e => hj <| by
      refine (stagePieceEquiv ls).eq_symm_apply.2 ?_
      generalize stagePieceEquiv ls j = x at hc e
      obtain ⟨i, idx⟩ := x
      subst hc
      exact congrArg _ e
    refine ⟨(TokenLayer.pieceState_eq N _ _ _ _ _ _ _ hne).symm, ?_⟩
    obtain ⟨e, he'⟩ := TokenLayer.pieceStep_eq_spaceCast χ _ (τ (stagePieceEquiv ls j).1)
      (τ' (stagePieceEquiv ls j).1) _ hne
    exact ⟨e, by rw [stageStep, dif_pos hc, he']⟩
  · refine ⟨by rw [he _ hc], _, by rw [stageStep, dif_neg hc]⟩

/-- **The product of the maps of the pieces is the step of the family**, up to the sign of the
degrees before it, with the ends at zero. -/
theorem linearCombination_stageStep
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism N (χ a b positive t t') 1)
    (hc : TokenLayer.crossingDegree _ (τ' c) = TokenLayer.crossingDegree _ (τ c) + 1) (r : k)
    (x : Total (mappedResolution N
      (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
      (stagePlaces h hL hf k N) (stageStateEquiv h hL hf k N τ))) :
    Finsupp.linearCombination (MvPolynomial (Σ s, Fin (innerColour u ls s)) k)
        (fun g : IsGluing.Gens (stagePieces ls τ) =>
          (isGluing_stagePieces h hL τ' hτ').reduce k ((isGluing_stagePieces h hL τ' hτ').tensor k
            fun j => stageStep (fun a b p s s' => r • χ a b p s s') he j
              (basisElement k (stagePieces ls τ j) (g j))))
        (totalCast (mappedResolution_stage h hL hf k N τ hτ) x) =
      totalCast (mappedResolution_stage h hL hf k N τ' hτ')
        ((r * ((∑ l ∈ Finset.univ.filter (· < middlePiece c),
            (stagePlaces h hL hf k N l).degree (stageStateEquiv h hL hf k N τ l)).negOnePow : ℤ)) •
          mappedStep N χ
            (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel))
              (innerColour u ls)).toRingHom
            (stagePlaces h hL hf k N) (stageStateEquiv h hL hf k N τ)
            (stageStateEquiv h hL hf k N τ') x) := by
  classical
  let ψ :=
    (killEnds k (endColour (u.map tokenLabel) (v.map tokenLabel)) (innerColour u ls)).toRingHom
  let q := stagePlaces h hL hf k N
  let s := stageStateEquiv h hL hf k N τ
  let s' := stageStateEquiv h hL hf k N τ'
  let i := middlePiece c
  let eT := mappedResolution_stage h hL hf k N τ hτ
  let eT' := mappedResolution_stage h hL hf k N τ' hτ'
  let h' := isGluing_stagePieces h hL τ' hτ'
  let L : Total (mappedResolution N ψ q s) →ₗ[MvPolynomial (Σ s, Fin (innerColour u ls s)) k]
      Total (mappedResolution N ψ q s') :=
    (totalCast eT').symm.toLinearMap ∘ₗ
      Finsupp.linearCombination (MvPolynomial (Σ s, Fin (innerColour u ls s)) k)
        (fun g : IsGluing.Gens (stagePieces ls τ) => h'.reduce k (h'.tensor k
          fun j => stageStep (fun a b p s s' => r • χ a b p s s') he j
            (basisElement k (stagePieces ls τ j) (g j)))) ∘ₗ (totalCast eT).toLinearMap
  suffices hL' : L = (r * ((∑ l ∈ Finset.univ.filter (· < i),
      (q l).degree (s l)).negOnePow : ℤ)) • mappedStep N χ ψ q s s' by
    exact ((totalCast eT').apply_symm_apply _).symm.trans
      (congrArg (totalCast eT') (LinearMap.congr_fun hL' x))
  have hpiece : stagePieceEquiv ls i = ⟨c, .inr (.inr ())⟩ := Equiv.apply_symm_apply _ _
  have hs : ∀ l ≠ i, s' l = s l := fun l hl => (stageStep_of_ne h hL hf χ he hl).1
  let e : ∀ l, (mappedResolution N ψ q s l).Gen → (mappedResolution N ψ q s' l).Gen :=
    fun l g => if hl : s' l = s l then cast (congrArg (fun t => ((q l).web N ψ t).Gen) hl.symm) g
      else cast (congrArg Factor.Gen (congrFun eT' l)).symm ((∅, 0) : Finset _ × _)
  let T := fun l => Equiv.cast (congrArg Factor.Gen (congrFun eT l))
  let T' := fun l => Equiv.cast (congrArg Factor.Gen (congrFun eT' l))
  let a : (mappedResolution N ψ q s i).Gen →
      (mappedResolution N ψ q s' i).Gen →₀ MvPolynomial (Σ s, Fin (innerColour u ls s)) k :=
    fun g => ((Finsupp.mapRange ψ (map_zero ψ) (expand (stagePieces ls τ' i) (stageMarks h hL i)
      (h'.colour_eq i) (TokenLayer.pieceStep χ _ (τ _) (τ' _) _
        (basisElement k (stagePieces ls τ i) (T i g))))).mapDomain (T' i).symm)
  refine eq_smul_splitStep (P := fun l => (q l).split N χ ψ)
    (isDeltaGraded_stage h hL hf hχ) (i := i) ?hdeg e (fun l hl g => ?he) a ?ha r L fun g => ?hL
  case hdeg =>
    show (q i).degree (s' i) = (q i).degree (s i) + 1
    have key : ∀ (x : StagePieceIndex ls), x = ⟨c, .inr (.inr ())⟩ →
        ∀ σ : StageStates ls, (stagePieceAt h hL hf k N x).degree
          (TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)
            (σ x.1)) = TokenLayer.crossingDegree _ (σ c) := by
      rintro x rfl σ
      exact TokenLayer.degree_pieceState N _ _ _ _ _
    exact (key _ hpiece τ').trans (hc.trans (congrArg (· + 1) (key _ hpiece τ).symm))
  case he =>
    show (((q l).stateEquiv N χ ψ (s' l)).symm (e l g)).1 =
      (((q l).stateEquiv N χ ψ (s l)).symm g).1
    have key : ∀ (p : MappedPlace k _ _) (t t' : p.State) (h : t' = t) (g : (p.web N ψ t).Gen),
        ((p.stateEquiv N χ ψ t').symm (cast (congrArg (fun t => (p.web N ψ t).Gen) h.symm) g)).1 =
          ((p.stateEquiv N χ ψ t).symm g).1 := by
      rintro p t _ rfl g
      rfl
    simp only [e, dif_pos (hs l hl)]
    exact key _ _ _ (hs l hl) g
  case ha =>
    intro g g'
    have key : ∀ (x : StagePieceIndex ls), x = ⟨c, .inr (.inr ())⟩ →
        ∀ (w w' : _), ((stagePieceAt h hL hf k N x).factor N χ ψ).δ
            (((stagePieceAt h hL hf k N x).stateEquiv N χ ψ
              (TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)
                (τ x.1))).symm w).1
            (((stagePieceAt h hL hf k N x).stateEquiv N χ ψ
              (TokenLayer.pieceState N _ _ x.2 (pieceMark h hL x) (colour_pieceMark h hL hf x)
                (τ' x.1))).symm w').1 =
          ψ (expand (TokenLayer.pieceWeb _ (τ' x.1) x.2) (pieceMark h hL x)
            (colour_pieceMark h hL hf x) (TokenLayer.pieceStep χ _ (τ x.1) (τ' x.1) x.2
              (basisElement k (TokenLayer.pieceWeb _ (τ x.1) x.2)
                (cast (congrArg Factor.Gen (TokenLayer.web_piecePlace N ψ _ x.2
                  (pieceMark h hL x) (colour_pieceMark h hL hf x) (τ x.1))) w)))
              (cast (congrArg Factor.Gen (TokenLayer.web_piecePlace N ψ _ x.2
                (pieceMark h hL x) (colour_pieceMark h hL hf x) (τ' x.1))) w')) := by
      rintro x rfl w w'
      exact TokenLayer.delta_piecePlace χ N ψ _ _ _ _ _ hc w w'
    refine Eq.trans ?_ (key _ hpiece g g').symm
    show (Finsupp.mapDomain (T' i).symm _) g' = _
    refine ((congrArg _ ((T' i).symm_apply_apply g').symm).trans
      (Finsupp.mapDomain_apply (T' i).symm.injective _ _)).trans ?_
    exact Finsupp.mapRange_apply
  case hL =>
    have hred := IsGluing.reduce_tensor_slot h'
      (fun j => stageStep (fun a b p s s' => r • χ a b p s s') he j) (i := i)
      (fun l g => T' l (e l ((T l).symm g))) (fun l hl g => ?_) r
      (TokenLayer.pieceStep χ _ (τ _) (τ' _) _) ?_ (genCast eT g)
    · show (totalCast eT').symm (Finsupp.linearCombination _ _
        (totalCast eT (Finsupp.single g 1))) = _
      refine (congrArg (totalCast eT').symm ((congrArg _ (Finsupp.domLCongr_single _ _ _)).trans
        ((Finsupp.linearCombination_single
          (MvPolynomial (Σ s, Fin (innerColour u ls s)) k) _ _).trans
          ((one_smul _ _).trans hred)))).trans ?_
      refine ((totalCast eT').symm.toLinearMap.map_smul_of_tower r _).trans (congrArg _ ?_)
      refine (Finsupp.equivMapDomain_eq_mapDomain _ _).trans ?_
      refine (mapDomain_piCongrRight_update T' ψ.toAddMonoidHom _ i _).trans ?_
      refine congrArg₂ Finsupp.mapDomain ?_ rfl
      refine congrArg (fun v => Function.update v i) (funext fun l => ?_)
      exact ((T' l).symm_apply_apply _).trans (congrArg (e l) ((T l).symm_apply_apply (g l)))
    · obtain ⟨hst, eW, hW⟩ := stageStep_of_ne (N := N) h hL hf
        (fun a b p s s' => r • χ a b p s s') he hl
      show stageStep _ he l _ = _
      rw [hW, MarkedWeb.spaceCast_basisElement]
      simp only [e, dif_pos (hs l hl), T, T']
      refine congrArg _ ?_
      exact eq_of_heq ((cast_heq _ g).trans
        ((cast_heq _ g).symm.trans ((cast_heq _ _).symm.trans (cast_heq _ _).symm)))
    · have key : ∀ (x : StagePieceIndex ls), x = ⟨c, .inr (.inr ())⟩ →
          TokenLayer.pieceStep (fun a b p s s' => r • χ a b p s s') _ (τ x.1) (τ' x.1) x.2 =
            r • TokenLayer.pieceStep χ _ (τ x.1) (τ' x.1) x.2 := by
        rintro x rfl
        exact TokenLayer.pieceStep_smul χ _ _ _ hc r
      show stageStep _ he i = _
      rw [stageStep, dif_pos (congrArg Sigma.fst hpiece)]
      exact key _ hpiece

end FoamCat

end
