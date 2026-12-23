/-
The frames of the words given by the resolutions of drawn braid closures.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamRational
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylDots
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylPlaced

/-!
# Resolutions as frames

A resolution of the drawn closure of a braid word is a frame of the word of its thick edges: its
colourings are the closed choices there and the gauge is that of the coloured resolution times,
at the top level, the values of the cups of the strands.  Every word is such a word, and a dot
realises a variable below any letters.

* `GlFoam.BraidDrawing.resolutionFrame`, `GlFoam.BraidDrawing.resolutionFrames`: the frames.
* `GlFoam.BraidDrawing.resolutionFrames_nonempty`: every word has one.
* `GlFoam.BraidDrawing.isRealised_of_colourMatrix`: the criterion for integral colour matrices.
* `GlFoam.BraidDrawing.hasRealisation_variableMul`: variables.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

namespace BraidDrawing

open Vinyl

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (N : ℕ) (r : (diagram w).State) {v : List ℕ}

/-- The colourings of a resolution as the closed choices of the word of its thick edges. -/
noncomputable def colouringChoice (h : wideWord w r = v) :
    {γ // γ ∈ ((diagram w).resolution r).colourings N} ≃ Vinyl.ClosedChoice N m v :=
  ((levelColouringEquiv w N r).symm.trans
    (Equiv.ofBijective _ (toChoice_bijective w N r))).trans
      (Equiv.subtypeEquivRight fun p => by rw [h])

/-- The value of the cups of the strands coloured as a level. -/
noncomputable def levelFactor (y : Fin m → Fin N) : FractionRing (MvPolynomial (Fin N) ℚ) :=
  ∏ q, (∏ j ∈ Finset.univ.erase (y q), LinkPoly.FoamEvaluation.diagonal ℚ (y q) j)⁻¹

/-- A resolution as a frame of the word of its thick edges. -/
noncomputable def resolutionFrame (h : wideWord w r = v) : WordFrame N m v where
  web := (diagram w).resolution r
  hasDualFamilies := (diagram w).hasDualFamilies_resolution_of_moves N
    (isTraceInvariant_hasDualFamilies N) (Brick.brickMoves_hasDualFamilies N) r
  choice := colouringChoice w N r h
  gauge γ := ratFunMap N ℚ (colouringGauge ((levelColouringEquiv w N r).symm γ)) *
    levelFactor N (((levelColouringEquiv w N r).symm γ).1 0)

/-- The frames of a word from resolutions. -/
noncomputable def resolutionFrames (N m : ℕ) (v : List ℕ) : Set (WordFrame N m v) :=
  {Φ | ∃ (w : List (Fin (m - 1) × Bool)) (r : (diagram w).State) (h : wideWord w r = v),
    Φ = resolutionFrame w N r h}

/-- A resolution is one of the frames of its word. -/
theorem resolutionFrame_mem (h : wideWord w r = v) :
    resolutionFrame w N r h ∈ resolutionFrames N m v :=
  ⟨w, r, h, rfl⟩

/-- The choice at a coloured resolution. -/
theorem choice_levelColouringEquiv (h : wideWord w r = v) (a : LevelColouring w N r) :
    ((resolutionFrame w N r h).choice (levelColouringEquiv w N r a)).1 =
      (a.1 0, choicesOf (wide w r) a.1) := by
  show (colouringChoice w N r h _).1 = _
  simp [colouringChoice, toChoice]

/-- The gauge at a coloured resolution. -/
theorem gauge_levelColouringEquiv (h : wideWord w r = v) (a : LevelColouring w N r) :
    (resolutionFrame w N r h).gauge (levelColouringEquiv w N r a) =
      ratFunMap N ℚ (colouringGauge a) * levelFactor N (a.1 0) := by
  show ratFunMap N ℚ (colouringGauge _) * levelFactor N _ = _
  rw [Equiv.symm_apply_apply]

/-- Every word is the word of the thick edges of a resolution. -/
theorem resolutionFrames_nonempty (hv : ∀ x ∈ v, x + 1 < m) :
    (resolutionFrames N m v).Nonempty := by
  let w : List (Fin (m - 1) × Bool) :=
    v.pmap (fun x hx => (⟨x, hx⟩, true)) fun x hx => Nat.lt_sub_of_add_lt (hv x hx)
  refine ⟨_, resolutionFrame_mem w N ((stateEquiv w).symm fun _ => true) ?_⟩
  rw [wideWord_eq_wideLetters, show wide w ((stateEquiv w).symm fun _ => true) = fun _ => true from
    (stateEquiv w).apply_symm_apply fun _ => true]
  have key : ∀ (l : List (Fin (m - 1))),
      (KhovanovRozansky.wideLetters (l.map fun i => (i, true))).map Fin.val = l.map Fin.val := by
    intro l
    induction l with
    | nil => simp [KhovanovRozansky.wideLetters]
    | cons x l ih => simp_all [KhovanovRozansky.wideLetters]
  rw [show (List.ofFn fun c => ((w.get c).1, true)) = (w.map Prod.fst).map fun i => (i, true) by
    rw [List.map_map, ← List.ofFn_getElem_eq_map]
    rfl, key]
  simp [w, List.map_pmap]

variable {w N r}

/-- An integral matrix on two resolutions whose entries times the gauge below are the gauge above
times the local coefficients of a map, between equal top levels, acts on the rows as the map. -/
theorem row_invariantsMap_of_colourMatrix {w' : List (Fin (m - 1) × Bool)} {r' : (diagram w').State}
    {v' : List ℕ} (h : wideWord w r = v) (h' : wideWord w' r' = v')
    {f : bottSamelson m v →ₗ[Sides m] bottSamelson m v'}
    {L : (Fin m → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasValueMatrix f L)
    {M : Matrix (Fin ((diagram w).resolution r).numEdges → Finset (Fin N))
      (Fin ((diagram w').resolution r').numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hentry : ∀ (a : LevelColouring w N r) (b : LevelColouring w' N r'),
      ratFunMap N ℚ
          (M (levelColouringEquiv w N r a).1 (levelColouringEquiv w' N r' b).1 *
            colouringGauge a) =
        if a.1 0 = b.1 0 then
          ratFunMap N ℚ (colouringGauge b) *
            L (b.1 0) (choicesOf (wide w' r') b.1) (choicesOf (wide w r) a.1)
        else 0)
    (x : invariants (bottSamelson m v)) :
    (resolutionFrame w' N r' h').rows.row (invariantsMap f x) =
      Matrix.vecMul ((resolutionFrame w N r h).rows.row x) (rationalMatrix M) := by
  refine WordFrame.row_invariantsMap_of_valueMatrix hf (fun γ γ' => ?_) x
  obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γ
  obtain ⟨b, rfl⟩ := (levelColouringEquiv w' N r').surjective γ'
  have e := hentry a b
  rw [map_mul] at e
  rw [choice_levelColouringEquiv, choice_levelColouringEquiv, gauge_levelColouringEquiv,
    gauge_levelColouringEquiv]
  show ratFunMap N ℚ (M _ _) * (ratFunMap N ℚ (colouringGauge a) * levelFactor N (a.1 0)) = _
  rw [← mul_assoc]
  dsimp only
  split_ifs with htop
  · rw [if_pos htop] at e
    rw [e, htop, mul_right_comm]
  · rw [if_neg htop] at e
    rw [e, zero_mul]

/-- **The criterion.**  An integral matrix of a degree on two resolutions whose entries times the
gauge below are the gauge above times the local coefficients, between equal top levels, realises
the map. -/
theorem isRealised_of_colourMatrix {w' : List (Fin (m - 1) × Bool)} {r' : (diagram w').State}
    {v' : List ℕ} (h : wideWord w r = v) (h' : wideWord w' r' = v')
    {f : bottSamelson m v →ₗ[Sides m] bottSamelson m v'}
    {L : (Fin m → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hf : HasLocalMatrix f L) {s : ℤ}
    (hs : ∀ D, ∀ x ∈ homogeneousPart v D, f x ∈ homogeneousPart v' (D + s))
    {M : Matrix (Fin ((diagram w).resolution r).numEdges → Finset (Fin N))
      (Fin ((diagram w').resolution r').numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hM : IsMatrixOfDegree s (rationalMatrix M))
    (hentry : ∀ (a : LevelColouring w N r) (b : LevelColouring w' N r'),
      ratFunMap N ℚ
          (M (levelColouringEquiv w N r a).1 (levelColouringEquiv w' N r' b).1 *
            colouringGauge a) =
        if a.1 0 = b.1 0 then
          ratFunMap N ℚ (colouringGauge b) *
            L (b.1 0) (choicesOf (wide w' r') b.1) (choicesOf (wide w r) a.1)
        else 0) :
    (resolutionFrame w N r h).rows.IsRealised (resolutionFrame w' N r' h').rows f s :=
  ⟨hs, _, hM, row_invariantsMap_of_colourMatrix h h' hf.hasValueMatrix hentry⟩

/-- **Variables.**  A dot realises a variable below any letters. -/
theorem hasRealisation_variableMul (v : List ℕ) (x : Fin m ⊕ Fin m) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((X x : Sides m) • (LinearMap.id : bottSamelson m v →ₗ[Sides m] bottSamelson m v))
      g)
    (hv₁ : ∀ y ∈ v₁, y + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  have key : ∃ u, v₁ = u ++ v ∧ v₂ = u ++ v ∧
      ∀ (y : Fin m → FractionRing (MvPolynomial (Fin N) ℚ)) bs z,
        wordEval v₂ y bs (g z) = variableFactor u v x y bs * wordEval v₁ y bs z := by
    clear hv₁
    induction hg with
    | here => exact ⟨[], rfl, rfl, fun y bs z => wordEval_variable_smul v x y bs z⟩
    | @cons a h _ _ g _ ih =>
      obtain ⟨u, rfl, rfl, he⟩ := ih
      exact ⟨a :: u, rfl, rfl, fun y bs z =>
        (wordEval_consMap_mul h he y bs z).trans (by rw [variableFactor_cons])⟩
  obtain ⟨u, rfl, rfl, he⟩ := key
  obtain ⟨_, _, hdeg⟩ := hg.exists_prefix (N := N)
  obtain ⟨Φ, hΦ⟩ := resolutionFrames_nonempty N hv₁
  obtain ⟨w, r, h, rfl⟩ := hΦ
  obtain ⟨e, hM, hval⟩ := exists_variableDot w N r h x
  refine ⟨_, resolutionFrame_mem w N r h, _, resolutionFrame_mem w N r h, 2,
    fun D z hz => hdeg.2.2 2 (fun {_ _} hu => variable_smul_mem_homogeneousPart v x hu) hz,
    _, hM, fun z => ?_⟩
  funext γ
  obtain ⟨a, rfl⟩ := (levelColouringEquiv w N r).surjective γ
  refine Eq.trans ?_ (hval _ a).symm
  have hrow : ∀ z, (resolutionFrame w N r h).rows.row z (levelColouringEquiv w N r a) =
      ratFunMap N ℚ (colouringGauge a) * levelFactor N (a.1 0) *
        wordEval (u ++ v) (levelPoint (a.1 0)) (choicesOf (wide w r) a.1) z.1 := fun z => by
    erw [WordFrame.rows_row_apply, choice_levelColouringEquiv, gauge_levelColouringEquiv]
  erw [hrow, hrow, invariantsMap_coe, he]
  rw [mul_comm (variableFactor u v x _ _), ← mul_assoc]
  rfl

end BraidDrawing

end GlFoam
