import Canon.Kontsevich.StringLink
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.StrandChordFeet
import Canon.Lemmas.Kontsevich.TwoHelixChords
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.Tangle.StrandExamples

/-!
# Terms of low degree of the Kontsevich integral of a tangle

The Kontsevich integral of a tangle made of strings begins with the unit, and the normalisation at
the maxima changes neither the term of degree zero nor the term of degree one. The integral of
the trivial string link is the unit. For the twist of two strands through the angle `a` the term
of degree one is the chord between the strands with the coefficient `-a / (2π)`, and the term of
degree two is the diagram of two parallel chords with the coefficient `(a / (2π))² / 2`.

These are the values that notions built on the integral are tested against.
-/

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi MeasureTheory Set ChordDiagram

open scoped Manifold

variable {m : ℕ}

/-- The map from chord diagrams to closed Jacobi diagrams sends the unit to the unit. -/
private theorem ofChordSpace_one : ofChordSpace ℂ (1 : ChordDiagram.Space ℂ 1) = 1 := by
  have h : ∀ D : OnCircles 1,
      ofChordSpace ℂ (ChordDiagram.Space.of ℂ D) = TangleSpace.of ℂ _ (ofChordDiagram D) := by
    intro D
    change Finsupp.lift (ClosedSpace ℂ) ℂ (OnCircles 1)
      (fun D => TangleSpace.of ℂ _ (ofChordDiagram D)) (Finsupp.single D 1) = _
    rw [Finsupp.lift_apply,
      Finsupp.sum_single_index (zero_smul ℂ (TangleSpace.of ℂ _ (ofChordDiagram D))), one_smul]
  rw [ChordDiagram.Space.one_eq_of, h, ofChordDiagram_eq_of_chordTangle, ClosedSpace.one_def]
  exact of_chordTangle_nil ℂ _

/-- The chord diagram without chords on `m` strands is the empty diagram. -/
theorem iso_empty_feetDiagram (W : Fin m → List (Fin 0 × Bool)) (hW : IsFeetCode W) :
    TangleDiagram.Iso (fun _ : Fin m => SiteKind.interval) (TangleDiagram.empty (Fin m))
      (feetDiagram W hW) := by
  have f : Empty ≃ Fin 0 := (Equiv.equivEmpty (Fin 0)).symm
  have g : Empty ≃ Fin 0 × Bool := (Equiv.equivEmpty (Fin 0 × Bool)).symm
  refine TangleDiagram.Iso.of_pair (D := TangleDiagram.empty (Fin m)) (E := feetDiagram W hW)
    f g (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · exact v.elim
    · exact l.elim
  · have h : (feetDiagram W hW).legs s = [] := by
      rcases h' : (feetDiagram W hW).legs s with _ | ⟨x, _⟩
      · rfl
      · exact x.1.elim0
    rw [h]
    exact SiteKind.SameLegs.of_eq _ rfl

/-- In degree zero every family of words is the family of empty words. -/
theorem eq_nil_of_degree_zero (W : Fin m → List (Fin 0 × Bool)) : W = fun _ => [] := by
  funext i
  rcases h : W i with _ | ⟨x, _⟩
  · rfl
  · exact x.1.elim0

/-- The family of empty words lists the feet of the chord diagram without chords. -/
theorem isFeetCode_nil : IsFeetCode (fun _ : Fin m => ([] : List (Fin 0 × Bool))) :=
  ⟨fun _ => List.nodup_nil, fun _ _ _ => List.disjoint_nil_left _, fun f => f.1.elim0⟩

/-- The class of the chord diagram without chords is the unit of the algebra of diagrams on
strands. -/
theorem ofFeet_degree_zero (W : Fin m → List (Fin 0 × Bool)) : ofFeet W = 1 := by
  have hW : IsFeetCode W := by
    rw [eq_nil_of_degree_zero W]
    exact isFeetCode_nil
  unfold ofFeet
  rw [dif_pos hW]
  exact TangleSpace.of_iso (iso_empty_feetDiagram W hW)

/-- Making no chord isolated changes nothing. -/
theorem isolated_empty {d : ℕ} (W : Fin m → List (Fin d × Bool)) : isolated W ∅ = W := by
  funext i
  simp [isolated]

/-- The deframing of a chord diagram without a chord that has both feet on one strand is the
diagram itself. -/
theorem deframed_of_selfChords_eq_empty {d : ℕ} {W : Fin m → List (Fin d × Bool)}
    (h : selfChords W = ∅) : deframed W = ofFeet W := by
  unfold deframed
  rw [h, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
    isolated_empty]

/-- The deframing of the chord diagram without chords is the unit. -/
theorem deframed_degree_zero (W : Fin m → List (Fin 0 × Bool)) : deframed W = 1 := by
  rw [deframed_of_selfChords_eq_empty, ofFeet_degree_zero]
  exact Finset.eq_empty_of_isEmpty _

/-- Two parallel chords joining two strands form a chord diagram on the strands. -/
theorem isFeetCode_parallelChords :
    IsFeetCode (![[(0, false), (1, false)], [(0, true), (1, true)]] :
      Fin 2 → List (Fin 2 × Bool)) := by
  refine ⟨fun i => ?_, fun i i' h => ?_, fun f => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp at h ⊢
  · rcases f with ⟨j, b⟩
    cases b
    · exact ⟨(0 : Fin 2), by fin_cases j <;> simp⟩
    · exact ⟨(1 : Fin 2), by fin_cases j <;> simp⟩

/-- The first foot of the `j`-th chord of a pairing is its smaller point. -/
theorem foot_false {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)) (j : Fin d) :
    foot P (j, false) = (P j).1 := rfl

/-- The second foot of the `j`-th chord of a pairing is its larger point. -/
theorem foot_true {d : ℕ} (P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)) (j : Fin d) :
    foot P (j, true) = (P j).2 := rfl

/-- The words of the feet of a pairing list every foot once. -/
theorem isFeetCode_of_isFeetOf {d : ℕ} {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ)}
    {W : Fin m → List (Fin d × Bool)} (h : IsFeetOf P W) : IsFeetCode W := by
  refine ⟨fun i => ?_, fun i i' hii' => ?_, fun f => ⟨(foot P f).1, ((h _).2 f).mpr rfl⟩⟩
  · exact ((h i).1.imp (fun hfg => ne_of_lt hfg)).imp (fun hne h' => hne (by rw [h']))
  · intro f hf hf'
    exact hii' ((((h i).2 f).mp hf).symm.trans (((h i').2 f).mp hf'))

/-- A chord from the strand `0` to the strand `1` has exactly one diagram: its first foot on the
strand `0` and its second foot on the strand `1`. -/
theorem isFeetOf_chord_iff (s s' : ℝ) (W : Fin 2 → List (Fin 1 × Bool)) :
    IsFeetOf (fun _ : Fin 1 => (((0 : Fin 2), s), ((1 : Fin 2), s'))) W ↔
      W = ![[(0, false)], [(0, true)]] := by
  have key : ∀ (l : List (Fin 1 × Bool)) (a : Fin 1 × Bool), l.Nodup → (∀ f, f ∈ l ↔ f = a) →
      l = [a] := by
    intro l a hl hm
    rcases l with _ | ⟨x, t⟩
    · exact absurd ((hm a).mpr rfl) (by simp)
    · have hx : x = a := (hm x).mp (by simp)
      rcases t with _ | ⟨y, t'⟩
      · rw [hx]
      · have hy : y = a := (hm y).mp (by simp)
        rw [hx, hy] at hl
        simp at hl
  constructor
  · intro h
    have hc := isFeetCode_of_isFeetOf h
    have h0 : W 0 = [(0, false)] := by
      refine key _ _ (hc.1 0) fun f => ?_
      rw [(h 0).2 f]
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    have h1 : W 1 = [(0, true)] := by
      refine key _ _ (hc.1 1) fun f => ?_
      rw [(h 1).2 f]
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl i
    fin_cases i
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]
    · refine ⟨by simp, fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j
      cases b <;> simp [foot]

/-- In degree zero the coefficient of the diagram without chords is one. -/
theorem coefficient_zero (T : TangleB m 0) (W : Fin m → List (Fin 0 × Bool)) :
    coefficient T 0 W = 1 := by
  unfold coefficient
  rw [pow_zero, one_mul]
  have hset : {τ : Fin 0 → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel T (τ j)} = Set.univ := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨fun i => i.elim0, fun j => j.elim0⟩
  rw [hset, Measure.restrict_univ]
  have hint : ∀ τ : Fin 0 → ℝ,
      (∑ᶠ P ∈ {P : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 1 := by
    intro τ
    have : {P : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ) |
        (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W} = Set.univ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fun j => j.elim0, fun i => ?_⟩
      rw [eq_nil_of_degree_zero W]
      exact ⟨List.Pairwise.nil, fun f => f.1.elim0⟩
    rw [this, finsum_mem_univ,
      finsum_eq_single _ (default : Fin 0 → (Fin m × ℝ) × (Fin m × ℝ))]
    · simp
    · intro P hP
      exact absurd (Subsingleton.elim P default) hP
  simp only [hint]
  have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (fun i => i.elim0) := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [integral_const, hv]
  simp

/-- Before the normalisation, the integral of a tangle begins with the unit. -/
theorem unframedTerm_zero (T : TangleB m 0) : unframedTerm T 0 = 1 := by
  unfold unframedTerm
  rw [finsum_eq_single _ (fun _ : Fin m => ([] : List (Fin 0 × Bool)))]
  · rw [coefficient_zero, one_smul, deframed_degree_zero]
  · intro W hW
    exact absurd (eq_nil_of_degree_zero W) hW

/-- If all coefficients of degree `d` vanish, so does the term of degree `d` before the
normalisation. -/
theorem unframedTerm_eq_zero {T : TangleB m 0} {d : ℕ} (h : ∀ W, coefficient T d W = 0) :
    unframedTerm T d = 0 := by
  unfold unframedTerm
  refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
  rw [h W, zero_smul]

/-- If only one chord diagram has a coefficient in degree `d`, the term of degree `d` before the
normalisation is that coefficient times the deframing of the diagram. -/
theorem unframedTerm_eq_single {T : TangleB m 0} {d : ℕ} (W₀ : Fin m → List (Fin d × Bool))
    (h : ∀ W, W ≠ W₀ → coefficient T d W = 0) :
    unframedTerm T d = coefficient T d W₀ • deframed W₀ := by
  unfold unframedTerm
  refine finsum_eq_single _ W₀ fun W hW => ?_
  rw [h W hW, zero_smul]

/-- A tangle all of whose chords have vanishing form has no coefficient in positive degree. -/
theorem coefficient_eq_zero_of_chordForm {T : TangleB m 0} (h : ∀ q, chordForm T q = 0) {d : ℕ}
    (hd : d ≠ 0) (W : Fin m → List (Fin d × Bool)) : coefficient T d W = 0 := by
  unfold coefficient
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hint : ∀ τ : Fin (e + 1) → ℝ,
      (∑ᶠ P ∈ {P : Fin (e + 1) → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsChord T (τ j) (P j)) ∧ IsFeetOf P W},
        ∏ j, (sign T (P j).1 * sign T (P j).2 * chordForm T (P j))) = 0 := by
    intro τ
    refine finsum_mem_eq_zero_of_forall_eq_zero fun P _ => ?_
    exact Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [h, mul_zero])
  simp only [hint]
  simp

/-- Every power of the inverse of the integral of the hump begins with the unit. -/
theorem humpPower_apply_zero (n : ℕ) : humpPower n 0 = 1 := by
  rw [humpPower, ← framedIntegral_knot_zero, Space.Completed.pow_apply_zero inverse_framedIntegral_hump_apply_zero,
    ofChordSpace_one]

/-- No power of the inverse of the integral of the hump has a term of degree one. -/
theorem humpPower_apply_one (n : ℕ) : humpPower n 1 = 0 := by
  rw [humpPower, ← framedIntegral_knot_zero, Space.Completed.pow_apply_one inverse_framedIntegral_hump_apply_zero,
    inverse_framedIntegral_hump_apply_one, smul_zero, map_zero]

/-- The power zero of the inverse of the integral of the hump is the unit series. -/
theorem humpPower_zero (e : ℕ) : humpPower 0 e = if e = 0 then 1 else 0 := by
  unfold humpPower
  rw [pow_zero, Space.Completed.one_apply]
  split_ifs
  · exact ofChordSpace_one
  · exact map_zero _

/-- Dividing by the power zero of the integral of the hump changes nothing. -/
theorem normalize_zero (i : Fin m)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i 0 y = y := by
  funext d
  unfold stringLinkIntegral.normalize
  rw [Finset.sum_eq_single (0, d)]
  · rw [humpPower_zero, if_pos rfl]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.mem_antidiagonal.mp hp
      ext <;> simp_all
    rw [humpPower_zero, if_neg h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h

/-- The normalisation does not change the term of degree zero. -/
theorem normalize_apply_zero (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i n y 0 = y 0 := by
  unfold stringLinkIntegral.normalize
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, humpPower_apply_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- The normalisation does not change the term of degree one. -/
theorem normalize_apply_one (i : Fin m) (n : ℕ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.normalize i n y 1 = y 1 := by
  unfold stringLinkIntegral.normalize
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, humpPower_apply_zero,
    humpPower_apply_one, map_zero, LinearMap.zero_apply, add_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- The series `exp (w Θ / 2)` begins with the unit. -/
theorem framingFactor_apply_zero (w : ℤ) : framingFactor w 0 = 1 := by
  unfold framingFactor
  rw [framedIntegral.expTheta_apply_zero, ofChordSpace_one]

/-- For the framing number zero the series `exp (w Θ / 2)` is the unit series. -/
theorem framingFactor_zero (e : ℕ) : framingFactor 0 e = if e = 0 then 1 else 0 := by
  unfold framingFactor
  change ofChordSpace ℂ
    (((((0 : ℤ) : ℂ) / 2) ^ e / (e.factorial : ℂ)) •
      Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ e) = _
  split_ifs with he
  · subst he
    rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, ofChordSpace_one]
  · rw [Int.cast_zero, zero_div, zero_pow he, zero_div, zero_smul, map_zero]

/-- The framing number zero changes nothing. -/
theorem frame_zero (i : Fin m)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i 0 y = y := by
  funext d
  unfold stringLinkIntegral.frame
  rw [Finset.sum_eq_single (0, d)]
  · rw [framingFactor_zero, if_pos rfl]
    exact TangleSpace.connSum_empty_left ℂ _ i _ _
  · intro p hp hne
    have h1 : p.1 ≠ 0 := by
      intro h0
      apply hne
      have := Finset.mem_antidiagonal.mp hp
      ext <;> simp_all
    rw [framingFactor_zero, if_neg h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add d)) h

/-- The framing does not change the term of degree zero. -/
theorem frame_apply_zero (i : Fin m) (w : ℤ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    stringLinkIntegral.frame i w y 0 = y 0 := by
  unfold stringLinkIntegral.frame
  rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, framingFactor_apply_zero]
  exact TangleSpace.connSum_empty_left ℂ _ i _ _

/-- With the zero framing the framed integral is the integral of the tangle without framing. -/
theorem framedTerm_zero_framing (T : TangleB m 0) : framedTerm T 0 = unframedTerm T := by
  unfold framedTerm
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Pi.zero_apply, frame_zero]

/-- The framed integral of a tangle begins with the unit. -/
theorem framedTerm_apply_zero (T : TangleB m 0) (w : Fin m → ℤ) : framedTerm T w 0 = 1 := by
  unfold framedTerm
  induction List.finRange m with
  | nil => exact unframedTerm_zero T
  | cons i l ih => rw [List.foldr_cons, frame_apply_zero, ih]

/-- The Kontsevich integral of a tangle begins with the unit. -/
theorem term_zero (T : TangleB m 0) (w : Fin m → ℤ) : term T w 0 = 1 := by
  unfold term
  induction List.finRange m with
  | nil => exact framedTerm_apply_zero T w
  | cons i l ih => rw [List.foldr_cons, normalize_apply_zero, ih]

/-- The term of degree one of the Kontsevich integral of a tangle with the zero framing is not
changed by the normalisation. -/
theorem term_one (T : TangleB m 0) : term T 0 1 = unframedTerm T 1 := by
  unfold term
  rw [framedTerm_zero_framing]
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, normalize_apply_one, ih]

/-- A strand on which the height has no critical point has no maximum. -/
theorem numMaxima_eq_zero_of_deriv_ne_zero {T : TangleB m 0} {i : Fin m}
    (h : ∀ s, deriv (T.arcHeight i) s ≠ 0) : numMaxima T i = 0 := by
  unfold numMaxima
  have : {s : ℝ | s ∈ Ioo (0 : ℝ) 1 ∧ IsLocalMax (T.arcHeight i) s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun _ hmax => h s hmax.deriv_eq_zero
  rw [this, Set.ncard_empty]

/-- For a tangle without maxima the normalisation does nothing. -/
theorem term_eq_unframedTerm {T : TangleB m 0} (h : ∀ i, numMaxima T i = 0) :
    term T 0 = unframedTerm T := by
  unfold term
  rw [framedTerm_zero_framing]
  induction List.finRange m with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, h i, normalize_zero, ih]

/-! ### The trivial string link -/

section VerticalStrands

variable {n : ℕ}

/-- The complex coordinate is constant along a vertical strand. -/
theorem planar_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    planar (TangleB.verticalStrands w h hw hh p hp hpw) i = fun _ => ((p i : ℝ) : ℂ) := by
  funext s
  unfold planar
  rw [TangleB.verticalStrands_arc]
  rfl

/-- The height along a vertical strand decreases at constant speed. -/
theorem height_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    (TangleB.verticalStrands w h hw hh p hp hpw).arcHeight i = fun s => h * (1 - s) := by
  funext s
  unfold TangleB.arcHeight
  rw [TangleB.verticalStrands_arc]

/-- The complex coordinate does not move along a vertical strand. -/
theorem slope_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (q : Fin n × ℝ) :
    stringLinkIntegral.slope (TangleB.verticalStrands w h hw hh p hp hpw) q = 0 := by
  unfold stringLinkIntegral.slope
  rw [planar_verticalStrands, deriv_const, zero_div]

/-- Every chord of the vertical strands has vanishing form. -/
theorem chordForm_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    chordForm (TangleB.verticalStrands w h hw hh p hp hpw) q = 0 := by
  unfold chordForm
  rw [slope_verticalStrands, slope_verticalStrands, sub_zero, zero_div]

/-- The derivative of the height along a vertical strand. -/
theorem deriv_height_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) (s : ℝ) :
    deriv ((TangleB.verticalStrands w h hw hh p hp hpw).arcHeight i) s = -h := by
  rw [height_verticalStrands]
  have h1 : HasDerivAt (fun s : ℝ => h * (1 - s)) (-h) s :=
    (((hasDerivAt_id' s).const_sub 1).const_mul h).congr_deriv (by ring)
  exact h1.deriv

/-- The vertical strands have no maxima. -/
theorem numMaxima_verticalStrands (w h : ℝ) (hw : 0 < w) (hh : 0 < h) (p : Fin n → ℝ)
    (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) w) (i : Fin n) :
    numMaxima (TangleB.verticalStrands w h hw hh p hp hpw) i = 0 :=
  numMaxima_eq_zero_of_deriv_ne_zero fun s => by
    rw [deriv_height_verticalStrands]
    exact neg_ne_zero.mpr hh.ne'

end VerticalStrands

/-! ### The twist of two strands -/

section TwoHelix

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

/-- The height falls at the rate `h` along both strands of the twist. -/
private theorem deriv_height_twoHelix (i : Fin 2) (s : ℝ) :
    deriv ((TangleB.twoHelix h hh a ha).arcHeight i) s = -h :=
  (TangleB.hasDerivAt_twoHelix_height h hh a ha i s).deriv

/-- The derivative of the planar coordinate along a strand of the twist. -/
private theorem deriv_planar_twoHelix (i : Fin 2) (s : ℝ) :
    deriv (planar (TangleB.twoHelix h hh a ha) i) s =
      (TangleB.twoHelixRadius i : ℂ) * ((a : ℂ) * Complex.I) *
        Complex.exp ((a : ℂ) * Complex.I * (s : ℂ)) :=
  (TangleB.hasDerivAt_twoHelix_planar h hh a ha i s).deriv

/-- The twist has one chord at every level of its box, from the first strand to the second. -/
private theorem isChord_twoHelix (τ : ℝ) (q : (Fin 2 × ℝ) × (Fin 2 × ℝ)) :
    IsChord (TangleB.twoHelix h hh a ha) τ q ↔
      τ ∈ Icc (0 : ℝ) h ∧ q = ((0, 1 - τ / h), (1, 1 - τ / h)) :=
  TangleB.twoHelix_chord_iff h hh a ha τ q

/-- The twist of two strands has no maxima. -/
theorem numMaxima_twoHelix (i : Fin 2) : numMaxima (TangleB.twoHelix h hh a ha) i = 0 :=
  numMaxima_eq_zero_of_deriv_ne_zero fun s => by
    rw [deriv_height_twoHelix]
    exact neg_ne_zero.mpr hh.ne'

/-- Both strands of the twist run downwards: every point has the sign `-1`. -/
theorem sign_twoHelix (q : Fin 2 × ℝ) : sign (TangleB.twoHelix h hh a ha) q = -1 := by
  unfold sign
  rw [deriv_height_twoHelix, if_pos (neg_lt_zero.mpr hh)]

/-- The regular levels of the twist are the levels strictly between the bottom and the top of
its box. -/
theorem isRegularLevel_twoHelix (τ : ℝ) :
    IsRegularLevel (TangleB.twoHelix h hh a ha) τ ↔ 0 < τ ∧ τ < h := by
  unfold IsRegularLevel
  refine ⟨fun hτ => ⟨hτ.1, hτ.2.1⟩, fun hτ => ⟨hτ.1, hτ.2, fun i s _ _ => ?_⟩⟩
  rw [deriv_height_twoHelix]
  exact neg_ne_zero.mpr hh.ne'

/-- The form of the chord that joins the two strands of the twist at one level: the strands
turn through the angle `a` while the height falls by `h`, so `d log (z₀ - z₁) = -(a i / h) dt`. -/
theorem chordForm_twoHelix (s : ℝ) :
    chordForm (TangleB.twoHelix h hh a ha) ((0, s), (1, s)) =
      -((a : ℂ) * Complex.I) / (h : ℂ) := by
  unfold chordForm stringLinkIntegral.slope
  rw [deriv_planar_twoHelix, deriv_planar_twoHelix, deriv_height_twoHelix,
    deriv_height_twoHelix]
  exact TangleB.twoHelix_chordForm h hh a ha s

/-- The coefficients of degree one of the twist of two strands through the angle `a`: the chord
from the first strand to the second has the coefficient `-a / (2π)`, which is `-1` for the full
twist `a = 2π` and `1` for its inverse, and every other chord diagram has the coefficient
zero. -/
theorem coefficient_twoHelix_one (W : Fin 2 → List (Fin 1 × Bool)) :
    coefficient (TangleB.twoHelix h hh a ha) 1 W =
      if W = ![[(0, false)], [(0, true)]] then -(a : ℂ) / (2 * (Real.pi : ℂ)) else 0 := by
  unfold coefficient
  have hS : ∀ τ : Fin 1 → ℝ, τ ∈ {τ : Fin 1 → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (TangleB.twoHelix h hh a ha) (τ j)} ↔ 0 < τ 0 ∧ τ 0 < h := by
    intro τ
    simp only [Set.mem_ofPred_eq, isRegularLevel_twoHelix]
    refine ⟨fun hτ => hτ.2 0, fun hτ => ⟨Subsingleton.strictAnti τ, fun j => ?_⟩⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    exact hτ
  have hP : ∀ τ : Fin 1 → ℝ, 0 < τ 0 ∧ τ 0 < h →
      ∀ P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ),
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ↔
          P = fun _ => ((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)) := by
    intro τ hτ P
    constructor
    · intro hc
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact ((isChord_twoHelix h hh a ha _ _).1 (hc 0)).2
    · rintro rfl j
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨hτ.1.le, hτ.2.le⟩, rfl⟩
  by_cases hW : W = ![[(0, false)], [(0, true)]]
  · rw [if_pos hW, TangleB.setIntegral_level_eq h hh hS
      (c := -1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ)))]
    · exact TangleB.twoHelix_coefficient_value h a hh
    · intro τ hτ
      have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} =
          {fun _ => ((0, 1 - τ 0 / h), (1, 1 - τ 0 / h))} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP τ ((hS τ).1 hτ)]
        refine ⟨fun hc => hc.1, ?_⟩
        rintro rfl
        exact ⟨rfl, (isFeetOf_chord_iff _ _ W).2 hW⟩
      rw [hset, finsum_mem_singleton, Fin.prod_univ_one, sign_twoHelix, sign_twoHelix,
        chordForm_twoHelix]
  · rw [if_neg hW, TangleB.setIntegral_level_eq h hh hS (c := 0), mul_zero, mul_zero]
    intro τ hτ
    have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        hP τ ((hS τ).1 hτ), not_and]
      rintro rfl hf
      exact hW ((isFeetOf_chord_iff _ _ W).1 hf)
    rw [hset, finsum_mem_empty]

/-- The term of degree one of the Kontsevich integral of the twist of two strands through the
angle `a`: the chord from the first strand to the second, with the coefficient `-a / (2π)`. -/
theorem term_twoHelix_one :
    term (TangleB.twoHelix h hh a ha) 0 1 =
      (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.interval)
          (SmallDiagram.strandChord (0 : Fin 2) 1) := by
  have hself : selfChords (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) = ∅ := by
    decide
  rw [term_one, unframedTerm_eq_single ![[(0, false)], [(0, true)]] fun W hW => by
      rw [coefficient_twoHelix_one, if_neg hW],
    coefficient_twoHelix_one, if_pos rfl, deframed_of_selfChords_eq_empty hself, ofFeet_chord]

/-- Two chords from the strand `0` to the strand `1`, the chord `0` before the chord `1` along
the strands, have exactly one diagram: two parallel chords. -/
theorem isFeetOf_two_chords_iff {s₀ s₁ : ℝ} (hs : s₀ < s₁) (W : Fin 2 → List (Fin 2 × Bool)) :
    IsFeetOf (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) W ↔
      W = ![[(0, false), (1, false)], [(0, true), (1, true)]] := by
  have hpar : IsFeetOf (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
      Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ))
      ![[(0, false), (1, false)], [(0, true), (1, true)]] := by
    intro i
    fin_cases i
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
    · refine ⟨by simp [foot, hs], fun f => ?_⟩
      rcases f with ⟨j, b⟩
      fin_cases j <;> cases b <;> simp [foot]
  refine ⟨fun hW => ?_, fun hW => hW ▸ hpar⟩
  funext i
  have : Std.Antisymm fun f g : Fin 2 × Bool =>
      (foot (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) f).2 < (foot _ g).2 :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  have : Std.Irrefl fun f g : Fin 2 × Bool =>
      (foot (![(((0 : Fin 2), s₀), ((1 : Fin 2), s₀)), ((0, s₁), (1, s₁))] :
        Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ)) f).2 < (foot _ g).2 :=
    ⟨fun _ => lt_irrefl _⟩
  exact List.Pairwise.eq_of_mem_iff (hW i).1 (hpar i).1
    fun f => ((hW i).2 f).trans ((hpar i).2 f).symm

/-- The coefficients of degree two of the twist of two strands through the angle `a`: the two
parallel chords between the strands have the coefficient `(a / (2π))² / 2`, the integral of the
constant `(a / (2π h))²` over the triangle of the pairs of levels `h > t₁ > t₂ > 0`, and every
other chord diagram has the coefficient zero. -/
theorem coefficient_twoHelix_two (W : Fin 2 → List (Fin 2 × Bool)) :
    coefficient (TangleB.twoHelix h hh a ha) 2 W =
      if W = ![[(0, false), (1, false)], [(0, true), (1, true)]] then
        ((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2 else 0 := by
  unfold coefficient
  have hS : ∀ τ : Fin 2 → ℝ, τ ∈ {τ : Fin 2 → ℝ | StrictAnti τ ∧
      ∀ j, IsRegularLevel (TangleB.twoHelix h hh a ha) (τ j)} ↔
        τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h := by
    intro τ
    simp only [Set.mem_ofPred_eq, isRegularLevel_twoHelix]
    constructor
    · rintro ⟨hanti, hreg⟩
      exact ⟨hanti (by decide : (0 : Fin 2) < 1), (hreg 1).1, (hreg 0).2⟩
    · rintro ⟨h10, h1, h0⟩
      refine ⟨Fin.strictAnti_iff_succ_lt.2 fun i => ?_, fun j => ?_⟩
      · fin_cases i
        exact h10
      · fin_cases j
        · exact ⟨h1.trans h10, h0⟩
        · exact ⟨h1, h10.trans h0⟩
  have hP : ∀ τ : Fin 2 → ℝ, τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < h →
      ∀ P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ),
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ↔
          P = ![((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)), ((0, 1 - τ 1 / h), (1, 1 - τ 1 / h))] := by
    intro τ hτ P
    constructor
    · intro hc
      funext j
      fin_cases j
      · exact ((isChord_twoHelix h hh a ha _ _).1 (hc 0)).2
      · exact ((isChord_twoHelix h hh a ha _ _).1 (hc 1)).2
    · rintro rfl j
      fin_cases j
      · exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨(hτ.2.1.trans hτ.1).le, hτ.2.2.le⟩, rfl⟩
      · exact (isChord_twoHelix h hh a ha _ _).2 ⟨⟨hτ.2.1.le, (hτ.1.trans hτ.2.2).le⟩, rfl⟩
  have hlt : ∀ τ : Fin 2 → ℝ, τ 1 < τ 0 → 1 - τ 0 / h < 1 - τ 1 / h := by
    intro τ h10
    have := div_lt_div_of_pos_right h10 hh
    linarith
  by_cases hW : W = ![[(0, false), (1, false)], [(0, true), (1, true)]]
  · rw [if_pos hW, TangleB.setIntegral_two_levels_eq h hh hS
      (c := (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))) *
        (-1 * -1 * (-((a : ℂ) * Complex.I) / (h : ℂ))))]
    · exact TangleB.twoHelix_coefficient_value_two h a hh
    · intro τ hτ
      have hτ' := (hS τ).1 hτ
      have hset : {P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} =
          {![((0, 1 - τ 0 / h), (1, 1 - τ 0 / h)), ((0, 1 - τ 1 / h), (1, 1 - τ 1 / h))]} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hP τ hτ']
        refine ⟨fun hc => hc.1, ?_⟩
        rintro rfl
        exact ⟨rfl, (isFeetOf_two_chords_iff (hlt τ hτ'.1) W).2 hW⟩
      rw [hset, finsum_mem_singleton, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [sign_twoHelix, sign_twoHelix, chordForm_twoHelix, sign_twoHelix, sign_twoHelix,
        chordForm_twoHelix]
  · rw [if_neg hW, TangleB.setIntegral_two_levels_eq h hh hS (c := 0), mul_zero, mul_zero]
    intro τ hτ
    have hτ' := (hS τ).1 hτ
    have hset : {P : Fin 2 → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord (TangleB.twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hP τ hτ', not_and]
      rintro rfl hf
      exact hW ((isFeetOf_two_chords_iff (hlt τ hτ'.1) W).1 hf)
    rw [hset, finsum_mem_empty]

/-- The term of degree two of the Kontsevich integral of the twist of two strands through the
angle `a`: the two parallel chords between the strands, with the coefficient `(a / (2π))² / 2`,
as in the exponential of `-a / (2π)` times the chord. -/
theorem term_twoHelix_two :
    term (TangleB.twoHelix h hh a ha) 0 2 =
      (((a : ℂ) / (2 * (Real.pi : ℂ))) ^ 2 / 2) •
        ofFeet (![[(0, false), (1, false)], [(0, true), (1, true)]] :
          Fin 2 → List (Fin 2 × Bool)) := by
  have hself : selfChords (![[(0, false), (1, false)], [(0, true), (1, true)]] :
      Fin 2 → List (Fin 2 × Bool)) = ∅ := by
    decide
  rw [term_eq_unframedTerm (numMaxima_twoHelix h hh a ha),
    unframedTerm_eq_single ![[(0, false), (1, false)], [(0, true), (1, true)]] fun W hW => by
      rw [coefficient_twoHelix_two, if_neg hW],
    coefficient_twoHelix_two, if_pos rfl, deframed_of_selfChords_eq_empty hself]

end TwoHelix

end stringLinkIntegral

open Jacobi

/-- The term of degree `d` of the Kontsevich integral of a tangle, as a coefficient of the
series. -/
theorem coeff_stringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    PowerSeries.coeff d (stringLinkIntegral T w :
      PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))) =
      stringLinkIntegral.term T w d :=
  PowerSeries.coeff_mk _ _

/-- The Kontsevich integral of a tangle begins with the unit, the empty diagram. -/
theorem component_zero_stringLinkIntegral {m : ℕ} (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion.component _ 0 (stringLinkIntegral T w) = 1 := by
  rw [GradedCompletion.component_apply, coeff_stringLinkIntegral, stringLinkIntegral.term_zero]

/-- A tangle without maxima all of whose chords have vanishing form has, with the zero framing,
the Kontsevich integral one. -/
theorem stringLinkIntegral_eq_one {m : ℕ} {T : TangleB m 0}
    (hc : ∀ i, stringLinkIntegral.numMaxima T i = 0)
    (h : ∀ q, stringLinkIntegral.chordForm T q = 0) : stringLinkIntegral T 0 = 1 := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  rw [coeff_stringLinkIntegral, stringLinkIntegral.term_eq_unframedTerm hc]
  change _ = PowerSeries.coeff d (1 : PowerSeries _)
  rw [PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    exact stringLinkIntegral.unframedTerm_zero T
  · exact stringLinkIntegral.unframedTerm_eq_zero
      (stringLinkIntegral.coefficient_eq_zero_of_chordForm h hd)

/-- The Kontsevich integral of the trivial string link with the zero framing, the vertical
strands over any points, is the unit. -/
theorem stringLinkIntegral_verticalStrands {n : ℕ} (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (p : Fin n → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Set.Ioo (0 : ℝ) w) :
    stringLinkIntegral (TangleB.verticalStrands w h hw hh p hp hpw) 0 = 1 :=
  stringLinkIntegral_eq_one
    (fun i => stringLinkIntegral.numMaxima_verticalStrands w h hw hh p hp hpw i)
    (fun q => stringLinkIntegral.chordForm_verticalStrands w h hw hh p hp hpw q)

/-- The term of degree `1` of the logarithm of the Kontsevich integral of the twist of two strands
through the angle `a`, with the zero framing: the chord between the strands with the coefficient
`-a / (2π)`. -/
theorem component_one_log_stringLinkIntegral_twoHelix (h : ℝ) (hh : 0 < h) (a : ℝ)
    (ha : Real.sin a = 0) :
    GradedCompletion.component _ 1
        (GradedCompletion.log (stringLinkIntegral (TangleB.twoHelix h hh a ha) 0)) =
      (-(a : ℂ) / (2 * (Real.pi : ℂ))) •
        TangleSpace.of ℂ (fun _ : Fin 2 => SiteKind.interval)
          (SmallDiagram.strandChord (0 : Fin 2) 1) := by
  rw [GradedCompletion.component_one_log, GradedCompletion.component_apply,
    coeff_stringLinkIntegral, stringLinkIntegral.term_twoHelix_one]

end Kontsevich

end
