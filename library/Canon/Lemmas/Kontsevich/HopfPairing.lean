/-
Pairings with one chord between the two circles of the Hopf link in Morse position.
-/
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.HopfIntegral
import Canon.ChordDiagram.Endpoints
import Canon.Lemmas.ChordDiagram.Code
import Canon.Lemmas.ChordDiagram.Degree
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.BigOperators.Finprod

/-!
# One chord between two linked circles

The part of degree one of the Kontsevich integral of a link with two components has one
coefficient that does not involve an isolated chord: that of the diagram whose chord joins the
two circles. This file reduces this coefficient, for the Hopf link `Kontsevich.morseHopf`, to the
integral `Kontsevich.integral_hopf_of_sign`. The reduction is stated for any description of the
regular
levels, of the chords and of the weight of a chord that agrees with the expected one, so that it
applies to every way of spelling the integrand.

* `Kontsevich.mixedChord`: the diagram on two circles with one chord joining them.
* `Kontsevich.ofEndpoints_one_eq_mixedChord_iff`: one chord gives this diagram exactly when its
  feet lie on different circles.
* `Kontsevich.hopf_pairing_integral`: the value `-2πi` of the integral over the levels.
-/

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory

open scoped Manifold

/-- The chord diagram on two circles with a single chord, which joins the two circles. -/
def mixedChord : OnCircles 2 := OnCircles.mk ![[0], [0]] (by decide)

theorem order_mixedChord : mixedChord.order = 1 := by decide

/-- On two circles, a chord diagram with one chord is `mixedChord` or has an isolated chord. -/
theorem eq_mixedChord_or_hasIsolatedChord {D : OnCircles 2} (h : D.order = 1) :
    D = mixedChord ∨ D.HasIsolatedChord := by
  have key : ∀ D ∈ OnCircles.ofOrder 2 1, D = mixedChord ∨ D.HasIsolatedChord := by decide
  exact key D (OnCircles.mem_ofOrder.2 h)

/-- On one circle, a chord diagram with one chord has an isolated chord. -/
theorem hasIsolatedChord_of_order_eq_one {D : OnCircles 1} (h : D.order = 1) :
    D.HasIsolatedChord := by
  have key : ∀ D ∈ OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
  exact key D (OnCircles.mem_ofOrder.2 h)

/-- The Gauss code of a single chord: each circle reads the name `0` once for each foot of the
chord that it carries. -/
theorem endpointWords_one {k : ℕ} (e : Fin 1 → Bool → Fin k × ℝ) (c : Fin k) :
    endpointWords e c = List.replicate
      ((if (e 0 false).1 = c then 1 else 0) + (if (e 0 true).1 = c then 1 else 0)) 0 := by
  rw [List.eq_replicate_iff]
  constructor
  · unfold endpointWords
    rw [List.length_map, List.length_insertionSort]
    simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    by_cases h1 : (e 0 false).1 = c <;> by_cases h2 : (e 0 true).1 = c <;>
      simp [h1, h2]
  · intro b hb
    unfold endpointWords at hb
    rw [List.mem_map] at hb
    obtain ⟨x, -, rfl⟩ := hb
    exact Fin.val_eq_zero x.1

/-- A single chord on two circles gives the diagram `mixedChord` exactly when its two feet lie on
different circles. -/
theorem ofEndpoints_one_eq_mixedChord_iff (e : Fin 1 → Bool → Fin 2 × ℝ) :
    ofEndpoints e = mixedChord ↔ (e 0 false).1 ≠ (e 0 true).1 := by
  constructor
  · intro h hEq
    unfold ofEndpoints mixedChord at h
    obtain ⟨r, f, -, hf⟩ := (OnCircles.mk_eq_mk_iff _ _).1 h
    have hlen := congrArg List.length (hf (e 0 false).1)
    rw [endpointWords_one, List.length_map, List.length_rotate, List.length_replicate, if_pos rfl,
      if_pos hEq.symm] at hlen
    revert hlen
    generalize (e 0 false).1 = c
    fin_cases c <;> simp
  · intro h
    have hw : endpointWords e = ![[0], [0]] := by
      funext c
      rw [endpointWords_one]
      revert h
      generalize (e 0 false).1 = i
      generalize (e 0 true).1 = i'
      intro h
      fin_cases c <;> fin_cases i <;> fin_cases i' <;> simp at h ⊢
    unfold ofEndpoints mixedChord
    congr 1

/-- A sum over the pairings with one chord is a sum over the chords. -/
theorem finsum_mem_pairing_one {X : Type*} (S : Set X) (g : X → ℂ) :
    ∑ᶠ P ∈ {P : Fin 1 → X | P 0 ∈ S}, ∏ j, g (P j) = ∑ᶠ q ∈ S, g q := by
  apply finsum_mem_eq_of_bijOn (fun P : Fin 1 → X => P 0)
  · refine ⟨fun P hP => hP, ?_, ?_⟩
    · intro P _ P' _ h
      funext j
      rw [Subsingleton.elim j 0]
      exact h
    · intro q hq
      exact ⟨fun _ => q, hq, rfl⟩
  · intro P _
    exact Fin.prod_univ_one _

/-- The four chords between the two circles at a height `0 < t < 1`, indexed by the choice of
the rising (`true`) or the falling (`false`) point on each circle. -/
def hopfPair (t : ℝ) (x : Bool × Bool) : (Fin 2 × ℝ) × (Fin 2 × ℝ) :=
  ((0, bif x.1 then upFoot t else downFoot t),
    (1, bif x.2 then upFoot (t - 1) else downFoot (t - 1)))

theorem hopfPair_injective {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Function.Injective (hopfPair t) := by
  have hu := upFoot_ne_downFoot (t := t) (by linarith) h1
  have hu' := upFoot_ne_downFoot (t := t - 1) (by linarith) (by linarith)
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have hx : (bif x then upFoot t else downFoot t) = bif x' then upFoot t else downFoot t :=
    congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.1.2) h
  have hy : (bif y then upFoot (t - 1) else downFoot (t - 1)) =
      bif y' then upFoot (t - 1) else downFoot (t - 1) :=
    congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.2.2) h
  have ex : x = x' := by
    cases x <;> cases x' <;> simp at hx ⊢
    · exact hu hx.symm
    · exact hu hx
  have ey : y = y' := by
    cases y <;> cases y' <;> simp at hy ⊢
    · exact hu' hy.symm
    · exact hu' hy
  rw [ex, ey]

/-- The coefficient of the chord joining the two circles of the Hopf link, before the
normalisation, with a sign `σ` left free: for any predicates `R` (regular levels), `C` (chords at
a level) and any weight `w` of a chord that have the expected values on the Hopf link, up to the
factor `σ` on the chords from a rising to a falling point, the integral over the regular levels of
the sum of the weights of the chords joining the two circles is `-πi + σ πi`. The Kontsevich
integral has `σ = -1`; with `σ = 1`, the unsigned forms, the integral vanishes. -/
theorem hopf_pairing_integral_of_sign (σ : ℂ) (R : ℝ → Prop)
    (C : ℝ → (Fin 2 × ℝ) × (Fin 2 × ℝ) → Prop)
    (w : (Fin 2 × ℝ) × (Fin 2 × ℝ) → ℂ)
    (hR : ∀ t, R t ↔ (-1 < t ∧ t < 2) ∧ t ≠ 0 ∧ t ≠ 1)
    (hlt : ∀ t q, C t q → toLex q.1 < toLex q.2)
    (hC : ∀ t, R t → ∀ a b, C t ((0, a), (1, b)) ↔ (0 < t ∧ t < 1) ∧
      (a = upFoot t ∨ a = downFoot t) ∧ (b = upFoot (t - 1) ∨ b = downFoot (t - 1)))
    (hw1 : ∀ t, 0 < t → t < 1 → w ((0, upFoot t), (1, upFoot (t - 1))) = hopfForm (-1) t)
    (hw2 : ∀ t, 0 < t → t < 1 → w ((0, downFoot t), (1, downFoot (t - 1))) = hopfForm (-1) t)
    (hw3 : ∀ t, 0 < t → t < 1 → w ((0, upFoot t), (1, downFoot (t - 1))) = σ * hopfForm 1 t)
    (hw4 : ∀ t, 0 < t → t < 1 → w ((0, downFoot t), (1, upFoot (t - 1))) = σ * hopfForm 1 t) :
    ∫ τ in {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)},
      ∑ᶠ P ∈ {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) | (∀ j, C (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = mixedChord},
        ∏ j, w (P j) = -(Real.pi * Complex.I) + σ * (Real.pi * Complex.I) := by
  -- the sum over the chords at one level
  have key : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ P ∈ {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) | (∀ j, C (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = mixedChord},
        ∏ j, w (P j)) = ∑ᶠ q ∈ {q | C (τ 0) q ∧ q.1.1 ≠ q.2.1}, w q := by
    intro τ
    have hset : {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) | (∀ j, C (τ j) (P j)) ∧
        ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = mixedChord} =
        {P | P 0 ∈ {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C (τ 0) q ∧ q.1.1 ≠ q.2.1}} := by
      ext P
      simp only [Set.mem_ofPred_eq, ofEndpoints_one_eq_mixedChord_iff, Fin.forall_fin_one,
        cond_false, cond_true]
    rw [hset]
    exact finsum_mem_pairing_one _ w
  simp only [key]
  -- the domain of integration
  have hdom : {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {t | R t} := by
    ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Fin.forall_fin_one]
    exact ⟨fun h => h.2, fun h => ⟨Subsingleton.strictAnti τ, h⟩⟩
  rw [hdom]
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _)
    (fun t => ∑ᶠ q ∈ {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C t q ∧ q.1.1 ≠ q.2.1}, w q) {t | R t}
  rw [show (∫ τ in (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {t | R t},
      ∑ᶠ q ∈ {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C (τ 0) q ∧ q.1.1 ≠ q.2.1}, w q) = _ from hmp]
  -- the chords between the two circles at a regular level
  have hS : ∀ t, R t → ∀ q : (Fin 2 × ℝ) × (Fin 2 × ℝ), (C t q ∧ q.1.1 ≠ q.2.1) ↔
      (0 < t ∧ t < 1) ∧ q ∈ Set.range (hopfPair t) := by
    intro t ht q
    obtain ⟨⟨i, a⟩, ⟨i', b⟩⟩ := q
    constructor
    · rintro ⟨hq, hne⟩
      have hlt' := hlt t _ hq
      rw [Prod.Lex.toLex_lt_toLex] at hlt'
      simp only at hlt' hne
      have hii : i < i' := by
        rcases hlt' with h | h
        · exact h
        · exact absurd h.1 hne
      have hi : i = 0 := by
        fin_cases i
        · rfl
        · fin_cases i' <;> simp at hii
      have hi' : i' = 1 := by
        fin_cases i'
        · subst hi
          simp at hii
        · rfl
      subst hi hi'
      obtain ⟨h01, ha, hb⟩ := (hC t ht a b).1 hq
      refine ⟨h01, ?_⟩
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact ⟨(true, true), rfl⟩
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(false, true), rfl⟩
      · exact ⟨(false, false), rfl⟩
    · rintro ⟨h01, ⟨⟨x, y⟩, hxy⟩⟩
      have e1 : i = 0 := (congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.1.1) hxy).symm
      have e2 : i' = 1 := (congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.2.1) hxy).symm
      have e3 : a = bif x then upFoot t else downFoot t :=
        (congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.1.2) hxy).symm
      have e4 : b = bif y then upFoot (t - 1) else downFoot (t - 1) :=
        (congrArg (fun q : (Fin 2 × ℝ) × (Fin 2 × ℝ) => q.2.2) hxy).symm
      subst e1 e2
      refine ⟨(hC t ht a b).2 ⟨h01, ?_, ?_⟩, by simp⟩
      · cases x <;> simp [e3]
      · cases y <;> simp [e4]
  -- outside the band between the two circles there is no such chord
  have hzero : ∀ t ∈ {t | R t} \ Set.Ioo (0 : ℝ) 1,
      (∑ᶠ q ∈ {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C t q ∧ q.1.1 ≠ q.2.1}, w q) = 0 := by
    intro t ht
    have : {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C t q ∧ q.1.1 ≠ q.2.1} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hq
      exact ht.2 ((hS t ht.1 q).1 hq).1
    rw [this, finsum_mem_empty]
  -- inside the band the four chords add up to the integrand of `integral_hopf_of_sign`
  have hval : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑ᶠ q ∈ {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C t q ∧ q.1.1 ≠ q.2.1}, w q) =
        2 * hopfForm (-1) t + 2 * σ * hopfForm 1 t := by
    intro t ht
    have htR : R t := (hR t).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne', ht.2.ne⟩
    have : {q : (Fin 2 × ℝ) × (Fin 2 × ℝ) | C t q ∧ q.1.1 ≠ q.2.1} =
        Set.range (hopfPair t) := by
      ext q
      rw [Set.mem_ofPred_eq, hS t htR q]
      exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
    rw [this, finsum_mem_range (hopfPair_injective ht.1 ht.2), finsum_eq_sum_of_fintype,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hopfPair, cond_true, cond_false]
    rw [hw1 t ht.1 ht.2, hw2 t ht.1 ht.2, hw3 t ht.1 ht.2, hw4 t ht.1 ht.2]
    ring
  have hmeas : MeasurableSet {t | R t} := by
    have : {t | R t} = Set.Ioo (-1 : ℝ) 2 \ {0, 1} := by
      ext t
      simp only [Set.mem_ofPred_eq, hR t, Set.mem_sdiff, Set.mem_Ioo, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or]
    rw [this]
    exact measurableSet_Ioo.diff ((Set.finite_singleton (1 : ℝ)).insert 0).measurableSet
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t | R t} := fun t ht =>
    (hR t).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne', ht.2.ne⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas hsub hzero,
    setIntegral_congr_fun measurableSet_Ioo hval, integral_hopf_of_sign]

/-- The coefficient of the chord joining the two circles of the Hopf link, before the
normalisation: for any predicates `R` (regular levels), `C` (chords at a level) and any weight
`w` of a chord that have the expected values on the Hopf link, the integral over the regular
levels of the sum of the weights of the chords joining the two circles is `-2πi`. -/
theorem hopf_pairing_integral (R : ℝ → Prop) (C : ℝ → (Fin 2 × ℝ) × (Fin 2 × ℝ) → Prop)
    (w : (Fin 2 × ℝ) × (Fin 2 × ℝ) → ℂ)
    (hR : ∀ t, R t ↔ (-1 < t ∧ t < 2) ∧ t ≠ 0 ∧ t ≠ 1)
    (hlt : ∀ t q, C t q → toLex q.1 < toLex q.2)
    (hC : ∀ t, R t → ∀ a b, C t ((0, a), (1, b)) ↔ (0 < t ∧ t < 1) ∧
      (a = upFoot t ∨ a = downFoot t) ∧ (b = upFoot (t - 1) ∨ b = downFoot (t - 1)))
    (hw1 : ∀ t, 0 < t → t < 1 → w ((0, upFoot t), (1, upFoot (t - 1))) = hopfForm (-1) t)
    (hw2 : ∀ t, 0 < t → t < 1 → w ((0, downFoot t), (1, downFoot (t - 1))) = hopfForm (-1) t)
    (hw3 : ∀ t, 0 < t → t < 1 → w ((0, upFoot t), (1, downFoot (t - 1))) = -hopfForm 1 t)
    (hw4 : ∀ t, 0 < t → t < 1 → w ((0, downFoot t), (1, upFoot (t - 1))) = -hopfForm 1 t) :
    ∫ τ in {τ : Fin 1 → ℝ | StrictAnti τ ∧ ∀ j, R (τ j)},
      ∑ᶠ P ∈ {P : Fin 1 → (Fin 2 × ℝ) × (Fin 2 × ℝ) | (∀ j, C (τ j) (P j)) ∧
          ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = mixedChord},
        ∏ j, w (P j) = -(2 * Real.pi * Complex.I) := by
  rw [hopf_pairing_integral_of_sign (-1) R C w hR hlt hC hw1 hw2
    (fun t h0 h1 => by rw [hw3 t h0 h1, neg_one_mul])
    (fun t h0 h1 => by rw [hw4 t h0 h1, neg_one_mul])]
  ring

/-! ### The levels, the chords and the weights of the Hopf link, in coordinates -/

/-- The regular levels of the Hopf link: the heights strictly between its lowest point `-1` and
its highest point `2`, except the critical values `0` and `1`. -/
theorem hopf_regular_iff (t : ℝ) :
    ((∃ p q : Fin 2 × ℝ, morseHopf.height p.1 p.2 < t ∧ t < morseHopf.height q.1 q.2) ∧
      ∀ (i : Fin 2) (s : ℝ), morseHopf.height i s = t → deriv (morseHopf.height i) s ≠ 0) ↔
    (-1 < t ∧ t < 2) ∧ t ≠ 0 ∧ t ≠ 1 := by
  have hheight : ∀ (i : Fin 2) (s : ℝ), -1 ≤ morseHopf.height i s ∧ morseHopf.height i s ≤ 2 := by
    intro i s
    have h1 := Real.neg_one_le_sin s
    have h2 := Real.sin_le_one s
    fin_cases i
    · change -1 ≤ Real.sin s ∧ Real.sin s ≤ 2
      exact ⟨h1, by linarith⟩
    · change -1 ≤ 1 + Real.sin s ∧ 1 + Real.sin s ≤ 2
      exact ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨⟨p, q, hp, hq⟩, hcrit⟩
    refine ⟨⟨lt_of_le_of_lt (hheight p.1 p.2).1 hp, lt_of_lt_of_le hq (hheight q.1 q.2).2⟩, ?_, ?_⟩
    · rintro rfl
      apply hcrit 1 (3 * Real.pi / 2)
      · change 1 + Real.sin (3 * Real.pi / 2) = 0
        have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [e, Real.sin_add_pi, Real.sin_pi_div_two]
        ring
      · rw [deriv_height_morseHopf]
        have e : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [e, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    · rintro rfl
      apply hcrit 0 (Real.pi / 2)
      · change Real.sin (Real.pi / 2) = 1
        exact Real.sin_pi_div_two
      · rw [deriv_height_morseHopf, Real.cos_pi_div_two]
  · rintro ⟨⟨h1, h2⟩, h0, h1'⟩
    refine ⟨⟨(0, -(Real.pi / 2)), (1, Real.pi / 2), ?_, ?_⟩, ?_⟩
    · change Real.sin (-(Real.pi / 2)) < t
      rw [Real.sin_neg, Real.sin_pi_div_two]
      exact h1
    · change t < 1 + Real.sin (Real.pi / 2)
      rw [Real.sin_pi_div_two]
      linarith
    · intro i s hs hc
      rw [deriv_height_morseHopf] at hc
      have hsq := Real.sin_sq_add_cos_sq s
      rw [hc] at hsq
      have hsin : Real.sin s = 1 ∨ Real.sin s = -1 := by
        have : (Real.sin s - 1) * (Real.sin s + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 this with h | h
        · left
          linarith
        · right
          linarith
      fin_cases i
      · have hs' : Real.sin s = t := hs
        rcases hsin with h | h
        · exact h1' (by linarith)
        · linarith
      · have hs' : 1 + Real.sin s = t := hs
        rcases hsin with h | h
        · linarith
        · exact h0 (by linarith)

/-- The chords between the two circles at a regular level: there are four of them when the level
meets both circles, that is for `0 < t < 1`, and none otherwise. -/
theorem hopf_chord_iff {t : ℝ} (ht : (-1 < t ∧ t < 2) ∧ t ≠ 0 ∧ t ≠ 1) (a b : ℝ) :
    ((0 ≤ a ∧ a < 2 * Real.pi) ∧ (0 ≤ b ∧ b < 2 * Real.pi) ∧
      morseHopf.height 0 a = t ∧ morseHopf.height 1 b = t ∧
        toLex ((0 : Fin 2), a) < toLex ((1 : Fin 2), b)) ↔
    (0 < t ∧ t < 1) ∧ (a = upFoot t ∨ a = downFoot t) ∧
      (b = upFoot (t - 1) ∨ b = downFoot (t - 1)) := by
  constructor
  · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ha, hb, -⟩
    have ha' : Real.sin a = t := ha
    have hb' : Real.sin b = t - 1 := by
      have : 1 + Real.sin b = t := hb
      linarith
    refine ⟨⟨?_, ?_⟩, eq_upFoot_or_eq_downFoot ha0 ha1 ha', eq_upFoot_or_eq_downFoot hb0 hb1 hb'⟩
    · have := Real.neg_one_le_sin b
      exact lt_of_le_of_ne (by linarith) (Ne.symm ht.2.1)
    · have := Real.sin_le_one a
      exact lt_of_le_of_ne (by linarith) ht.2.2
  · rintro ⟨⟨h0, h1⟩, ha, hb⟩
    have hm1 : -1 < t := by linarith
    have hm2 : -1 < t - 1 := by linarith
    have hm3 : t - 1 < 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases ha with rfl | rfl
      · exact ⟨upFoot_nonneg hm1, upFoot_lt_two_pi h1⟩
      · exact ⟨(downFoot_pos h1).le, downFoot_lt_two_pi hm1⟩
    · rcases hb with rfl | rfl
      · exact ⟨upFoot_nonneg hm2, upFoot_lt_two_pi hm3⟩
      · exact ⟨(downFoot_pos hm3).le, downFoot_lt_two_pi hm2⟩
    · change Real.sin a = t
      rcases ha with rfl | rfl
      · exact sin_upFoot hm1.le h1.le
      · exact sin_downFoot hm1.le h1.le
    · change 1 + Real.sin b = t
      rcases hb with rfl | rfl
      · rw [sin_upFoot hm2.le hm3.le]
        ring
      · rw [sin_downFoot hm2.le hm3.le]
        ring
    · rw [Prod.Lex.toLex_lt_toLex]
      left
      exact Fin.zero_lt_one

/-- The weight of a chord in the integrand of the Kontsevich integral, spelled out in
coordinates: the product of the signs of its two feet (`-1` where the height decreases along the
link) and of the coefficient of `dt` in `d log (z - z')`. -/
def chordWeight {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) : ℂ :=
  (if deriv (L.height q.1.1) q.1.2 < 0 then -1 else 1) *
      (if deriv (L.height q.2.1) q.2.2 < 0 then -1 else 1) *
    ((deriv (fun s => (⟨L q.1.1 s 0, L q.1.1 s 1⟩ : ℂ)) q.1.2 / deriv (L.height q.1.1) q.1.2 -
        deriv (fun s => (⟨L q.2.1 s 0, L q.2.1 s 1⟩ : ℂ)) q.2.2 / deriv (L.height q.2.1) q.2.2) /
      ((⟨L q.1.1 q.1.2 0, L q.1.1 q.1.2 1⟩ : ℂ) - ⟨L q.2.1 q.2.2 0, L q.2.1 q.2.2 1⟩))

/-- The weight of a chord from the first to the second circle of the Hopf link. -/
theorem chordWeight_morseHopf (x y : ℝ) :
    chordWeight morseHopf ((0, x), (1, y)) =
      (if Real.cos x < 0 then -1 else 1) * (if Real.cos y < 0 then -1 else 1) *
        ((((-Real.sin x / Real.cos x : ℝ) : ℂ) -
            ((-Real.sin y / Real.cos y : ℝ) : ℂ) * Complex.I) /
          ((Real.cos x : ℂ) - (Real.cos y : ℂ) * Complex.I)) := by
  unfold chordWeight
  simp only
  rw [deriv_height_morseHopf, deriv_height_morseHopf]
  have d0 : deriv (fun s => (⟨morseHopf 0 s 0, morseHopf 0 s 1⟩ : ℂ)) x =
      ((-Real.sin x : ℝ) : ℂ) := by
    have h := hasDerivAt_complex_mk (Real.hasDerivAt_cos x) (hasDerivAt_const x (0 : ℝ))
    exact h.deriv
  have hI : ∀ r : ℝ, (⟨0, r⟩ : ℂ) = (r : ℂ) * Complex.I := by
    intro r
    apply Complex.ext <;> simp
  have d1 : deriv (fun s => (⟨morseHopf 1 s 0, morseHopf 1 s 1⟩ : ℂ)) y =
      ((-Real.sin y : ℝ) : ℂ) * Complex.I := by
    have h := hasDerivAt_complex_mk (hasDerivAt_const y (0 : ℝ)) (Real.hasDerivAt_cos y)
    exact h.deriv.trans (hI _)
  have z0 : (⟨morseHopf 0 x 0, morseHopf 0 x 1⟩ : ℂ) = (Real.cos x : ℂ) := rfl
  have z1 : (⟨morseHopf 1 y 0, morseHopf 1 y 1⟩ : ℂ) = (Real.cos y : ℂ) * Complex.I :=
    hI _
  rw [d0, d1, z0, z1]
  push_cast
  ring

theorem hopf_den_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact ha this

/-- The weight of a chord between the two circles in terms of the signs `σ`, `σ'` of the cosine
at its two feet. -/
theorem hopf_weight_aux {a b A B σ σ' : ℝ} (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hσ' : σ' = 1 ∨ σ' = -1) :
    (((σ * A : ℝ) : ℂ) - ((σ' * B : ℝ) : ℂ) * Complex.I) /
        (((σ * a : ℝ) : ℂ) - ((σ' * b : ℝ) : ℂ) * Complex.I) =
      ((A : ℂ) + ((-(σ * σ') * B : ℝ) : ℂ) * Complex.I) /
        ((a : ℂ) + ((-(σ * σ') * b : ℝ) : ℂ) * Complex.I) := by
  have h2 := hopf_den_ne_zero ha (-(σ * σ') * b)
  have h1 : ((σ * a : ℝ) : ℂ) - ((σ' * b : ℝ) : ℂ) * Complex.I ≠ 0 := by
    have hσa : σ * a ≠ 0 := by
      rcases hσ with rfl | rfl <;> simpa using ha
    have := hopf_den_ne_zero hσa (-(σ' * b))
    intro h
    apply this
    rw [← h]
    push_cast
    ring
  rw [div_eq_div_iff h1 h2]
  rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> push_cast <;> ring

theorem chordWeight_morseHopf_up_up {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    chordWeight morseHopf ((0, upFoot t), (1, upFoot (t - 1))) = hopfForm (-1) t := by
  have ha := halfChord_pos (t := t) (by linarith) h1
  have hb := halfChord_pos (t := t - 1) (by linarith) (by linarith)
  rw [chordWeight_morseHopf, cos_upFoot, cos_upFoot, sin_upFoot (by linarith) h1.le,
    sin_upFoot (by linarith) (by linarith), if_neg (not_lt.2 ha.le), if_neg (not_lt.2 hb.le)]
  have h := hopf_weight_aux (a := halfChord t) (b := halfChord (t - 1)) (A := -t / halfChord t)
    (B := -(t - 1) / halfChord (t - 1)) (σ := 1) (σ' := 1) ha.ne' (Or.inl rfl) (Or.inl rfl)
  unfold hopfForm hopfChord
  simp only [one_mul, mul_one] at h ⊢
  exact h

theorem chordWeight_morseHopf_down_down {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    chordWeight morseHopf ((0, downFoot t), (1, downFoot (t - 1))) = hopfForm (-1) t := by
  have ha := halfChord_pos (t := t) (by linarith) h1
  have hb := halfChord_pos (t := t - 1) (by linarith) (by linarith)
  rw [chordWeight_morseHopf, cos_downFoot, cos_downFoot, sin_downFoot (by linarith) h1.le,
    sin_downFoot (by linarith) (by linarith), if_pos (neg_lt_zero.2 ha),
    if_pos (neg_lt_zero.2 hb)]
  have h := hopf_weight_aux (a := halfChord t) (b := halfChord (t - 1)) (A := -t / halfChord t)
    (B := -(t - 1) / halfChord (t - 1)) (σ := -1) (σ' := -1) ha.ne' (Or.inr rfl) (Or.inr rfl)
  unfold hopfForm hopfChord
  have e1 : -t / -halfChord t = -1 * (-t / halfChord t) := by
    rw [div_neg]
    ring
  have e2 : -(t - 1) / -halfChord (t - 1) = -1 * (-(t - 1) / halfChord (t - 1)) := by
    rw [div_neg]
    ring
  have e3 : -halfChord t = -1 * halfChord t := by ring
  have e4 : -halfChord (t - 1) = -1 * halfChord (t - 1) := by ring
  rw [e1, e2, e3, e4, h]
  norm_num

theorem chordWeight_morseHopf_up_down {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    chordWeight morseHopf ((0, upFoot t), (1, downFoot (t - 1))) = -hopfForm 1 t := by
  have ha := halfChord_pos (t := t) (by linarith) h1
  have hb := halfChord_pos (t := t - 1) (by linarith) (by linarith)
  rw [chordWeight_morseHopf, cos_upFoot, cos_downFoot, sin_upFoot (by linarith) h1.le,
    sin_downFoot (by linarith) (by linarith), if_neg (not_lt.2 ha.le),
    if_pos (neg_lt_zero.2 hb)]
  have h := hopf_weight_aux (a := halfChord t) (b := halfChord (t - 1)) (A := -t / halfChord t)
    (B := -(t - 1) / halfChord (t - 1)) (σ := 1) (σ' := -1) ha.ne' (Or.inl rfl) (Or.inr rfl)
  unfold hopfForm hopfChord
  have e2 : -(t - 1) / -halfChord (t - 1) = -1 * (-(t - 1) / halfChord (t - 1)) := by
    rw [div_neg]
    ring
  have e4 : -halfChord (t - 1) = -1 * halfChord (t - 1) := by ring
  rw [e2, e4]
  simp only [one_mul] at h
  rw [h]
  norm_num

theorem chordWeight_morseHopf_down_up {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    chordWeight morseHopf ((0, downFoot t), (1, upFoot (t - 1))) = -hopfForm 1 t := by
  have ha := halfChord_pos (t := t) (by linarith) h1
  have hb := halfChord_pos (t := t - 1) (by linarith) (by linarith)
  rw [chordWeight_morseHopf, cos_downFoot, cos_upFoot, sin_downFoot (by linarith) h1.le,
    sin_upFoot (by linarith) (by linarith), if_pos (neg_lt_zero.2 ha),
    if_neg (not_lt.2 hb.le)]
  have h := hopf_weight_aux (a := halfChord t) (b := halfChord (t - 1)) (A := -t / halfChord t)
    (B := -(t - 1) / halfChord (t - 1)) (σ := -1) (σ' := 1) ha.ne' (Or.inr rfl) (Or.inl rfl)
  unfold hopfForm hopfChord
  have e1 : -t / -halfChord t = -1 * (-t / halfChord t) := by
    rw [div_neg]
    ring
  have e3 : -halfChord t = -1 * halfChord t := by ring
  rw [e1, e3]
  simp only [one_mul] at h
  rw [h]
  norm_num

end Kontsevich

end
