/-
Without branching a limit height of twisted curves carries the chords of one level or a join.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.JoinedChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.MergedChords

/-!
# Unbranched limit heights

Where late twisted curves are unbranched near `1 + i t` and one of their levels tends to `t`, the
limit carries there the chords of that level; where two levels do, it carries their join, and no
chord is lost.

## Main results

* `BorderedFloer.Isotopy.East.chords_eq_of_single`.
* `BorderedFloer.Isotopy.East.chords_eq_join_of_pair`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {X₀ : Type} [TopologicalSpace X₀]
  [ChartedSpace (EuclideanHalfSpace 2) X₀] {x₀ y₀ : H.Generator}
  {ρs₀ : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm₀ Pp₀ E₀ : Set X₀} {u₀ : X₀ → H.Surface}
  {v₀ : X₀ → ℂ} {X : ℕ → Type} [∀ n, TopologicalSpace (X n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (X n)] {x y : ℕ → H.Generator}
  {ρs : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : ∀ n, Set (X n)}
  {u : ∀ n, X n → H.Surface} {v : ∀ n, X n → ℂ} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {V : Set H.Surface}

/-- **One level.**  The chords are those of the level. -/
theorem chords_eq_of_single (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsTwistedCurve H.1 J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H.1 (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H.1 Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hfull : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus)
    {s : ℕ → ℝ} (hst : Tendsto s atTop (𝓝 t))
    (hnear : ∀ n, ∀ q ∈ E n, |(v n q).im - t| < R → (v n q).im = s n)
    {D D₀ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : ∀ n d, d ∈ D ↔ ∃ q ∈ E n, v n q = 1 + s n * Complex.I ∧ H.HasChord (u n) q d)
    (hD₀ : ∀ d, d ∈ D₀ ↔ ∃ q ∈ E₀, v₀ q = 1 + t * Complex.I ∧ H.HasChord u₀ q d) : D₀ = D := by
  obtain ⟨ψ, m, c, lev, -, hlev, hlate, -, -, -, hlim, -⟩ :=
    exists_merged_chords h hJ hV hpV hc hT h₀ hwW hW hR0 hR hfull (K := 1)
      (s := fun n _ => s n) (fun n a b hab => absurd hab (by omega)) (fun _ => hst)
      fun n q hq hqt => ⟨0, hnear n q hq hqt⟩
  have hone : ∀ i (j j' : Fin (m i)), j = j' := fun i j j' =>
    (hlev i).injective (Subsingleton.elim _ _)
  ext d
  rw [hD₀ d, hlim d, hD (ψ 0) d, hlate 0 0 d]
  constructor
  · rintro ⟨i, hm, rfl⟩
    refine ⟨i, ⟨0, hm⟩, Subsingleton.elim _ _, ?_⟩
    rw [hone i ⟨m i - 1, by omega⟩ ⟨0, hm⟩]
  · rintro ⟨i, j, -, rfl⟩
    refine ⟨i, (Nat.zero_le _).trans_lt j.2, ?_⟩
    rw [hone i ⟨0, _⟩ j, hone i ⟨m i - 1, _⟩ j]

/-- **Two levels.**  The chords are the join, and none is lost. -/
theorem chords_eq_join_of_pair (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V)
    (hc : ∀ n, IsTwistedCurve H.1 J (x n) (y n) (ρs n) (Pm n) (Pp n) (E n) (u n) (v n))
    (hT : ∀ n, IsTautological H.1 (Pm n) (Pp n) (u n) (v n) (w n))
    (h₀ : IsSimpleCurve H J x₀ y₀ ρs₀ Pm₀ Pp₀ E₀ u₀ v₀)
    (hwW : IsTautological H.1 Pm₀ Pp₀ u₀ v₀ wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W p)
    {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    (hfull : ∀ n, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {q | q ∉ Pm n ∪ Pp n ∧ v n q = eastPoint t ζ}.ncard = H.genus)
    {s s' : ℕ → ℝ} (hlt : ∀ n, s n < s' n) (hst : Tendsto s atTop (𝓝 t))
    (hst' : Tendsto s' atTop (𝓝 t))
    (hnear : ∀ n, ∀ q ∈ E n, |(v n q).im - t| < R → (v n q).im = s n ∨ (v n q).im = s' n)
    {D D' D₀ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hD : ∀ n d, d ∈ D ↔ ∃ q ∈ E n, v n q = 1 + s n * Complex.I ∧ H.HasChord (u n) q d)
    (hD' : ∀ n d, d ∈ D' ↔ ∃ q ∈ E n, v n q = 1 + s' n * Complex.I ∧ H.HasChord (u n) q d)
    (hD₀ : ∀ d, d ∈ D₀ ↔ ∃ q ∈ E₀, v₀ q = 1 + t * Complex.I ∧ H.HasChord u₀ q d) :
    D₀ = joinChordSets D D' ∧
      (joinChordSets D D').card + (composablePairs D D').card = D.card + D'.card := by
  classical
  obtain ⟨ψ, m, c, lev, -, hlev, hlate, hdist, hlink, hsame, hlim, hmerged⟩ :=
    exists_merged_chords h hJ hV hpV hc hT h₀ hwW hW hR0 hR hfull (K := 2)
      (s := fun n => ![s n, s' n]) (fun n => Fin.strictMono_iff_lt_succ.2 fun i => by
        fin_cases i; exact hlt n)
      (fun l => by fin_cases l <;> assumption)
      fun n q hq hqt => (hnear n q hq hqt).elim (fun e => ⟨0, e⟩) fun e => ⟨1, e⟩
  set a : Fin H.genus → Option (Fin (4 * k) × Fin (4 * k)) := fun i =>
    if hh : ∃ j, lev i j = 0 then some (c i hh.choose) else none
  set b : Fin H.genus → Option (Fin (4 * k) × Fin (4 * k)) := fun i =>
    if hh : ∃ j, lev i j = 1 then some (c i hh.choose) else none
  have ha : ∀ i d, a i = some d ↔ ∃ j, lev i j = 0 ∧ c i j = d := fun i d => by
    simp only [a]
    split_ifs with hh
    · refine ⟨fun e => ⟨_, hh.choose_spec, Option.some_inj.1 e⟩, fun ⟨j, hj, e⟩ => ?_⟩
      rw [(hlev i).injective (hh.choose_spec.trans hj.symm), e]
    · exact ⟨fun e => e.elim, fun ⟨j, hj, _⟩ => absurd ⟨j, hj⟩ hh⟩
  have hb : ∀ i d, b i = some d ↔ ∃ j, lev i j = 1 ∧ c i j = d := fun i d => by
    simp only [b]
    split_ifs with hh
    · refine ⟨fun e => ⟨_, hh.choose_spec, Option.some_inj.1 e⟩, fun ⟨j, hj, e⟩ => ?_⟩
      rw [(hlev i).injective (hh.choose_spec.trans hj.symm), e]
    · exact ⟨fun e => e.elim, fun ⟨j, hj, _⟩ => absurd ⟨j, hj⟩ hh⟩
  have hρ : ∀ d, d ∈ D ↔ ∃ i, a i = some d := fun d =>
    (hD (ψ 0) d).trans ((hlate 0 0 d).trans (exists_congr fun i => (ha i d).symm))
  have hσ : ∀ d, d ∈ D' ↔ ∃ i, b i = some d := fun d =>
    (hD' (ψ 0) d).trans ((hlate 0 1 d).trans (exists_congr fun i => (hb i d).symm))
  have ha' : ∀ i i' d, a i = some d → a i' = some d → i = i' := fun i i' d e e' => by
    obtain ⟨j, hj, rfl⟩ := (ha i _).1 e
    obtain ⟨j', hj', e''⟩ := (ha i' _).1 e'
    exact hdist i i' j j' (hj.trans hj'.symm) e''.symm
  have hb' : ∀ i i' d, b i = some d → b i' = some d → i = i' := fun i i' d e e' => by
    obtain ⟨j, hj, rfl⟩ := (hb i _).1 e
    obtain ⟨j', hj', e''⟩ := (hb i' _).1 e'
    exact hdist i i' j j' (hj.trans hj'.symm) e''.symm
  have hm2 : ∀ i, m i ≤ 2 := fun i => by
    simpa using Fintype.card_le_of_injective _ (hlev i).injective
  have hpos : ∀ i (j j' : Fin (m i)), lev i j = 0 → lev i j' = 1 →
      (j : ℕ) + 1 = j' := fun i j j' h0 h1 => by
    have := (hlev i).lt_iff_lt.1 (show lev i j < lev i j' by rw [h0, h1]; decide)
    have := j'.2
    have := hm2 i
    rw [Fin.lt_def] at *
    omega
  have hsame' : ∀ i e e', a i = some e → b i = some e' → e.2 = e'.1 := fun i e e' h1 h2 => by
    obtain ⟨j, hj, rfl⟩ := (ha i _).1 h1
    obtain ⟨j', hj', rfl⟩ := (hb i _).1 h2
    exact hlink i j j' (hpos i j j' hj hj')
  have hcomp : ∀ i i' e e', a i = some e → b i' = some e' → e.2 = e'.1 → i = i' :=
    fun i i' e e' h1 h2 he => by
      obtain ⟨j, hj, rfl⟩ := (ha i _).1 h1
      obtain ⟨j', hj', rfl⟩ := (hb i' _).1 h2
      exact hsame i i' j j' (by rw [hj, hj']; rfl) he
  have hmc : ∀ i d, mergedChord a b i = some d ↔
      ∃ hm : 0 < m i, d = ((c i ⟨0, hm⟩).1, (c i ⟨m i - 1, by omega⟩).2) := by
    intro i d
    have hnone : ∀ {l}, (∀ j, lev i j ≠ l) → (l = 0 → a i = none) ∧ (l = 1 → b i = none) := by
      intro l hl
      constructor <;> rintro rfl <;> refine Option.eq_none_iff_forall_ne_some.2 fun d' e => ?_
      · obtain ⟨j, hj, -⟩ := (ha i d').1 e; exact hl j hj
      · obtain ⟨j, hj, -⟩ := (hb i d').1 e; exact hl j hj
    rcases Nat.lt_or_ge (m i) 1 with h0 | h0
    · have hno : ∀ l, ∀ j : Fin (m i), lev i j ≠ l := fun l j => absurd j.2 (by omega)
      simp only [mergedChord, (hnone (hno 0)).1 rfl, (hnone (hno 1)).2 rfl]
      exact ⟨fun e => (Option.some_ne_none _ e.symm).elim, fun ⟨hm, _⟩ => absurd hm (by omega)⟩
    rcases Nat.lt_or_ge (m i) 2 with h1 | h1
    · have hone : ∀ j j' : Fin (m i), j = j' := fun j j' => Fin.ext (by omega)
      set j₀ : Fin (m i) := ⟨0, h0⟩
      rcases (show lev i j₀ = 0 ∨ lev i j₀ = 1 by generalize lev i j₀ = l; fin_cases l <;> simp)
        with e | e
      · simp only [mergedChord, (ha i (c i j₀)).2 ⟨j₀, e, rfl⟩,
          (hnone (l := 1) fun j => by rw [hone j j₀, e]; decide).2 rfl,
          hone ⟨m i - 1, _⟩ j₀]
        exact ⟨fun e' => ⟨h0, (Option.some_inj.1 e').symm⟩, fun ⟨_, e'⟩ => by rw [e']; rfl⟩
      · simp only [mergedChord, (hb i (c i j₀)).2 ⟨j₀, e, rfl⟩,
          (hnone (l := 0) fun j => by rw [hone j j₀, e]; decide).1 rfl,
          hone ⟨m i - 1, _⟩ j₀]
        exact ⟨fun e' => ⟨h0, (Option.some_inj.1 e').symm⟩, fun ⟨_, e'⟩ => by rw [e']; rfl⟩
    · set j₀ : Fin (m i) := ⟨0, by omega⟩
      set j₁ : Fin (m i) := ⟨m i - 1, by omega⟩
      have hl := hlev i (show j₀ < j₁ by rw [Fin.lt_def]; show 0 < m i - 1; omega)
      have e0 : lev i j₀ = 0 ∧ lev i j₁ = 1 := by
        rw [Fin.lt_def] at hl
        constructor <;> refine Fin.ext ?_ <;> simp only [Fin.val_zero, Fin.val_one] <;> omega
      simp only [mergedChord, (ha i (c i j₀)).2 ⟨j₀, e0.1, rfl⟩,
        (hb i (c i j₁)).2 ⟨j₁, e0.2, rfl⟩]
      exact ⟨fun e' => ⟨by omega, (Option.some_inj.1 e').symm⟩, fun ⟨_, e'⟩ => by rw [e']; rfl⟩
  refine ⟨Finset.ext fun d => ?_,
    card_joinChordSets hρ hσ ha' hb' hsame' hcomp fun i i' f e e' => ?_⟩
  · rw [mem_joinChordSets_iff hρ hσ ha' hb' hsame' hcomp, hD₀, hlim]
    exact exists_congr fun i => (hmc i d).symm
  · obtain ⟨hm, e1⟩ := (hmc i f).1 e
    obtain ⟨hm', e2⟩ := (hmc i' f).1 e'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (e1.symm.trans e2)
    exact hmerged i i' hm hm' h1 h2

end BorderedFloer.Isotopy.East

end
