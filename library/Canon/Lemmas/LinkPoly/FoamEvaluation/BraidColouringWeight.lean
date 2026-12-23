/-
Transfer weights between coloured resolutions of braid closures as products over pairs of pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelData
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColouringEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylSigns

/-!
# Gauged weights

The gauge of a coloured resolution is that of its level data times the signs of the gauges of its
events.  Between two coloured resolutions the transfer weight times the gauge below is the gauge
above times a product over the pairs of pigments, which is read off from the changes of the
surfaces and from the parities of the circles.

* `GlFoam.BraidDrawing.colouringGauge`, `colouringGauge_ne_zero_iff`.
* `GlFoam.BraidDrawing.isEventLevel_bottom`, `isEventLevel_top`: the events at the two planes.
* `GlFoam.BraidDrawing.transferWeight_mul_colouringGauge`: the weight.
* `GlFoam.Vinyl.prod_pairFactor_sub`, `prod_pairFactor_inv_sub`, `prod_pairFactor_eq_one`: the
  products for the pieces at one letter.
-/

namespace GlFoam

namespace Vinyl

variable {N k : ℕ}

/-- A change of one letter with the parity of its pair and exponent `-1` multiplies by the
difference of the variables of its two pigments. -/
theorem prod_pairFactor_sub {a : ℕ} (ha : a + 1 < k) {y : Fin k → Fin N}
    (hne : y ⟨a, by omega⟩ ≠ y ⟨a + 1, ha⟩) {δ d : Fin N → Fin N → ℤ}
    (hδ : ∀ i j, i < j → δ i j = if IsPositiveAt i j a y then 1 else 0)
    (hd : ∀ i j, i < j →
      d i j = -if IsPositiveAt i j a y ∨ IsPositiveAt j i a y then 1 else 0) :
    ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 =
      algebraMap (MvPolynomial (Fin N) ℤ) _
        (MvPolynomial.X (y ⟨a, by omega⟩) - MvPolynomial.X (y ⟨a + 1, ha⟩)) := by
  have hpos : ∀ i j, IsPositiveAt i j a y ↔ y ⟨a, by omega⟩ = j ∧ y ⟨a + 1, ha⟩ = i :=
    fun i j => ⟨fun ⟨_, h⟩ => h, fun h => ⟨ha, h⟩⟩
  have hlt : min (y ⟨a, by omega⟩) (y ⟨a + 1, ha⟩) < max (y ⟨a, by omega⟩) (y ⟨a + 1, ha⟩) :=
    min_lt_max.2 hne
  rw [prod_pairFactor_eq hne, ← pairFactor_eq_sub hne]
  · rw [hδ _ _ hlt, hd _ _ hlt]
    simp only [hpos]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, hne, h.not_gt]
    · simp [min_eq_right h.le, max_eq_left h.le, h]
  · intro i j hij hne'
    rw [hδ i j hij, hd i j hij]
    simp only [hpos]
    refine ⟨if_neg fun h => hne' ?_, neg_eq_zero.2 (if_neg fun h => hne' ?_)⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨(min_eq_right hij.le).symm, (max_eq_left hij.le).symm⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(min_eq_right hij.le).symm, (max_eq_left hij.le).symm⟩
      · exact ⟨(min_eq_left hij.le).symm, (max_eq_right hij.le).symm⟩

/-- With exponent `1` it divides by the difference. -/
theorem prod_pairFactor_inv_sub {a : ℕ} (ha : a + 1 < k) {y : Fin k → Fin N}
    (hne : y ⟨a, by omega⟩ ≠ y ⟨a + 1, ha⟩) {δ d : Fin N → Fin N → ℤ}
    (hδ : ∀ i j, i < j → δ i j = if IsPositiveAt i j a y then 1 else 0)
    (hd : ∀ i j, i < j →
      d i j = if IsPositiveAt i j a y ∨ IsPositiveAt j i a y then 1 else 0) :
    ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 =
      (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        (MvPolynomial.X (y ⟨a, by omega⟩) - MvPolynomial.X (y ⟨a + 1, ha⟩)))⁻¹ := by
  rw [← prod_pairFactor_sub ha hne (δ := fun i j => δ i j) (d := fun i j => -d i j) hδ
    fun i j h => by simp [hd i j h], ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [pairFactor, pairFactor, inv_div, zpow_neg]
  rcases Int.even_or_odd (δ p.1 p.2) with h | h <;>
    simp [h.neg_one_zpow, div_eq_mul_inv, mul_comm]

/-- Even parities and unchanged surfaces give one. -/
theorem prod_pairFactor_eq_one {δ d : Fin N → Fin N → ℤ}
    (hδ : ∀ i j, i < j → Even (δ i j)) (hd : ∀ i j, i < j → d i j = 0) :
    ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 = 1 :=
  Finset.prod_eq_one fun p hp => by
    have h := (Finset.mem_filter.1 hp).2
    rw [pairFactor, (hδ _ _ h).neg_one_zpow, hd _ _ h, zpow_zero, div_one]

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w w' : List (Fin (m - 1) × Bool)} {N : ℕ} {r : (diagram w).State}
  {r' : (diagram w').State}

/-- The gauge of a coloured resolution. -/
noncomputable def colouringGauge (a : LevelColouring w N r) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  SlabFoam.levelGauge (levelData a) (levelColouringEquiv w N r a).1 *
    gaugeSign fun i j => choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)

/-- It vanishes only where the gauge of the level data does. -/
theorem colouringGauge_ne_zero_iff {a : LevelColouring w N r} :
    colouringGauge a ≠ 0 ↔
      SlabFoam.levelGauge (levelData a) (levelColouringEquiv w N r a).1 ≠ 0 := by
  simp [colouringGauge, gaugeSign, zpow_ne_zero]

variable {W : SlabFoam ((diagram w).resolution r) ((diagram w').resolution r')}
  {y : Colouring N W.toFoam} {a : LevelColouring w N r} {b : LevelColouring w' N r'} {i j : Fin N}

/-- The events at the lower plane. -/
theorem isEventLevel_bottom (hb : W.bottomPigments y = (levelColouringEquiv w N r a).1)
    (hij : i ≠ j) : IsEventLevel (colouringPoints w N r a i j)
      (y.startsAt i j 0) (y.endsAt i j 0) := by
  obtain ⟨e₀, e₁⟩ := W.startsAt_endsAt_bottom y (i := i) (j := j)
  rw [e₀, e₁, hb]
  exact isEventLevel_colouringPoints hij

/-- The events at the upper plane. -/
theorem isEventLevel_top (ht : W.topPigments y = (levelColouringEquiv w' N r' b).1)
    (hij : i ≠ j) : IsEventLevel (colouringPoints w' N r' b i j)
      (y.endsAt i j 1) (y.startsAt i j 1) := by
  obtain ⟨e₀, e₁⟩ := W.endsAt_startsAt_top y (i := i) (j := j)
  rw [e₀, e₁, ht]
  exact isEventLevel_colouringPoints hij

/-- **Gauged transfer weights.** -/
theorem transferWeight_mul_colouringGauge
    (hb : W.bottomPigments y = (levelColouringEquiv w N r a).1)
    (ht : W.topPigments y = (levelColouringEquiv w' N r' b).1)
    (hfb : FoamBetween.IsFillable (levelColouringEquiv w N r a).1)
    (hft : FoamBetween.IsFillable (levelColouringEquiv w' N r' b).1)
    {δ d : Fin N → Fin N → ℤ}
    (hmono : ∀ i, (eulerChar W.vertex (y.monochrome i) + (levelData b).mono i -
      (levelData a).mono i) / 2 = 0)
    (hbi : ∀ i j, i < j → (eulerChar W.vertex (y.bichrome i j) + (levelData b).bi i j -
      (levelData a).bi i j) / 2 = d i j)
    (hsign : ∀ i j, i < j → Even ((y.openCircleCount i j (levelRefs w N r a i j)
        (levelRefs w' N r' b i j) : ℤ) + (levelRefs w N r a i j).card +
      (choiceGauge i j (labelledWord w' r') (b.1 0) (choicesOf (wide w' r') b.1) -
        choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1)) + δ i j)) :
    SlabFoam.transferWeight W y * colouringGauge a =
      colouringGauge b * ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2 := by
  have h₁ := transferWeight_mul_levelGauge W y a b hb ht hfb hft
  have h₂ := y.openWeight_mul_gaugeSign (L₀ := levelData a) (L₁ := levelData b)
    (g₀ := fun i j => choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1))
    (g₁ := fun i j => choiceGauge i j (labelledWord w' r') (b.1 0) (choicesOf (wide w' r') b.1))
    (δ := δ) (d := d) hmono hbi hsign
  set P := ∏ p ∈ pigmentPairs N, pairFactor (δ p.1 p.2) (d p.1 p.2) p.1 p.2
  have hsq : ∀ g : Fin N → Fin N → ℤ, gaugeSign g * gaugeSign g = 1 := fun g => by
    rw [gaugeSign, ← zpow_add₀ (neg_ne_zero.2 one_ne_zero)]
    exact (Even.add_self _).neg_one_zpow
  set s₀ := gaugeSign fun i j =>
    choiceGauge i j (labelledWord w r) (a.1 0) (choicesOf (wide w r) a.1) with hs₀
  set s₁ := gaugeSign fun i j =>
    choiceGauge i j (labelledWord w' r') (b.1 0) (choicesOf (wide w' r') b.1) with hs₁
  simp only [colouringGauge, ← hs₀, ← hs₁]
  calc _ = SlabFoam.transferWeight W y *
        SlabFoam.levelGauge (levelData a) (levelColouringEquiv w N r a).1 * s₀ := by ring
    _ = SlabFoam.levelGauge (levelData b) (levelColouringEquiv w' N r' b).1 *
        (y.openWeight (levelData a) (levelData b) * s₁) * (s₁ * s₀) := by
      rw [h₁, show ∀ L o : FractionRing (MvPolynomial (Fin N) ℤ),
        L * (o * s₁) * (s₁ * s₀) = L * o * s₀ * (s₁ * s₁) from fun L o => by ring]
      rw [hs₁, hsq, mul_one]
    _ = _ := by
      rw [h₂, show ∀ L : FractionRing (MvPolynomial (Fin N) ℤ),
        L * (s₀ * P) * (s₁ * s₀) = L * s₁ * P * (s₀ * s₀) from fun L => by ring, hs₀, hsq, mul_one]

end BraidDrawing

end GlFoam
