/-
Lemmas only: outer generators of inner pairs across small waves in bands.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Proofs.OuterSmallMoves
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Proofs.BandClasses

/-!
# Outer generators across small waves

Inner pairs with one family fixed and the other a small wave in one set of bands are realised
together.  A translate of the cores, and a finger at a tangency, keep the outer generators along
short translations of the crossings.  The same holds with the two families of each pair
interchanged, since reversal carries realisations and classes.

## Main results

* `FarFloer.Sutured.Nodes.exists_realised_iff_bandCurve`: small waves are realised together.
* `FarFloer.Sutured.Nodes.exists_nhds_pairOuter_translate`: a translate of the cores.
* `FarFloer.Sutured.Nodes.exists_delta_pairOuter_finger`: a finger at a tangency.
* The same names with `_swap`: the interchanged pairs.
-/

noncomputable section

open Set Filter Function HeegaardFloer
open FloerAnalysis.Isotopy (IsBandFamily bandCurve)
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram)
open FarFloer.Signs (IsBandShift IsTangencyAt IsTranslateBy)
open scoped Manifold ContDiff Topology

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {S : DecomposingSurface γ} {K' : Set C.Closed}
  {a : Fin D.size → Circle → C.Closed} {G : Fin D.size → ℝ × ℝ → C.Closed}

/-- A norm below `1 / 4` makes a wave small. -/
theorem abs_add_abs_lt {v : ℝ × ℝ} (h : ‖v‖ < 1 / 4) : |v.1| + |v.2| < 1 / 2 := by
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith [h.1, h.2]

/-- **Small waves are realised together.** -/
theorem exists_realised_iff_bandCurve (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K') :
    ∃ ε > (0 : ℝ), ∀ v v' : ℝ × ℝ, ‖v‖ < ε → ‖v'‖ < ε →
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v) →
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G v') →
      ((∃ E, IsRealisedBy (C := C) (hs := hs) (a, bandCurve G v) E) ↔
        ∃ E, IsRealisedBy (C := C) (hs := hs) (a, bandCurve G v') E) :=
  ⟨1 / 4, by norm_num, fun _ _ hv hv' hp hp' =>
    ⟨fun ⟨_, hE⟩ => exists_isRealisedBy_bandCurve hG hK (abs_add_abs_lt hv) (abs_add_abs_lt hv')
        hp' hE,
      fun ⟨_, hE⟩ => exists_isRealisedBy_bandCurve hG hK (abs_add_abs_lt hv') (abs_add_abs_lt hv)
        hp hE⟩⟩

/-- **Small waves are realised together**, as first families. -/
theorem exists_realised_iff_bandCurve_swap (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K') :
    ∃ ε > (0 : ℝ), ∀ v v' : ℝ × ℝ, ‖v‖ < ε → ‖v'‖ < ε →
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v, a) →
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G v', a) →
      ((∃ E, IsRealisedBy (C := C) (hs := hs) (bandCurve G v, a) E) ↔
        ∃ E, IsRealisedBy (C := C) (hs := hs) (bandCurve G v', a) E) := by
  have hγ := γ.isReversal_reversed
  obtain ⟨ε, hε, h⟩ := exists_realised_iff_bandCurve (C := reversedCapping C hγ) (hs := hs)
    (a := a) hG hK
  refine ⟨ε, hε, fun v v' hv hv' hp hp' => ?_⟩
  have h' := h v v' hv hv' (hp.reversed hγ) (hp'.reversed hγ)
  exact ⟨fun ⟨E, hE⟩ => (h'.1 ⟨_, hE.reversed hγ⟩).elim fun F hF => ⟨_, hF.of_reversed hγ⟩,
    fun ⟨E, hE⟩ => (h'.2 ⟨_, hE.reversed hγ⟩).elim fun F hF => ⟨_, hF.of_reversed hγ⟩⟩

variable (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
  A.HasClassAt P s → B.HasClassAt P s)

include hfield in
/-- **A small translate of the cores keeps the outer generators.** -/
theorem exists_nhds_pairOuter_translate (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G 0)) :
    ∃ U : C.Closed → Set C.Closed,
      (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), U z ∈ 𝓝 z) ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ),
        ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c, 0)),
        ∀ T : C.Closed → C.Closed,
        (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), T z ∈ U z) →
        ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq) := by
  obtain ⟨U, hU, hev⟩ := exists_nhds_classes_translate hfield hG hK hp
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hG hK
  refine ⟨U, hU, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hev, eventually_norm_lt 1 hε] with c hc hcε hq T hT x v ⟨r, _, hr, hr'⟩
  rw [mul_one] at hcε
  have hrA := (generator_points hp x hr).2
  refine pairOuter_iff_of_classes hp hq (hiff 0 (c, 0) (by simpa using hε) hcε.1 hp hq) x v hr hr'
    fun E E' hE hE' => hc hq E E' hE hE' r T hrA fun k => hT _ (hrA (mem_range_self k))

include hfield in
/-- **A small translate of the cores keeps the outer generators**, for the interchanged pairs. -/
theorem exists_nhds_pairOuter_translate_swap (hG : IsBandFamily K' G)
    (hK : C.map.targetᶜ ⊆ K')
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G 0, a)) :
    ∃ U : C.Closed → Set C.Closed,
      (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), U z ∈ 𝓝 z) ∧
      ∀ᶠ c in 𝓝[≠] (0 : ℝ),
        ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c, 0), a),
        ∀ T : C.Closed → C.Closed,
        (∀ z ∈ circleSet a ∩ circleSet (bandCurve G 0), T z ∈ U z) →
        ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq) := by
  have hγ := γ.isReversal_reversed
  obtain ⟨U, hU, hev⟩ := exists_nhds_classes_translate (C := reversedCapping C hγ) (hs := hs)
    (fun h => hasClassAt_congr_reversal hγ hfield h) hG hK (hp.reversed hγ)
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hG hK
  refine ⟨U, hU, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hev, eventually_norm_lt 1 hε] with c hc hcε hq T hT x v ⟨r, _, hr, hr'⟩
  rw [mul_one] at hcε
  have hrA : range r ⊆ circleSet a ∩ circleSet (bandCurve G 0) :=
    inter_comm (circleSet (bandCurve G 0)) _ ▸ (generator_points hp x hr).2
  refine pairOuter_iff_of_classes hp hq (hiff 0 (c, 0) (by simpa using hε) hcε.1 hp hq) x v hr hr'
    fun E E' hE hE' s s' hs' hs'' => spincReversal_injective hγ ?_
  exact hc (hq.reversed hγ) _ _ (hE.reversed hγ) (hE'.reversed hγ) r T hrA
    (fun k => hT _ (hrA (mem_range_self k))) _ _ (hasClassAt_reversal hγ hs')
    (hasClassAt_reversal hγ hs'')

include hfield in
/-- **A small finger keeps the outer generators.** -/
theorem exists_delta_pairOuter_finger (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (-(c * s), 0)),
      ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (c * s, 0)),
      ∀ T, IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
      ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq) := by
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hG hK
  have hsmall := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (eventually_norm_lt s (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num)))
  by_cases hex : ∃ t : ℝ, |t| < 1 / 4 ∧
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, bandCurve G (t, 0)) ∧
      ∃ E, IsRealisedBy (C := C) (hs := hs) (a, bandCurve G (t, 0)) E
  · obtain ⟨t, ht, h₀, E₀, hE₀⟩ := hex
    obtain ⟨δ, hδ, hev⟩ := exists_delta_classes_finger hfield hG hK W ht h₀ hE₀
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev, hsmall] with c hc hcε hp hq T hT x v ⟨r, hra, hr, hr'⟩
    exact pairOuter_iff_of_classes hp hq (hiff _ _ (hcε.2.trans_le (min_le_left _ _))
      (hcε.1.trans_le (min_le_left _ _)) hp hq) x v hr hr' fun E E' hE hE' =>
        hc hp hq E E' hE hE' T hT r hra ((generator_points hp x hr).2.trans inter_subset_right)
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hsmall] with c hcε hp hq T _ x v _
    have hlt : ∀ w : ℝ, ‖(w, (0 : ℝ))‖ < min ε (1 / 4) → |w| < 1 / 4 := fun w hw =>
      (le_max_left _ _).trans_lt (hw.trans_le (min_le_right _ _))
    exact iff_of_true (fun E hE => absurd ⟨_, hlt _ hcε.2, hp, E, hE⟩ hex)
      fun E hE => absurd ⟨_, hlt _ hcε.1, hq, E, hE⟩ hex

include hfield in
/-- **A small finger keeps the outer generators**, for the interchanged pairs. -/
theorem exists_delta_pairOuter_finger_swap (hG : IsBandFamily K' G) (hK : C.map.targetᶜ ⊆ K')
    {s : ℝ} {i₀ : Fin D.size} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => s * Real.sin u) (fun i => a i ∘ Circle.exp) i₀ u₀ q ρ) :
    ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      ∀ hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (-(c * s), 0), a),
      ∀ hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (c * s, 0), a),
      ∀ T, IsBandShift G δ a (bandCurve G (-(c * s), 0)) (bandCurve G (c * s, 0)) T →
      ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairOuter S hp ↔ v ∈ pairOuter S hq) := by
  have hγ := γ.isReversal_reversed
  obtain ⟨ε, hε, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hG hK
  have hsmall := nhdsWithin_le_nhds (s := Ioi (0 : ℝ))
    (eventually_norm_lt s (lt_min hε (show (0 : ℝ) < 1 / 4 by norm_num)))
  by_cases hex : ∃ t : ℝ, |t| < 1 / 4 ∧
      IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (bandCurve G (t, 0), a) ∧
      ∃ E, IsRealisedBy (C := C) (hs := hs) (bandCurve G (t, 0), a) E
  · obtain ⟨t, ht, h₀, E₀, hE₀⟩ := hex
    obtain ⟨δ, hδ, hev⟩ := exists_delta_classes_finger (C := reversedCapping C hγ) (hs := hs)
      (fun h => hasClassAt_congr_reversal hγ hfield h) hG hK W ht (h₀.reversed hγ)
      (hE₀.reversed hγ)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev, hsmall] with c hc hcε hp hq T hT x v ⟨r, hra, hr, hr'⟩
    refine pairOuter_iff_of_classes hp hq (hiff _ _ (hcε.2.trans_le (min_le_left _ _))
      (hcε.1.trans_le (min_le_left _ _)) hp hq) x v hr hr'
      fun E E' hE hE' sp sp' hsp hsp' => spincReversal_injective hγ ?_
    exact hc (hp.reversed hγ) (hq.reversed hγ) _ _ (hE.reversed hγ) (hE'.reversed hγ) T hT r hra
      ((generator_points hp x hr).2.trans inter_subset_left) _ _ (hasClassAt_reversal hγ hsp)
      (hasClassAt_reversal hγ hsp')
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hsmall] with c hcε hp hq T _ x v _
    have hlt : ∀ w : ℝ, ‖(w, (0 : ℝ))‖ < min ε (1 / 4) → |w| < 1 / 4 := fun w hw =>
      (le_max_left _ _).trans_lt (hw.trans_le (min_le_right _ _))
    exact iff_of_true (fun E hE => absurd ⟨_, hlt _ hcε.2, hp, E, hE⟩ hex)
      fun E hE => absurd ⟨_, hlt _ hcε.1, hq, E, hE⟩ hex

end FarFloer.Sutured.Nodes

end
