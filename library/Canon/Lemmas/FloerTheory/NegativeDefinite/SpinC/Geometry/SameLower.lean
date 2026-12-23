/-
Two glued structures with one map on the incoming end.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Geometry.Homotopy

/-!
# Glued structures with one map on the incoming end

The joinings of two data with one map on `M` make a path between the maps of `N` read over the
exterior: back along the first, forth along the second.  When a homotopy of the maps on `N` agrees
with this path on a closed part to which the exterior retracts, the square it bounds with the
joinings is filled, radially along the retraction outside that part, and the structures are equal.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.JoinData.backForth`: the path.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.gluedFields_spinC_eq_of_retraction`: the criterion.
-/

open Module Set Filter Bundle FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}
  {P₀ P₁ : Finset (ℝ × M)}

/-- The path on `[-1, 1]` back along one joining and forth along another. -/
def JoinData.backForth (F₀ : D.JoinData (P₀ : Set (ℝ × M))) (F₁ : D.JoinData (P₁ : Set (ℝ × M)))
    (u : ℝ) (y : M) : ℝ × ℂ :=
  if u ≤ 0 then F₀.joining (-u) y else F₁.joining u y

variable (F₀ : D.JoinData (P₀ : Set (ℝ × M))) (F₁ : D.JoinData (P₁ : Set (ℝ × M)))

/-- The path is continuous and without zeros off the singular feet. -/
theorem backForth_spec (ha : F₀.lowerMap = F₁.lowerMap) {E : Finset M}
    (hE₀ : ∀ q ∈ P₀, q.2 ∈ E ∨ q.2 ∈ D.core) (hE₁ : ∀ q ∈ P₁, q.2 ∈ E ∨ q.2 ∈ D.core) :
    ContinuousOn (fun p : ℝ × M => F₀.backForth F₁ p.1 p.2)
        (Icc (-1) 1 ×ˢ (D.core ∪ (E : Set M))ᶜ) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, ∀ y, y ∉ D.core → y ∉ E → F₀.backForth F₁ u y ≠ 0 := by
  have hout₀ : ∀ t y, y ∉ D.core → y ∉ E → (t, y) ∉ (P₀ : Set (ℝ × M)) := fun t y hy hyE h =>
    (hE₀ _ h).elim hyE hy
  have hout₁ : ∀ t y, y ∉ D.core → y ∉ E → (t, y) ∉ (P₁ : Set (ℝ × M)) := fun t y hy hyE h =>
    (hE₁ _ h).elim hyE hy
  constructor
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro p ⟨⟨-, hy⟩, hp⟩
      have h0 : p.1 = 0 := frontier_le_subset_eq continuous_fst continuous_const hp
      have hc : p.2 ∉ D.core := fun h => hy (Or.inl h)
      rw [h0, neg_zero, F₀.joining_zero _ hc, F₁.joining_zero _ hc, ha]
    · refine F₀.continuousOn_joining.comp (f := fun p : ℝ × M => (-p.1, p.2)) (by fun_prop)
        fun p hp => ?_
      have h0 : p.1 ≤ 0 := closure_minimal (s := {p : ℝ × M | p.1 ≤ 0}) (t := {p | p.1 ≤ 0})
        (fun _ h => h) (isClosed_le continuous_fst continuous_const) hp.2
      exact ⟨⟨⟨by linarith, by linarith [hp.1.1.1]⟩, fun h => hp.1.2 (Or.inl h)⟩,
        hout₀ _ _ (fun h => hp.1.2 (Or.inl h)) fun h => hp.1.2 (Or.inr h)⟩
    · refine F₁.continuousOn_joining.comp (f := fun p : ℝ × M => (p.1, p.2)) (by fun_prop)
        fun p hp => ?_
      have h0 : 0 ≤ p.1 := closure_minimal (s := {p : ℝ × M | ¬p.1 ≤ 0}) (t := {p | 0 ≤ p.1})
        (fun _ h => (not_le.1 h).le) (isClosed_le continuous_const continuous_fst) hp.2
      exact ⟨⟨⟨h0, hp.1.1.2⟩, fun h => hp.1.2 (Or.inl h)⟩,
        hout₁ _ _ (fun h => hp.1.2 (Or.inl h)) fun h => hp.1.2 (Or.inr h)⟩
  · intro u hu y hy hyE
    rw [JoinData.backForth]
    split <;> rename_i h
    · exact F₀.joining_ne_zero (-u, y)
        ⟨⟨⟨by linarith, by linarith [hu.1]⟩, hy⟩, hout₀ _ _ hy hyE⟩
    · exact F₁.joining_ne_zero (u, y)
        ⟨⟨⟨(not_le.1 h).le, hu.2⟩, hy⟩, hout₁ _ _ hy hyE⟩

/-- **Equal structures from a homotopy on `N`.**  Outside the closed part `K` the exterior
retracts to it by `r` off the feet `E`, and the homotopy `Φ` of the maps on `N` is the path of the
joinings over `K`. -/
theorem gluedFields_spinC_eq_of_retraction [T2Space X] [T1Space M] [T1Space N]
    (hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (ha : F₀.lowerMap = F₁.lowerMap) {E : Finset M}
    (hE₀ : ∀ q ∈ P₀, q.2 ∉ D.core → q.2 ∈ E) (hE₁ : ∀ q ∈ P₁, q.2 ∉ D.core → q.2 ∈ E)
    {E' : Finset N} {C : Set X} (hC : IsEmbeddedOneManifold C) (hcC : D.centre ∈ C)
    (hline : ∀ x ∈ D.lower.domain, D.lower.base x ∈ E → x ∈ C)
    (hline' : ∀ x ∈ D.upper.domain, D.upper.base x ∈ E' → x ∈ C)
    (hEE' : ∀ y, y ∉ D.core → y ∉ E → D.across y ∉ E')
    (hacross : ContinuousOn D.across D.coreᶜ) {T' : M → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hT'c : ContinuousOn T' D.coreᶜ)
    (hT' : ∀ y ∉ D.core, ∀ w, D.transfer y (T' y w) = w ∧ T' y (D.transfer y w) = w)
    {K : Set M} {r : ℝ × M → M}
    (hr : ContinuousOn r (Icc 0 1 ×ˢ (D.core ∪ (E : Set M))ᶜ))
    (hrU : MapsTo r (Icc 0 1 ×ˢ (D.core ∪ (E : Set M))ᶜ) (D.core ∪ (E : Set M))ᶜ)
    (hr0 : ∀ y, y ∉ D.core → y ∉ E → r (0, y) = y)
    (hr1 : ∀ y, y ∉ D.core → y ∉ E → r (1, y) ∈ K)
    {Φ : ℝ → N → ℝ × ℂ} (hΦ : ContinuousOn (fun p : ℝ × N => Φ p.1 p.2) (Icc 0 1 ×ˢ (E' : Set N)ᶜ))
    (hΦ0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∉ E', Φ σ z ≠ 0)
    (hΦ01 : ∀ z ∉ E', Φ 0 z = F₀.upperMap z ∧ Φ 1 z = F₁.upperMap z)
    (hΦK : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, y ∉ D.core → y ∉ E →
      Φ σ (D.across y) = D.transfer y (F₀.backForth F₁ (2 * σ - 1) y)) :
    (pairOfFields oX g (gluedFields F₀ hP₀)).spinC =
      (pairOfFields oX g (gluedFields F₁ hP₁)).spinC := by
  set U : Set M := (D.core ∪ (E : Set M))ᶜ with hUdef
  have hU : ∀ {y}, y ∈ U → y ∉ D.core ∧ y ∉ E := fun {y} h =>
    ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩
  obtain ⟨hpc, hp0⟩ := backForth_spec F₀ F₁ ha
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp (hE₀ q hq) id)
    (fun q hq => (em (q.2 ∈ D.core)).symm.imp (hE₁ q hq) id)
  -- the values on the boundary of the square over a point, and inside over a point of `K`
  let p := F₀.backForth F₁
  let ψ : ℝ × M → ℝ × ℂ := fun q => T' q.2 (Φ q.1 (D.across q.2))
  have hψ : ContinuousOn ψ (Icc 0 1 ×ˢ U) :=
    (hT'c.comp continuous_snd.continuousOn fun q hq => (hU hq.2).1).clm_apply
      (hΦ.comp (f := fun q : ℝ × M => (q.1, D.across q.2))
        (continuous_fst.continuousOn.prodMk
          (hacross.comp continuous_snd.continuousOn fun q hq => (hU hq.2).1))
        fun q hq => ⟨hq.1, hEE' _ (hU hq.2).1 (hU hq.2).2⟩)
  have hψ0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U, ψ (σ, y) ≠ 0 := fun σ hσ y hy h0 =>
    hΦ0 σ hσ _ (hEE' _ (hU hy).1 (hU hy).2) (by
      rw [← (hT' y (hU hy).1 (Φ σ (D.across y))).1, show T' y (Φ σ (D.across y)) = 0 from h0,
        map_zero])
  have hψ01 : ∀ y ∈ U, ψ (0, y) = F₀.joining 1 y ∧ ψ (1, y) = F₁.joining 1 y := fun y hy => by
    obtain ⟨e₀, e₁⟩ := hΦ01 _ (hEE' _ (hU hy).1 (hU hy).2)
    constructor
    · show T' y (Φ 0 (D.across y)) = _
      rw [e₀, ← F₀.joining_one y (hU hy).1, (hT' y (hU hy).1 _).2]
    · show T' y (Φ 1 (D.across y)) = _
      rw [e₁, ← F₁.joining_one y (hU hy).1, (hT' y (hU hy).1 _).2]
  have hψK : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ∈ U ∩ K, ψ (σ, y) = p (2 * σ - 1) y := fun σ hσ y hy => by
    show T' y (Φ σ (D.across y)) = _
    rw [hΦK σ hσ y hy.2 (hU hy.1).1 (hU hy.1).2, (hT' y (hU hy.1).1 _).2]
  -- the square: the path inside, its boundary values carried along the retraction outside
  let ρ : ℝ × ℝ → ℝ := fun q => max |q.1| |q.2|
  let G : (ℝ × ℝ) × M → ℝ × ℂ := fun q =>
    if ρ q.1 ≤ 1 / 2 then p (q.1.1 * (2 * q.1.2 + 1)) (r (1, q.2))
    else if |q.1.1| ≤ q.1.2 then ψ ((q.1.1 / ρ q.1 + 1) / 2, r (2 - 2 * ρ q.1, q.2))
    else p (q.1.1 / ρ q.1 * ((q.1.2 / ρ q.1 + 1) / 2)) (r (2 - 2 * ρ q.1, q.2))
  have hunit : ∀ {c d : ℝ}, |c| ≤ d → 0 < d → c / d ∈ Icc (-1 : ℝ) 1 := fun {c d} h hd =>
    abs_le.1 (by rw [abs_div, abs_of_pos hd]; exact (div_le_one hd).2 h)
  have hprod : ∀ {c d : ℝ}, c ∈ Icc (-1 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 → c * d ∈ Icc (-1 : ℝ) 1 :=
    fun {c d} hc hd => ⟨by nlinarith [hc.1, hc.2, hd.1, hd.2], by nlinarith [hc.1, hc.2, hd.1, hd.2]⟩
  have hρc : Continuous ρ := by fun_prop
  have hin : ∀ q : ℝ × ℝ, ρ q ≤ 1 / 2 → q.1 * (2 * q.2 + 1) ∈ Icc (-1 : ℝ) 1 := fun q h => by
    have h1 := abs_le.1 ((le_max_left _ _).trans h)
    have h2 := abs_le.1 ((le_max_right _ _).trans h)
    have h3 : (2 * q.2 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h2.1], by linarith [h2.2]⟩
    have := hprod (c := 2 * q.1) ⟨by linarith [h1.1], by linarith [h1.2]⟩ h3
    convert this using 1
    ring
  have hout : ∀ q : ℝ × ℝ, 1 / 2 ≤ ρ q → ρ q ≤ 1 →
      q.1 / ρ q ∈ Icc (-1 : ℝ) 1 ∧ (q.1 / ρ q + 1) / 2 ∈ Icc (0 : ℝ) 1 ∧
        (q.2 / ρ q + 1) / 2 ∈ Icc (0 : ℝ) 1 ∧ 2 - 2 * ρ q ∈ Icc (0 : ℝ) 1 := fun q h h' => by
    have h1 := hunit (le_max_left |q.1| |q.2|) (show 0 < ρ q by linarith)
    have h2 := hunit (le_max_right |q.1| |q.2|) (show 0 < ρ q by linarith)
    exact ⟨h1, ⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      ⟨by linarith, by linarith⟩⟩
  have hS : ∀ {q : (ℝ × ℝ) × M}, q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ U → ρ q.1 ≤ 1 :=
    fun hq => max_le (abs_le.2 hq.1.1) (abs_le.2 hq.1.2)
  have hr1U : ∀ {y}, y ∈ U → r (1, y) ∈ U ∩ K := fun {y} hy =>
    ⟨hrU ⟨right_mem_Icc.2 zero_le_one, hy⟩, hr1 y (hU hy).1 (hU hy).2⟩
  have hG : ContinuousOn G ((Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ U) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro q ⟨hq, hq'⟩
      have hh : ρ q.1 = 1 / 2 :=
        frontier_le_subset_eq (hρc.comp continuous_fst) continuous_const hq'
      have he : (2 : ℝ) - 2 * ρ q.1 = 1 := by rw [hh]; norm_num
      rw [he]
      split <;> rename_i hw
      · have hw' : q.1.2 = 1 / 2 := by
          rcases max_choice |q.1.1| |q.1.2| with e | e
          · have e' : |q.1.1| = 1 / 2 := e.symm.trans hh
            have h2 := (le_max_right |q.1.1| |q.1.2|).trans_eq hh
            exact le_antisymm ((le_abs_self _).trans h2) (e' ▸ hw)
          · have e' : |q.1.2| = 1 / 2 := e.symm.trans hh
            rwa [abs_of_nonneg ((abs_nonneg _).trans hw)] at e'
        rw [hψK _ (hout q.1 hh.ge (hS hq)).2.1 _ (hr1U hq.2), hh, hw']
        congr 1
        ring
      · rw [hh]
        congr 1
        ring
    · refine hpc.comp (f := fun q : (ℝ × ℝ) × M => (q.1.1 * (2 * q.1.2 + 1), r (1, q.2))) ?_
        fun q hq => ⟨hin q.1 ?_, hrU ⟨right_mem_Icc.2 zero_le_one, hq.1.2⟩⟩
      · exact ((by fun_prop : Continuous fun q : (ℝ × ℝ) × M =>
          q.1.1 * (2 * q.1.2 + 1)).continuousOn).prodMk (hr.comp
            (continuous_const.prodMk continuous_snd).continuousOn
            fun q hq => ⟨right_mem_Icc.2 zero_le_one, hq.1.2⟩)
      · exact closure_minimal (s := {q : (ℝ × ℝ) × M | ρ q.1 ≤ 1 / 2})
          (t := {q | ρ q.1 ≤ 1 / 2}) (fun _ h => h)
          (isClosed_le (hρc.comp continuous_fst) continuous_const) hq.2
    · have hhalf : ∀ q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ U ∩
          closure {q : (ℝ × ℝ) × M | ¬ρ q.1 ≤ 1 / 2}, 1 / 2 ≤ ρ q.1 := fun q hq =>
        closure_minimal (t := {q : (ℝ × ℝ) × M | 1 / 2 ≤ ρ q.1}) (fun _ h => (not_le.1 h).le)
          (isClosed_le continuous_const (hρc.comp continuous_fst)) hq.2
      have hdiv : ∀ c : ℝ × ℝ → ℝ, Continuous c →
          ContinuousOn (fun q : (ℝ × ℝ) × M => c q.1 / ρ q.1)
            ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ U ∩
              closure {q : (ℝ × ℝ) × M | ¬ρ q.1 ≤ 1 / 2}) := fun c hπ =>
        (hπ.comp continuous_fst).continuousOn.div (hρc.comp continuous_fst).continuousOn
          fun q hq => ((one_half_pos).trans_le (hhalf q hq)).ne'
      have hret : ContinuousOn (fun q : (ℝ × ℝ) × M => r (2 - 2 * ρ q.1, q.2))
          ((Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ U ∩
            closure {q : (ℝ × ℝ) × M | ¬ρ q.1 ≤ 1 / 2}) :=
        hr.comp (((by fun_prop : Continuous fun q : (ℝ × ℝ) × M => 2 - 2 * ρ q.1)).prodMk
          continuous_snd).continuousOn
          fun q hq => ⟨(hout q.1 (hhalf q hq) (hS hq.1)).2.2.2, hq.1.2⟩
      refine ContinuousOn.if ?_ ?_ ?_
      · rintro q ⟨hq, hq'⟩
        have hh : |q.1.1| = q.1.2 := frontier_le_subset_eq
          (continuous_abs.comp (continuous_fst.comp continuous_fst))
          (continuous_snd.comp continuous_fst) hq'
        have hm : ρ q.1 = q.1.2 := by
          show max |q.1.1| |q.1.2| = _
          rw [hh, abs_of_nonneg (hh ▸ abs_nonneg _), max_self]
        have hz : r (2 - 2 * ρ q.1, q.2) ∈ U :=
          hrU ⟨(hout q.1 (hhalf q hq) (hS hq.1)).2.2.2, hq.1.2⟩
        have hne : q.1.2 ≠ 0 := (one_half_pos.trans_le (hm ▸ hhalf q hq)).ne'
        rw [hm, div_self hne]
        rw [hm] at hz
        rcases abs_choice q.1.1 with e | e
        · rw [show q.1.1 = q.1.2 from e.symm.trans hh, div_self hne]
          norm_num [(hψ01 _ hz).2, p, JoinData.backForth]
        · rw [show q.1.1 = -q.1.2 by linarith [e.symm.trans hh], neg_div, div_self hne]
          norm_num [(hψ01 _ hz).1, p, JoinData.backForth]
      · refine (hψ.comp (f := fun q : (ℝ × ℝ) × M =>
            ((q.1.1 / ρ q.1 + 1) / 2, r (2 - 2 * ρ q.1, q.2)))
          ((((hdiv Prod.fst continuous_fst).add continuousOn_const).div_const 2).prodMk hret)
          fun q hq => ⟨(hout q.1 (hhalf q hq) (hS hq.1)).2.1,
            hrU ⟨(hout q.1 (hhalf q hq) (hS hq.1)).2.2.2, hq.1.2⟩⟩).mono inter_subset_left
      · refine (hpc.comp (f := fun q : (ℝ × ℝ) × M =>
            (q.1.1 / ρ q.1 * ((q.1.2 / ρ q.1 + 1) / 2), r (2 - 2 * ρ q.1, q.2)))
          (((hdiv Prod.fst continuous_fst).mul
            (((hdiv Prod.snd continuous_snd).add continuousOn_const).div_const 2)).prodMk hret)
          fun q hq => ⟨hprod (hout q.1 (hhalf q hq) (hS hq.1)).1
            (hout q.1 (hhalf q hq) (hS hq.1)).2.2.1,
            hrU ⟨(hout q.1 (hhalf q hq) (hS hq.1)).2.2.2, hq.1.2⟩⟩).mono inter_subset_left
  have hG0 : ∀ q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ×ˢ U, G q ≠ 0 := fun q hq => by
    show (if _ then _ else _) ≠ (0 : ℝ × ℂ)
    split <;> rename_i h
    · exact hp0 _ (hin q.1 h) _ (hU (hr1U hq.2).1).1 (hU (hr1U hq.2).1).2
    have ho := hout q.1 (not_le.1 h).le (hS hq)
    have hz := hrU (x := (2 - 2 * ρ q.1, q.2)) ⟨ho.2.2.2, hq.2⟩
    split
    · exact hψ0 _ ho.2.1 _ hz
    · exact hp0 _ (hprod ho.1 ho.2.2.1) _ (hU hz).1 (hU hz).2
  have hGrim : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ w ∈ Icc (-1 : ℝ) 1, max |u| |w| = 1 → ∀ y ∈ U,
      G ((u, w), y) = if |u| ≤ w then ψ ((u + 1) / 2, y) else p (u * ((w + 1) / 2)) y :=
    fun u _ w _ h y hy => by
      simp only [G, ρ, h]
      norm_num [hr0 y (hU hy).1 (hU hy).2]
  have hpt : ∀ σ ∈ Icc (0 : ℝ) 1, 2 * σ - 1 ∈ Icc (-1 : ℝ) 1 := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hside : ∀ c : ℝ, |c| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ U,
      G ((c, 2 * s - 1), y) = p (c * s) y := fun c hc s hs y hy => by
    have hm : max |c| |2 * s - 1| = 1 := by
      rw [hc]; exact max_eq_left (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [hGrim c (abs_le.1 hc.le) _ (hpt s hs) hm y hy]
    split <;> rename_i h
    · have hs1 : s = 1 := by linarith [hs.2, hc ▸ h]
      rw [hs1, mul_one]
      rcases abs_eq (zero_le_one) |>.1 hc with rfl | rfl
      · norm_num [(hψ01 y hy).2, p, JoinData.backForth]
      · norm_num [(hψ01 y hy).1, p, JoinData.backForth]
    · congr 1
      ring
  refine gluedFields_spinC_eq_of_manifold F₀ F₁ hP₀ hP₁ E hE₀ hE₁ E' hC hcC hline hline'
    (a := fun _ => F₀.lowerMap) (b := Φ) (H := fun σ s y => G ((2 * σ - 1, 2 * s - 1), y))
    (F₀.continuous_lowerMap.comp continuous_snd).continuousOn hΦ ?_
    (fun _ _ y _ => F₀.lowerMap_ne_zero y) hΦ0
    (fun σ hσ s hs y hy hyE => hG0 _ ⟨⟨hpt σ hσ, hpt s hs⟩, fun h => h.elim hy hyE⟩) ?_ ?_
    ⟨fun y _ => rfl, fun z hz => (hΦ01 z hz).1, fun s hs y hy hyE => ?_⟩
    ⟨fun y _ => congrFun ha y, fun z hz => (hΦ01 z hz).2, fun s hs y hy hyE => ?_⟩
  · exact hG.comp (f := fun q : ℝ × ℝ × M => ((2 * q.1 - 1, 2 * q.2.1 - 1), q.2.2)) (by fun_prop)
      fun q hq => ⟨⟨hpt _ hq.1, hpt _ hq.2.1⟩, hq.2.2⟩
  · intro σ hσ y hy hyE
    have hu := hpt σ hσ
    show G ((2 * σ - 1, 2 * 0 - 1), y) = _
    rw [hGrim _ hu _ (by norm_num) (by norm_num [max_eq_right, abs_le.2 hu]) y
      (fun h => h.elim hy hyE), if_neg (by linarith [abs_nonneg (2 * σ - 1)])]
    norm_num [p, JoinData.backForth, F₀.joining_zero y hy]
  · intro σ hσ y hy hyE
    have hu := hpt σ hσ
    show D.transfer y (G ((2 * σ - 1, 2 * 1 - 1), y)) = _
    rw [hGrim _ hu _ (by norm_num) (by norm_num [max_eq_right, abs_le.2 hu]) y
      (fun h => h.elim hy hyE), if_pos (by norm_num [abs_le.2 hu])]
    show D.transfer y (T' y _) = _
    rw [(hT' y hy _).1]
    congr 1
    ring
  · show G ((2 * 0 - 1, 2 * s - 1), y) = _
    rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, hside (-1) (by norm_num) s hs y
      fun h => h.elim hy hyE]
    show F₀.backForth F₁ _ y = _
    rw [JoinData.backForth, if_pos (by linarith [hs.1]), neg_one_mul, neg_neg]
  · show G ((2 * 1 - 1, 2 * s - 1), y) = _
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, hside 1 (by norm_num) s hs y
      fun h => h.elim hy hyE, one_mul]
    show F₀.backForth F₁ _ y = _
    rw [JoinData.backForth]
    split <;> rename_i h
    · obtain rfl : s = 0 := le_antisymm h hs.1
      rw [neg_zero, F₀.joining_zero y hy, F₁.joining_zero y hy, ha]
    · rfl

end FloerTheory.NegativeDefinite.SpinC.TraceModel

end
