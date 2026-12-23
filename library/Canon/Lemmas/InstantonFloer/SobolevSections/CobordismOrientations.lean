/-
The orientations of the linearised operator over a cobordism are not empty.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SobolevSections.Framings

/-!
# The orientations of the linearised operator over a cobordism

A framing has the relative sign `1` to itself, for every operator with the value zero on the zero
section over a cobordism with any metric.  So each orientation has an element.

## Main results

* `SingularInstanton.cobordismOperator_zero`: the linearised operator is zero on the zero section.
* `SingularInstanton.hasRelSign_self_cobordismSpaces`: the relative sign of a framing to itself.
* `SingularInstanton.CobordismData.orientations_nonempty`: an I-orientation has an element.
-/

open scoped Quaternion Topology ContDiff
open Filter MeasureTheory

noncomputable section

namespace SingularInstanton

namespace SobolevData

variable {S : SobolevData} {N : PairPath → ℝ → ℍ[ℝ] → ℝ}

/-- The zero class is square integrable and has the norm zero, for a pointwise norm that is zero
where a section is zero. -/
theorem normSq_zero_of_pointwise
    (hN : ∀ u t x, (u t).1 x = 0 → (∀ a, (u t).2 a x = 0) → N u t x = 0) (ε : ℝ) :
    S.normSq N ε 0 = 0 ∧ (0 : SectionClass) ∈ S.squareIntegrable N ε := by
  have h0 := AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)
  have h1 : S.normSq N ε 0 = 0 := by
    rw [normSq_eq]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with p hp
    have h2 : valueAt (ofClass 0) p = 0 := by rw [valueAt_ofClass, hp]; rfl
    rw [energy, hN _ _ _ (congrArg Prod.fst h2) (congrFun (congrArg Prod.snd h2))]
    simp
  refine ⟨h1, ?_, by rw [h1]; exact ENNReal.zero_lt_top⟩
  filter_upwards [h0] with p hp
  rw [hp]
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

end SobolevData

variable {W : ℝ → Set ℍ[ℝ]} {G : Gram4}

/-- The linearised operator is zero on the zero section. -/
theorem cobordismOperator_zero (P : ℝ → Form → Form) (A : PairPath) :
    cobordismOperator W G P A 0 = 0 := by
  have hr : ∀ μ t x, raise G 0 μ t x = 0 := fun μ t x => by simp [raise]
  have hd : ∀ t x, divergence G A 0 t x = 0 := fun t x => by
    simp [divergence, hr, frameDeriv, Ring.lie_def]
  have he : electric A 0 = 0 := by
    funext t k x
    simp [electric, covDeriv, frameDeriv, Ring.lie_def]
  have hc : ∀ B : Form, covCurl B 0 = 0 := fun B => by
    funext k x
    simp [covCurl, frameDeriv, Ring.lie_def]
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t <;>
    simp [cobordismOperator, restrict, hx, hd, he, hc, selfDualPart, starElectric]

/-- A framing has the relative sign `1` to itself. -/
theorem hasRelSign_self_cobordismSpaces {D : PairPath → PairPath} (hD : D 0 = 0)
    {b : Border PairPath PairPath} (hb : (cobordismSpaces W G).IsFraming D b) :
    (cobordismSpaces W G).HasRelSign D b b 1 := by
  have hN := fun ε => SobolevData.normSq_zero_of_pointwise (S := cobordismSpaces W G)
    (N := formNorm G) (fun u t x h1 h2 => by simp [formNorm, h1, h2]) ε
  have hV := fun ε => SobolevData.normSq_zero_of_pointwise (S := cobordismSpaces W G)
    (N := selfDualNorm G) (fun u t x h1 h2 => by simp [selfDualNorm, h1, h2]) ε
  have h0 : ∀ ε, (cobordismSpaces W G).IsImage D ε 0 0 := fun ε =>
    ⟨(hN ε).2, (hV ε).2, fun _ => 0, fun _ => ⟨contDiffOn_const, fun _ => contDiffOn_const,
      fun _ _ => ⟨rfl, fun _ => rfl⟩, ∅, isCompact_empty, fun _ h => h.elim,
      fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩,
      by simp [show (cobordismSpaces W G).norm = formNorm G from rfl, (hN ε).1],
      by simp [hD, show (cobordismSpaces W G).valueNorm = selfDualNorm G from rfl, (hV ε).1]⟩
  refine hb.2.mono fun ε h => relSign_self h ⟨0, h0 ε⟩ (hV ε).2 ?_
  by_cases h1 : ∃! w, (cobordismSpaces W G).IsImage D ε 0 w
  · rw [SobolevData.extend, dif_pos h1]
    exact h1.unique h1.choose_spec.1 (h0 ε)
  · rw [SobolevData.extend, dif_neg h1]

/-- **An I-orientation** has an element. -/
theorem CobordismData.orientations_nonempty {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {c : CobordismData S a₁ a₀}
    {μ : Set (Border PairPath PairPath)} (h : μ ∈ c.orientations) : μ.Nonempty := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨b, hb, hasRelSign_self_cobordismSpaces (cobordismOperator_zero _ _) hb⟩

end SingularInstanton
