/-
The blown-up configurations on a knot, described by the places of the vertices.
-/
import Canon.Lemmas.Jacobi.Compactification.Coordinates
import Canon.Lemmas.Jacobi.Compactification.Direction
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The blown-up configurations

The image of the configurations consists of the distinct allowed places of the vertices with the
directions of all their subsets; its closure is compact and keeps the places allowed.

## Main results

* `Jacobi.Compactification.mem_blowup_image_iff`
* `Jacobi.Compactification.isCompact_knotCompactification`
* `Jacobi.Compactification.closure_facts`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {t s : ℕ} {γ : ℝ → Space}

/-- The space of the blow-up coordinates. -/
abbrev BlowupSpace (t s : ℕ) : Type :=
  (Option (Fin t ⊕ Fin s) → Ambient) ×
    (Finset (Option (Fin t ⊕ Fin s)) → Option (Fin t ⊕ Fin s) → Ambient)

/-- Distinct allowed places with their directions. -/
def IsBlowupPoint (γ : ℝ → Space) (z : BlowupSpace t s) : Prop :=
  (∀ v, Allowed γ v (z.1 v)) ∧ Function.Injective z.1 ∧ z.2 = fun A => direction A z.1

theorem knotBlowupMap_eq (c : (Fin s → ℝ) × (Fin t → Space)) :
    knotBlowupMap γ c = (spherePosition γ c, fun A => direction A (spherePosition γ c)) :=
  Prod.ext rfl (funext fun A => diagonalDirection_eq A _)

theorem allowed_spherePosition (c : (Fin s → ℝ) × (Fin t → Space))
    (v : Option (Fin t ⊕ Fin s)) : Allowed γ v (spherePosition γ c v) := by
  rcases v with _ | v | v
  · rfl
  · exact norm_stereoInv _
  · exact ⟨c.1 v, rfl⟩

theorem injective_spherePosition (c : (Fin s → ℝ) × (Fin t → Space))
    (hc : Function.Injective (Diagram.knotPosition γ c)) :
    Function.Injective (spherePosition γ c) := by
  rintro (_ | v) (_ | w) h
  · rfl
  · exact absurd h.symm (Knot.stereoInv_ne_pole _)
  · exact absurd h (Knot.stereoInv_ne_pole _)
  · rw [hc (Knot.stereoInv_injective (Subtype.ext h))]

/-- The image of the configurations. -/
theorem mem_blowup_image_iff (hper : Function.Periodic γ (2 * Real.pi)) {z : BlowupSpace t s} :
    z ∈ knotBlowupMap γ '' knotTupleDomain γ ↔ IsBlowupPoint γ z := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [knotBlowupMap_eq]
    exact ⟨allowed_spherePosition c, injective_spherePosition c hc.2, rfl⟩
  · rintro ⟨hall, hinj, hdir⟩
    have hleg : ∀ l, ∃ u ∈ Ico (0 : ℝ) (2 * Real.pi),
        z.1 (some (Sum.inr l)) = (Knot.stereoInv (γ u) : Ambient) := fun l => by
      obtain ⟨u, hu⟩ := hall (some (Sum.inr l))
      obtain ⟨w, hw, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos u
      exact ⟨w, hw, by rw [hu, he]⟩
    choose u hu huz using hleg
    have hfree : ∀ v, z.1 (some (Sum.inl v)) =
        (Knot.stereoInv (Knot.stereoProj (z.1 (some (Sum.inl v)))) : Ambient) := fun v =>
      (Knot.stereoInv_stereoProj (show ‖z.1 (some (Sum.inl v))‖ = 1 from hall (some (Sum.inl v)))
        fun h => by
          have hp : z.1 (some (Sum.inl v)) = pole :=
            (apply_three_eq_one_iff (hall (some (Sum.inl v)))).1 h
          exact absurd (hinj (hp.trans (hall none).symm)) (by simp)).symm
    set c : (Fin s → ℝ) × (Fin t → Space) :=
      (u, fun v => Knot.stereoProj (z.1 (some (Sum.inl v))))
    have hpos : spherePosition γ c = z.1 := funext fun v => by
      rcases v with _ | v | v
      · exact (hall none).symm
      · exact (hfree v).symm
      · exact (huz v).symm
    refine ⟨c, ⟨hu, fun a b hab => Option.some_injective _ (hinj ?_)⟩, ?_⟩
    · rw [← hpos]
      change (Knot.stereoInv (Diagram.knotPosition γ c a) : Ambient) =
        (Knot.stereoInv (Diagram.knotPosition γ c b) : Ambient)
      rw [hab]
    · rw [knotBlowupMap_eq, hpos, ← hdir]

/-- Configurations are told apart by their blow-up coordinates. -/
theorem injOn_knotBlowupMap
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi)) :
    InjOn (knotBlowupMap γ) (knotTupleDomain γ : Set ((Fin s → ℝ) × (Fin t → Space))) := by
  intro c hc d hd h
  have h1 : spherePosition γ c = spherePosition γ d := congrArg Prod.fst h
  have hp : ∀ v, Diagram.knotPosition γ c v = Diagram.knotPosition γ d v := fun v =>
    Knot.stereoInv_injective (Subtype.ext (congrFun h1 (some v)))
  refine Prod.ext (funext fun l => ?_) (funext fun v => hp (Sum.inl v))
  obtain ⟨k, hk⟩ := hinj _ _ (hp (Sum.inr l))
  have hc' := hc.1 l
  have hd' := hd.1 l
  have hπ := Real.two_pi_pos
  have h1 : (k : ℝ) < 1 := by
    by_contra hlt
    have := mul_le_mul_of_nonneg_right (not_lt.1 hlt) hπ.le
    linarith [hc'.2, hd'.1]
  have h2 : (-1 : ℝ) < k := by
    by_contra hlt
    have := mul_le_mul_of_nonneg_right (not_lt.1 hlt) hπ.le
    linarith [hc'.1, hd'.2]
  have : k = 0 := by
    norm_cast at h1 h2
    omega
  subst this
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact hk

theorem norm_eq_one_of_allowed {v : Option (Fin t ⊕ Fin s)} {p : Ambient} (h : Allowed γ v p) :
    ‖p‖ = 1 := by
  rcases v with _ | v | v
  · rw [show p = pole from h]; simp [pole]
  · exact h
  · obtain ⟨u, rfl⟩ := h
    exact norm_stereoInv _

/-- The compactification is compact. -/
theorem isCompact_knotCompactification (hper : Function.Periodic γ (2 * Real.pi)) :
    IsCompact (knotCompactification t s γ) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (Bornology.IsBounded.closure
    ((Metric.isBounded_closedBall (x := (0 : BlowupSpace t s)) (r := 1)).subset ?_))
  intro z hz
  obtain ⟨hall, -, hdir⟩ := (mem_blowup_image_iff hper).1 hz
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => (norm_eq_one_of_allowed (hall v)).le,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun A => (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun v => ?_⟩
  rw [hdir]
  by_cases h : ∃ i ∈ A, ∃ j ∈ A, z.1 i ≠ z.1 j
  · by_cases hv : v ∈ A
    · have := (isNormalised_direction h).2
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [← this]
      exact Finset.single_le_sum (f := fun i => ‖direction A z.1 i‖ ^ 2)
        (fun i _ => sq_nonneg _) hv
    · simp [direction_of_not_mem _ hv]
  · have : direction A z.1 v = 0 := by
      by_cases hv : v ∈ A
      · push Not at h
        simp [direction, hv, centred_eq_sum_sub ⟨v, hv⟩,
          Finset.sum_congr rfl fun l hl => sub_eq_zero.2 (h v hv l hl)]
      · exact direction_of_not_mem _ hv
    simp [this]

/-- The limits keep the places allowed, and their directions are normalised and follow from the
places where these differ. -/
theorem closure_facts (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    {z : BlowupSpace t s} (hz : z ∈ knotCompactification t s γ) :
    (∀ v, Allowed γ v (z.1 v)) ∧ (∀ A, A.card ≤ 1 → z.2 A = 0) ∧
      (∀ A, 2 ≤ A.card → IsNormalised A (z.2 A)) ∧
      ∀ A, (∃ i ∈ A, ∃ j ∈ A, z.1 i ≠ z.1 j) → z.2 A = direction A z.1 := by
  have hz' : z ∈ closure {z : BlowupSpace t s | IsBlowupPoint γ z} :=
    closure_mono (fun w hw => (mem_blowup_image_iff hper).1 hw) hz
  refine ⟨fun v => ?_, fun A hA => ?_, fun A hA => ?_, fun A hA => ?_⟩
  · have hc : Continuous fun w : BlowupSpace t s => w.1 v :=
      (continuous_apply v).comp continuous_fst
    have hcl : IsClosed {w : BlowupSpace t s | Allowed γ v (w.1 v)} :=
      (isClosed_allowed hγ hper v).preimage hc
    exact closure_minimal (fun w hw => hw.1 v) hcl hz'
  · refine closure_minimal (t := {w : BlowupSpace t s | w.2 A = 0}) (fun w hw => ?_)
      (isClosed_eq ((continuous_apply A).comp continuous_snd) continuous_const) hz'
    rw [mem_ofPred_eq, hw.2.2]
    exact direction_of_card_le_one hA _
  · have hc : Continuous fun w : BlowupSpace t s => w.2 A :=
      (continuous_apply A).comp continuous_snd
    have hcl : IsClosed {w : BlowupSpace t s | IsNormalised A (w.2 A)} :=
      (isClosed_isNormalised (F := Ambient) A).preimage hc
    refine closure_minimal (fun w hw => ?_) hcl hz'
    rw [mem_ofPred_eq, hw.2.2]
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
    exact isNormalised_direction ⟨i, hi, j, hj, hw.2.1.ne hij⟩
  · have := mem_closure_iff_nhdsWithin_neBot.1 hz'
    have hc : Continuous fun w : BlowupSpace t s => w.2 A :=
      (continuous_apply A).comp continuous_snd
    have hd : ContinuousAt (fun x : Option (Fin t ⊕ Fin s) → Ambient => direction A x) z.1 :=
      (contDiffAt_direction hA).continuousAt
    have hd' : ContinuousAt (fun w : BlowupSpace t s => direction A w.1) z :=
      ContinuousAt.comp (g := fun x : Option (Fin t ⊕ Fin s) → Ambient => direction A x) hd
        continuous_fst.continuousAt
    refine tendsto_nhds_unique_of_eventuallyEq
      (l := 𝓝[{w : BlowupSpace t s | IsBlowupPoint γ w}] z)
      (hc.tendsto z |>.mono_left nhdsWithin_le_nhds)
      (hd'.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun w hw => ?_)
    exact congrFun hw.2.2 A

/-- A limit comes from a configuration exactly when its places are distinct. -/
theorem mem_blowup_image_iff_injective (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) {z : BlowupSpace t s}
    (hz : z ∈ knotCompactification t s γ) :
    z ∈ knotBlowupMap γ '' knotTupleDomain γ ↔ Function.Injective z.1 := by
  refine ⟨fun h => ((mem_blowup_image_iff hper).1 h).2.1, fun hinj => ?_⟩
  obtain ⟨hall, hsmall, -, hdir⟩ := closure_facts hγ hper hz
  refine (mem_blowup_image_iff hper).2 ⟨hall, hinj, funext fun A => ?_⟩
  rcases le_or_gt A.card 1 with hA | hA
  · rw [hsmall A hA, direction_of_card_le_one hA]
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
    exact hdir A ⟨i, hi, j, hj, hinj.ne hij⟩

end Jacobi.Compactification
