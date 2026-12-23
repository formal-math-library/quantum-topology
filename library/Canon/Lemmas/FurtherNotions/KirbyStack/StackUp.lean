/-
The value of a stack is computed with all legs on the upper sides of the coupons.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontStraight
import Canon.Lemmas.FurtherNotions.KirbyStack.LegCount
import Canon.Lemmas.FurtherNotions.KirbyStack.StackCrossed
import Canon.Lemmas.FurtherNotions.KirbyStack.TurnedStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedFoot
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# Legs from below in a stack

In the picture of a stack of two handlebodies in standard form, one strand enters each 1-handle of
the seam from below.  An isotopy turns these strands to the upper sides of the coupons, and the
value of the picture does not change.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsCrossed.exists_hasValue`: the strands through one
  handle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasLegs.exists_isStraightUp_stack`
-/

open CategoryTheory Set Function Metric RibbonGraphB Skein FurtherNotions.KirbyIsotopy
open FurtherNotions.KirbyPlug (KirbyFeet plug)
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t n : ℕ} {V : OneHandlebody s t} {g : Fin n → ℝ × ℝ → V.region.Front}
  {φ : AttachingMap} {ρ : AttachingMap → Bool → ℝ}

/-- **The strands through a 1-handle.**  The strand that enters a crossed 1-handle from below is
turned to the upper side of the coupons, and the value does not change. -/
theorem IsCrossed.exists_hasValue (h : V.IsCrossed g φ)
    (hg : V.IsStraight (cutRadius fun _ => 1) g) {a : Combination s t}
    (ha : V.HasValue (cutRadius fun _ => 1) g a) :
    ∃ f, IsIsotopyEnd (𝓡 3) univ f ∧ V.IsStraight (cutRadius fun _ => 1) (fun i => f ∘ g i) ∧
      V.HasValue (cutRadius fun _ => 1) (fun i => f ∘ g i) a ∧
      (∀ e, V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e false = ∅) ∧
      ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
        (V.region.IsFrame (ψ e) (fun i => f ∘ g i) v τ ν ↔ V.region.IsFrame (ψ e) g v τ ν) := by
  obtain ⟨β, μ, hβ⟩ := exists_isHookAngle
  obtain ⟨f, hf, ht, hs, hl, hout, hψ⟩ := h.exists_isTurned hg hβ.toIsTurnAngle
  refine ⟨f, hf, hs, ?_, fun e => (hl e).1, hψ⟩
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  obtain ⟨r₀, hr₀, hup⟩ := h.isUpright
  have hup' : ∀ e, IsUprightFoot φ e r₀ := fun e => ⟨hr₀, hup e⟩
  have hφ := V.mem_feet h.mem
  obtain ⟨d, hd⟩ := h.exists_hasFrames hg.isBandGerm
  obtain ⟨j, hj⟩ := hu.range_eq.ge hφ
  have huφ : ∀ e, u φ e = Arrow.mk (plug j e 1 1) := fun e => by
    have h1 := hu.colour_eq j e
    rwa [hj, h.legCount_eq, h.legCount_eq] at h1
  let K : Bool → Set (ℝ × ℝ × ℝ) := fun e => toCube V.height '' (φ e '' ball 0 2)
  have hK : ∀ {ψ : AttachingMap}, ψ ∈ V.region.feet → ∀ {c : Bool} {v : Space},
      v ∈ closedBall (0 : Space) 2 → ∀ {e}, toCube V.height (ψ c v) ∈ K e → ψ = φ ∧ c = e := by
    rintro ψ hψ c v hv e ⟨_, ⟨w, hw, rfl⟩, h1⟩
    obtain ⟨rfl, rfl, -⟩ := V.region.isFeet.injective ψ hψ φ hφ c e v hv w
      (ball_subset_closedBall hw) (V.injective_toCube h1.symm)
    exact ⟨rfl, rfl⟩
  have hdisj : ∀ {p}, ∀ {e e'}, p ∈ K e → p ∈ K e' → e = e' := by
    rintro _ e e' ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h1
    exact (hK hφ (ball_subset_closedBall hv) h1).2
  have h0 : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hcoupon : ∀ {ψ : AttachingMap}, ψ ∈ V.region.feet → ∀ {c e : Bool},
      ((range (unitSquare.domRestrict fun q => toCube V.height (ψ c (couponSquare 1 c q)))) ∩
        K e).Nonempty ↔ ψ = φ ∧ c = e := by
    intro ψ hψ c e
    constructor
    · rintro ⟨_, ⟨⟨q, hq⟩, rfl⟩, h1⟩
      exact hK hψ (mem_closedBall_zero_iff.2 ((norm_couponSquare_le zero_le_one c hq).trans
        one_le_two)) h1
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, ⟨⟨0, h0⟩, rfl⟩, _, ⟨_, mem_ball_zero_iff.2
        ((norm_couponSquare_le zero_le_one c h0).trans_lt one_lt_two), rfl⟩, rfl⟩
  have hdc : ∀ {ψ : AttachingMap}, ψ ∈ V.region.feet → ∀ {c e : Bool},
      Disjoint (range (unitSquare.domRestrict fun q => toCube V.height (ψ c (couponSquare 1 c q))))
        (K e) ↔ ¬(ψ = φ ∧ c = e) := by
    intro ψ hψ c e
    rw [← hcoupon hψ, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
  have hD1 : D.figure.1 = frameFigure V.height (KirbyPlug.strands 1)
    (V.IsPicturePoint (cutRadius fun _ => 1) g) := congrArg Prod.fst hD
  have hD2 : ∀ w, w ∈ D.figure.2 ↔ ∃ ψ ∈ V.region.feet, ∃ c, w =
      (unitSquare.domRestrict fun q => toCube V.height (ψ c (couponSquare 1 c q)), u ψ c) := by
    intro w
    rw [show D.figure.2 = _ from congrArg Prod.snd hD]
    simp only [picture, cutRadius_one]
    rfl
  obtain ⟨T₁, hT₁, hv₁⟩ := (hup' false).exists_turned j V.height_pos
    (fun _ => toCube_mem_openCube_of_mem_feet hφ false) hβ (d false) (isCentred_footBoundary _ s)
    (isCentred_footBoundary _ t) D (by rw [hD1]; exact (hd false).inter_ball_eq h.mem (hup' false))
    (by
      ext w
      rw [mem_ofPred_eq, hD2, mem_singleton_iff]
      constructor
      · rintro ⟨⟨ψ, hψ, c, rfl⟩, hw⟩
        obtain ⟨rfl, rfl⟩ := (hcoupon hψ).1 hw
        rw [huφ]
      · rintro rfl
        exact ⟨⟨φ, hφ, false, by rw [huφ]⟩, (hcoupon hφ).2 ⟨rfl, rfl⟩⟩)
  have hK1 : ∀ {z}, (z ∈ T₁.figure.1 ∧ z.1 ∈ K true) ↔ z ∈ D.figure.1 ∧ z.1 ∈ K true := by
    intro z
    rw [hT₁]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨h1.1, h2⟩
      · rw [← (hd false).turned_inter_ball_eq ht hβ.contDiff h.mem (hup' false)] at h1
        exact absurd (hdisj h1.2 h2) Bool.false_ne_true
    · exact fun h1 => ⟨Or.inl ⟨h1.1, fun h2 => Bool.false_ne_true (hdisj h2 h1.2)⟩, h1.2⟩
  obtain ⟨T₂, hT₂, hv₂⟩ := (hup' true).exists_turned j V.height_pos
    (fun _ => toCube_mem_openCube_of_mem_feet hφ true) hβ (d true) (isCentred_footBoundary _ s)
    (isCentred_footBoundary _ t) T₁ (by
      rw [← (hd true).inter_ball_eq h.mem (hup' true), ← hD1]
      ext z
      exact hK1)
    (by
      ext w
      rw [hT₁, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨⟨hw, hw'⟩ | rfl, hw''⟩
        · obtain ⟨ψ, hψ, c, rfl⟩ := (hD2 w).1 hw
          obtain ⟨rfl, rfl⟩ := (hcoupon hψ).1 hw''
          rw [huφ]
        · exact absurd ((hcoupon hφ).1 hw'').2 Bool.false_ne_true
      · rintro rfl
        exact ⟨Or.inl ⟨(hD2 _).2 ⟨φ, hφ, true, by rw [huφ]⟩, (hdc hφ).2 fun h =>
          Bool.false_ne_true h.2.symm⟩, (hcoupon hφ).2 ⟨rfl, rfl⟩⟩)
  have hR : ∀ z, (∀ e, z.1 ∉ K e) → (z ∈ frameFigure V.height (KirbyPlug.strands 1)
      (V.IsPicturePoint (cutRadius fun _ => 1) fun i => f ∘ g i) ↔ z ∈ D.figure.1) := by
    intro z hz
    rw [hD1]
    have hP : ∀ p τ ν, toCube V.height p = z.1 →
        (V.IsPicturePoint (cutRadius fun _ => 1) (fun i => f ∘ g i) p τ ν ↔
          V.IsPicturePoint (cutRadius fun _ => 1) g p τ ν) := fun p τ ν hp => by
      rw [isPicturePoint_one_iff, isPicturePoint_one_iff, hout p τ ν fun e h1 =>
        hz e ⟨p, h1, hp⟩]
    constructor
    · rintro ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
      exact ⟨p, τ, ν, (hP p τ ν rfl).1 hp, a, ha, b, hb, k, rfl⟩
    · rintro ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩
      exact ⟨p, τ, ν, (hP p τ ν rfl).2 hp, a, ha, b, hb, k, rfl⟩
  have hN := fun e => (hd e).turned_inter_ball_eq (X := KirbyPlug.strands (N := N) 1) ht hβ.contDiff
    h.mem (hup' e)
  classical
  refine ⟨N, ι, update u φ fun e => Arrow.mk (plug j e 0 2), T₂, ⟨hu.injective, hu.range_eq,
    fun k e => ?_⟩, hT₂.trans (Prod.ext ?_ ?_), by rw [closedVal, closedVal, hv₂, hv₁]⟩
  · by_cases hk : ι k = φ
    · obtain rfl : k = j := hu.injective (hk.trans hj.symm)
      rw [hk, update_self, legCount_of_mem_handles h.mem, legCount_of_mem_handles h.mem, (hl e).1,
        (hl e).2, ncard_empty]
    · have h1 := legs_congr (hψ _ (hu.range_eq.le ⟨k, rfl⟩) hk e)
      rw [update_of_ne hk, hu.colour_eq, legCount, legCount, legCount, legCount, h1, h1]
  · rw [← hN, hT₁, ← hN]
    ext z
    constructor
    · rintro (⟨⟨h1, h2⟩ | ⟨h1, -⟩, h3⟩ | ⟨h1, -⟩)
      exacts [(hR z (Bool.forall_bool.2 ⟨h2, h3⟩)).2 h1, h1, h1]
    · intro h1
      by_cases h2 : z.1 ∈ K true
      · exact Or.inr ⟨h1, h2⟩
      by_cases h3 : z.1 ∈ K false
      · exact Or.inl ⟨Or.inr ⟨h1, h3⟩, h2⟩
      · exact Or.inl ⟨Or.inl ⟨(hR z (Bool.forall_bool.2 ⟨h3, h2⟩)).1 h1, h3⟩, h2⟩
  · ext w
    simp only [picture, cutRadius_one]
    constructor
    · rintro (⟨hw, h2⟩ | rfl)
      · rw [hT₁] at hw
        obtain ⟨hw, h1⟩ | rfl := hw
        · obtain ⟨ψ, hψ', c, rfl⟩ := (hD2 w).1 hw
          refine ⟨ψ, hψ', c, ?_⟩
          rw [update_of_ne]
          rintro rfl
          cases c
          exacts [(hdc hφ).1 h1 ⟨rfl, rfl⟩, (hdc hφ).1 h2 ⟨rfl, rfl⟩]
        · exact ⟨φ, hφ, false, by rw [update_self]⟩
      · exact ⟨φ, hφ, true, by rw [update_self]⟩
    · rintro ⟨ψ, hψ', c, rfl⟩
      by_cases h1 : ψ = φ
      · subst h1
        rw [update_self]
        cases c
        · exact Or.inl ⟨by rw [hT₁]; exact Or.inr rfl, (hdc hφ).2 fun h => Bool.false_ne_true h.2⟩
        · exact Or.inr rfl
      · rw [update_of_ne h1]
        refine Or.inl ⟨?_, (hdc hψ').2 fun h => h1 h.1⟩
        rw [hT₁]
        exact Or.inl ⟨(hD2 _).2 ⟨ψ, hψ', c, rfl⟩, (hdc hψ').2 fun h => h1 h.1⟩

/-- The strands that run through finitely many 1-handles are turned up. -/
theorem exists_hasValue_of_isCrossed (hg : V.IsStraight (cutRadius fun _ => 1) g)
    {a : Combination s t} (ha : V.HasValue (cutRadius fun _ => 1) g a) {S : Set AttachingMap}
    (hS : S.Finite) (h : ∀ φ ∈ S, V.IsCrossed g φ) :
    ∃ f, IsIsotopyEnd (𝓡 3) univ f ∧ V.IsStraight (cutRadius fun _ => 1) (fun i => f ∘ g i) ∧
      V.HasValue (cutRadius fun _ => 1) (fun i => f ∘ g i) a ∧
      (∀ φ ∈ S, ∀ e, V.legs (cutRadius fun _ => 1) (fun i => f ∘ g i) φ e false = ∅) ∧
      ∀ ψ ∈ V.region.feet, ψ ∉ S → ∀ e, ∀ v ∈ closedBall (0 : Space) 2, ∀ τ ν,
        (V.region.IsFrame (ψ e) (fun i => f ∘ g i) v τ ν ↔ V.region.IsFrame (ψ e) g v τ ν) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨id, .id univ, hg, ha, by simp, fun _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | @insert φ S hφ _ ih =>
    obtain ⟨f, hf, hs, hv, hl, hψ⟩ := ih fun φ hφ => h φ (Or.inr hφ)
    have h1 := h φ (Or.inl rfl)
    obtain ⟨f', hf', hs', hv', hl', hψ'⟩ :=
      (h1.congr (hψ φ (V.mem_feet h1.mem) hφ)).exists_hasValue hs hv
    refine ⟨f' ∘ f, (hf'.comp hf).mono (subset_univ _), hs', hv', ?_, fun ψ hψF hψS e v hv τ ν =>
      (hψ' ψ hψF (fun h => hψS (Or.inl h)) e v hv τ ν).trans
        (hψ ψ hψF (fun h => hψS (Or.inr h)) e v hv τ ν)⟩
    rintro ψ (rfl | hψS) e
    · exact hl' e
    · exact (legs_congr (hψ' ψ (V.mem_feet (h ψ (Or.inr hψS)).mem)
        (fun h => hφ (h ▸ hψS)) e) false).trans (hl ψ hψS e)

/-- No legs hang from the feet on the floor. -/
theorem legs_of_mem_standardFeet (hφ : φ ∈ standardFeet s 0) (e : Bool) :
    V.legs ρ g φ e false = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro v ⟨-, hv, τ, ν, hf⟩
  obtain ⟨i, -, rfl⟩ := hφ
  have h1 := V.mem_region_carrier.1 (Region.IsFrame.apply (a := id) (f := standardFoot i 0 e) hf
    (contDiff_standardFoot i 0 e)).mem_outside.1
  rw [standardFoot_apply_two] at h1
  simp only [outward, Bool.false_eq_true, if_false] at hv
  linarith

/-- No legs hang from the standing handles of a row. -/
theorem legs_of_followsRow {r m i : ℕ} {k : ℕ → ℕ} {z : ℝ}
    (h : FollowsRow (V.IsPicturePoint (cutRadius fun _ => 1) g) r m k z) (hi : i < m)
    (hφ : standardFoot (r + i) (z + 1 / 2) ∈ V.region.feet) (e : Bool) :
    V.legs (cutRadius fun _ => 1) g (standardFoot (r + i) (z + 1 / 2)) e false = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro v ⟨hv, hv', hf⟩
  rw [cutRadius_one] at hv
  have h1 : standardFoot (r + i) (z + 1 / 2) = rowHandle r z (r + i) := by
    rw [rowHandle, rowLift, if_neg (by omega)]
  obtain ⟨τ, ν, h2⟩ := (exists_isPicturePoint_iff hφ hv).2 (Or.inl hf)
  rw [h1] at h2
  obtain ⟨top, h3⟩ := (rowHandle_mem_rowLegs_iff (by omega) (hv.trans_le one_le_two)).1
    (h.of_point _ τ ν h2 (abs_rowHandle_sub_le (hv.trans_le one_le_two))).1
  obtain rfl := eq_of_outward_mul_pos hv' h3.2.1
  obtain ⟨-, -, j, hj, -⟩ := h3
  simp [legNumber] at hj

/-- **Legs from below in a stack.**  The strands that enter the 1-handles of the seam from below are
turned to the upper sides of the coupons, and the value does not change. -/
theorem HasLegs.exists_isStraightUp_stack {u n' m m' : ℕ} {k k' : ℕ → ℕ} {w w' : ℝ}
    {V : OneHandlebody s t} {V' : OneHandlebody t u} {b : Fin n → ℝ × ℝ → V.region.Front}
    {b' : Fin n' → ℝ × ℝ → V'.region.Front}
    (h : V.HasLegs m k w b) (h' : V'.HasLegs m' k' w' b') {a : Combination s u}
    (ha : (V.stack V').HasValue (cutRadius fun _ => 1) (stackBands b b') a) :
    ∃ f, IsIsotopyEnd (𝓡 3) univ f ∧
      (V.stack V').IsStraightUp (fun i => f ∘ stackBands b b' i) 1 ∧
      (V.stack V').HasValue (cutRadius fun _ => 1) (fun i => f ∘ stackBands b b' i) a := by
  obtain ⟨f, hf, hs, hv, hl, hψ⟩ := exists_hasValue_of_isCrossed (h.isStraight_stack h') ha
    (S := standardFeet t V.height) (((finite_Iio t).image fun i => standardFoot i V.height).subset
      fun _ ⟨i, hi, hφ⟩ => ⟨i, hi, hφ.symm⟩) (by
        rintro _ ⟨i, hi, rfl⟩
        exact h.isCrossed_stack h' hi)
  refine ⟨f, hf, ⟨hs, fun φ hφ e => ?_⟩, hv⟩
  have hφ' : φ ∈ (V.stack V').region.feet := Or.inl hφ
  by_cases hS : φ ∈ standardFeet t V.height
  · exact hl φ hS e
  rw [legs_congr (hψ φ hφ' hS e)]
  obtain hφ | (hφ | hφ) | ⟨φ, hφ, rfl⟩ := hφ
  · exact legs_of_mem_standardFeet hφ e
  · rw [h.handles_eq] at hφ
    obtain ⟨i, hi, rfl⟩ := hφ
    have h1 := legs_of_followsRow (h.stack_followsRow h' k).1 hi
    rw [zero_add] at h1
    exact h1 hφ' e
  · exact absurd hφ hS
  · rw [h'.handles_eq] at hφ
    obtain ⟨i, hi, rfl⟩ := hφ
    have h1 := legs_of_followsRow (h.stack_followsRow h' k).2.1 hi
    have h2 := raise_standardFoot V.height (t + i) (1 / 2)
    rw [add_comm (1 / 2)] at h2
    rw [← h2] at h1
    exact h1 hφ' e

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
