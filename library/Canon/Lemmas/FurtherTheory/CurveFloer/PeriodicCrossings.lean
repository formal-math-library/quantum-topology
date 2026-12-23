/-
The crossings of two lifted lines with a common period form a periodic walk.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicLunes
import Canon.Lemmas.FurtherTheory.CurveFloer.LiftedBigon
import Canon.Lemmas.FurtherTheory.CurveFloer.PeriodicLine

/-!
# The periodic walk of a class with a fixing shift

If a shift `a` of the parameters fixes the label `g`, the line of the second lift in the chart of
the first is periodic, so the crossings with label `g` are numbered by the integers, increasing in
the second parameter if `a.2` is positive and decreasing otherwise, and their places measured by
`a.1` form a periodic walk whose lunes are the bigons.

## Main results

* `FurtherTheory.CurveFloer.LiftedPair.exists_periodicWalk`: the walk.
-/

open Complex Set
open BorderedFloer BorderedFloer.CurveFloer
open scoped ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

/-- A periodic walk read backwards from the time one and reflected is periodic. -/
theorem isPeriodicWalk_neg_comp_one_sub {v : ℤ → ℝ} {p : ℕ} (hv : IsPeriodicWalk v p) :
    IsPeriodicWalk (fun t => -v (1 - t)) p where
  pos := hv.pos
  add_period t := by
    have h := hv.add_period (1 - (t + 2 * p))
    rw [show 1 - (t + 2 * (p : ℤ)) + 2 * p = 1 - t by ring] at h
    linarith
  injective s t h := by
    have := hv.injective (neg_injective h)
    omega
  noncrossing s t hst he := by
    have h := hv.noncrossing (-s) (-t) (by omega) (by
      rw [Int.even_iff] at he ⊢
      omega)
    simp only [neg_mem_uIoo_neg]
    rw [show 1 - (s + 1) = -s by ring, show 1 - (t + 1) = -t by ring,
      show 1 - s = -s + 1 by ring, show 1 - t = -t + 1 by ring]
    exact h.symm

namespace LiftedPair


variable {γ γ' : ℝ → ℝ × ℝ} {L : LiftedPair γ γ'} {g : FreeGroup (Fin 2)}

/-- For a numbering `S` of the crossings of the line whose stretches in both directions are walks
with the steps from even numbers above, bigons are lunes between numbers. -/
theorem isBigon_iff_luneBetween {Φ : DiscChart L.period₁} (h : ContDiff ℝ ∞ γ)
    (h' : ContDiff ℝ ∞ γ') (hd' : ∀ t, deriv γ' t ≠ 0) (htr : IsTransverse γ γ')
    (hinj : Function.Injective L.lift₂) (haxis : ∀ t, Φ.toFun (L.lift₁ t) = (t, 0))
    {S : ℤ → ℝ} (hmem : ∀ t, ((L.otherLine Φ g (S t)).1, S t) ∈ L.liftCrossings g)
    (hfwd : ∀ (c : ℤ) (j : ℕ), IsCrossingWalk
      (fun τ => equivRealProdCLM.symm (L.otherLine Φ g τ)) (fun k : ℕ => S (c + k))
      (fun k => decide (Even (c + k))) 0 j)
    (hbwd : ∀ (c : ℤ) (j : ℕ), IsCrossingWalk
      (fun τ => equivRealProdCLM.symm (L.otherLine Φ g τ)) (fun k : ℕ => S (c - k))
      (fun k => !decide (Even (c - k))) 0 j)
    {A : ℝ} (hA : 0 < A) (t t' : ℤ) :
    IsBigon γ γ' (L.otherLine Φ g (S t)).1 (L.otherLine Φ g (S t')).1 (S t) (S t') ↔
      LuneBetween (fun k => (L.otherLine Φ g (S k)).1 / A) t t' := by
  have hscale : ∀ (u : ℕ → ℝ) (up : Bool) (n : ℕ),
      IsLune (fun k => u k / A) up 0 n ↔ IsLune u up 0 n := fun u up n => by
    refine ⟨fun hl => ?_, fun hl => hl.map_strictMono (f := fun v => v / A)
      fun v v' e => div_lt_div_of_pos_right e hA⟩
    have := hl.map_strictMono (f := fun v => v * A) fun v v' e => mul_lt_mul_of_pos_right e hA
    simpa [Function.comp_def, div_mul_cancel₀ _ hA.ne'] using this
  constructor
  · intro hb
    have hne : t ≠ t' := fun e =>
      snd_ne_of_isBigon h h' htr hinj haxis (hmem t) (y := (_, S t')) hb (by rw [e])
    rcases hne.lt_or_gt with hlt | hlt
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t' = t + n := ⟨(t' - t).toNat, by omega⟩
      refine ⟨n, .inl ⟨rfl, (hscale _ _ _).2 ?_⟩⟩
      simpa using (isBigon_iff_isLune h h' hd' htr hinj haxis (hmem t) (hmem (t + n))
        (by omega : 0 < n) (hfwd t n) (by simp) (by simp)).1 hb
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, t' = t - n := ⟨(t - t').toNat, by omega⟩
      refine ⟨n, .inr ⟨rfl, (hscale _ _ _).2 ?_⟩⟩
      simpa using (isBigon_iff_isLune h h' hd' htr hinj haxis (hmem t) (hmem (t - n))
        (by omega : 0 < n) (hbwd t n) (by simp) (by simp)).1 hb
  · rintro ⟨n, ⟨rfl, hl⟩ | ⟨rfl, hl⟩⟩
    · exact (isBigon_iff_isLune h h' hd' htr hinj haxis (hmem t) (hmem (t + n)) hl.lt (hfwd t n)
        (by simp) (by simp)).2 (by simpa using (hscale _ _ _).1 hl)
    · exact (isBigon_iff_isLune h h' hd' htr hinj haxis (hmem t) (hmem (t - n)) hl.lt (hbwd t n)
        (by simp) (by simp)).2 (by simpa using (hscale _ _ _).1 hl)

/-- The crossings with a label that a shift fixes form a periodic walk whose lunes are the
bigons. -/
theorem exists_periodicWalk (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (hd : ∀ t, deriv γ t ≠ 0) (hd' : ∀ t, deriv γ' t ≠ 0) (htr : IsTransverse γ γ')
    (hinj₁ : Function.Injective L.lift₁) (hinj₂ : Function.Injective L.lift₂)
    (hW : L.period₁ ≠ 1) {a : ℤ × ℤ} (ha₁ : 0 < a.1) (ha₂ : a.2 ≠ 0) (ha : a ∈ L.fixer g)
    (hne : (L.liftCrossings g).Nonempty) :
    ∃ (p : ℕ) (w : ℤ → ℝ) (z : ℤ ≃ L.liftCrossings g), IsPeriodicWalk w p ∧
      (∀ t, (z (t + 2 * p) : ℝ × ℝ) = (z t : ℝ × ℝ) + latticePoint a) ∧
      ∀ t t', IsBigon γ γ' (z t : ℝ × ℝ).1 (z t' : ℝ × ℝ).1 (z t : ℝ × ℝ).2 (z t' : ℝ × ℝ).2 ↔
        LuneBetween w t t' := by
  obtain ⟨Φ, haxis⟩ := L.exists_axisChart h hd hW hinj₁
  set ℓ : ℝ → ℂ := fun τ => equivRealProdCLM.symm (L.otherLine Φ g τ) with hℓdef
  have hℓ : IsTransverseLine ℓ := isTransverseLine_otherLine h h' hd' htr hinj₂ haxis
  have hre : ∀ τ, (ℓ τ).re = (L.otherLine Φ g τ).1 := fun τ => by simp [hℓdef]
  have him : ∀ τ, (ℓ τ).im = (L.otherLine Φ g τ).2 := fun τ => by simp [hℓdef]
  have hA : (0 : ℝ) < a.1 := by exact_mod_cast ha₁
  have hshift : ∀ τ, ℓ (τ + a.2) = ℓ τ + (a.1 : ℝ) := fun τ => by
    refine Complex.ext ?_ ?_ <;> simp [hℓdef, L.otherLine_add ha τ]
  obtain ⟨x₀, hx₀⟩ := hne
  have h₀ : (ℓ x₀.2).im = 0 := by rw [him, (L.mem_liftCrossings_iff_otherLine haxis).1 hx₀]
  have key : ∀ (S : ℤ → ℝ) (p : ℕ), Function.Injective S → range S = {τ | (ℓ τ).im = 0} →
      (∀ t, S (t + 2 * p) = S t + a.2) →
      (∀ (c : ℤ) (j : ℕ), IsCrossingWalk ℓ (fun k : ℕ => S (c + k))
        (fun k => decide (Even (c + k))) 0 j) →
      (∀ (c : ℤ) (j : ℕ), IsCrossingWalk ℓ (fun k : ℕ => S (c - k))
        (fun k => !decide (Even (c - k))) 0 j) →
      IsPeriodicWalk (fun t => (ℓ (S t)).re / a.1) p →
      ∃ (p : ℕ) (w : ℤ → ℝ) (z : ℤ ≃ L.liftCrossings g), IsPeriodicWalk w p ∧
        (∀ t, (z (t + 2 * p) : ℝ × ℝ) = (z t : ℝ × ℝ) + latticePoint a) ∧
        ∀ t t', IsBigon γ γ' (z t : ℝ × ℝ).1 (z t' : ℝ × ℝ).1 (z t : ℝ × ℝ).2
          (z t' : ℝ × ℝ).2 ↔ LuneBetween w t t' := by
    intro S p hSinj hSrange hSper hfwd hbwd hw
    have hzero : ∀ t, (L.otherLine Φ g (S t)).2 = 0 := fun t =>
      (him _).symm.trans (hSrange.subset (mem_range_self t))
    have hmem : ∀ t, ((L.otherLine Φ g (S t)).1, S t) ∈ L.liftCrossings g := fun t =>
      (L.mem_liftCrossings_iff_otherLine haxis).2 (Prod.ext rfl (hzero t))
    have hbij : Function.Bijective fun t => (⟨_, hmem t⟩ : L.liftCrossings g) := by
      refine ⟨fun s t e => hSinj (congrArg (fun q : L.liftCrossings g => (q : ℝ × ℝ).2) e),
        fun ⟨x, hx⟩ => ?_⟩
      have e := (L.mem_liftCrossings_iff_otherLine haxis).1 hx
      obtain ⟨t, ht⟩ := hSrange.superset (show (ℓ x.2).im = 0 by rw [him, e])
      exact ⟨t, Subtype.ext (Prod.ext (by simp [ht, e]) ht)⟩
    refine ⟨p, _, Equiv.ofBijective _ hbij, hw, fun t => ?_, fun t t' => ?_⟩
    · refine Prod.ext ?_ ?_
      · show (L.otherLine Φ g (S (t + 2 * p))).1 = (L.otherLine Φ g (S t)).1 + (a.1 : ℝ)
        rw [hSper, L.otherLine_add ha]
        rfl
      · show S (t + 2 * p) = S t + (a.2 : ℝ)
        exact hSper t
    · simp only [hre]
      exact isBigon_iff_luneBetween h h' hd' htr hinj₂ haxis hmem hfwd hbwd hA t t'
  rcases lt_or_gt_of_ne ha₂ with hneg | hpos
  · have hn : (0 : ℝ) < -(a.2 : ℝ) := by exact_mod_cast neg_pos.2 hneg
    have hper : ∀ τ, ℓ (τ + -(a.2 : ℝ)) = ℓ τ + ((-(a.1 : ℝ) : ℝ) : ℂ) := fun τ => by
      have e := hshift (τ + -(a.2 : ℝ))
      rw [add_assoc, neg_add_cancel, add_zero] at e
      rw [e]
      push_cast
      ring
    obtain ⟨T, p, hT⟩ := exists_lineEnumeration hℓ hn hper h₀
    refine key (fun t => T (1 - t)) p (hT.strictMono.injective.comp fun s t e => by
      simpa using e) ?_ (fun t => ?_) (fun c j => ?_) (fun c j => ?_) ?_
    · rw [← hT.range_eq]
      exact (Equiv.subLeft (1 : ℤ)).surjective.range_comp T
    · have := hT.add_period (1 - (t + 2 * p))
      rw [show 1 - (t + 2 * (p : ℤ)) + 2 * p = 1 - t by ring] at this
      simp only [this]
      ring
    · rw [show (fun k : ℕ => (fun t => T (1 - t)) (c + k)) = fun k : ℕ => T (1 - c - k) from
          funext fun k => congrArg T (by ring),
        show (fun k : ℕ => decide (Even (c + k))) =
            fun k : ℕ => decide (Even (1 - c - (k : ℤ) - 1)) from
          funext fun k => decide_eq_decide.2 (by simp only [Int.even_iff]; omega)]
      exact hT.isCrossingWalk_backwards (1 - c) j
    · rw [show (fun k : ℕ => (fun t => T (1 - t)) (c - k)) = fun k : ℕ => T (1 - c + k) from
          funext fun k => congrArg T (by ring),
        show (fun k : ℕ => !decide (Even (c - k))) =
            fun k : ℕ => decide (Even (1 - c + (k : ℤ))) from
          funext fun k => by
            rw [← decide_not]
            exact decide_eq_decide.2 (by simp only [Int.even_iff]; omega)]
      exact hT.isCrossingWalk (1 - c) j
    · simpa [div_neg] using
        isPeriodicWalk_neg_comp_one_sub (hT.isPeriodicWalk hℓ hper (neg_ne_zero.2 hA.ne'))
  · obtain ⟨T, p, hT⟩ := exists_lineEnumeration hℓ (by exact_mod_cast hpos) hshift h₀
    refine key T p hT.strictMono.injective hT.range_eq hT.add_period hT.isCrossingWalk
      (fun c j => ?_) (hT.isPeriodicWalk hℓ hshift hA.ne')
    rw [show (fun k : ℕ => !decide (Even (c - k))) =
        fun k : ℕ => decide (Even (c - (k : ℤ) - 1)) from
      funext fun k => by
        rw [← decide_not]
        exact decide_eq_decide.2 (by simp only [Int.even_iff]; omega)]
    exact hT.isCrossingWalk_backwards c j

end LiftedPair

end FurtherTheory.CurveFloer
