/-
The quadruple of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# The quadruple of the twisted surgery triangle

In a twisted system the lower circles, the two upper families and the cores have no point on
three of them, so with a basepoint off them they are a quadruple.  The segment of the radius of
the longitude between the two points beside the meridian, at the heights `-1 / 4` and `1 / 4`,
misses all families but the cores, since the slots lie above that radius and less than a half
turn from it: classes without an edge on the cores have one multiplicity at these two points.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedSystem.families`: the four families.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.quadruple`: the quadruple.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.segment_notMem`: the segment.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.crosses`, `disjoint_three`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

/-- The four families. -/
def families (F : WindingFrame S (t + 1)) (φ : ℝ) (γ δ : Circle → S) :
    Fin 4 → Fin (t + 1) → Circle → S :=
  ![F.lower, shiftedFamily F φ γ, fractionalFamily F δ, F.core]

include D

omit [RiemannSurface S] in
/-- The slots lie off the radius of the longitude and the opposite one. -/
theorem slot_ne_radius {x : ℝ} (hx : x = b ∨ x = b + c) (j k : ℤ) :
    x + slotLevel q ε j ≠ F.s₀ + k * π := by
  intro e
  obtain ⟨h1, h2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  have hx' : F.s₀ < x ∧ x + ε * q < F.s₀ + π := by
    rcases hx with rfl | rfl
    · exact ⟨by linarith [D.radius_lt, D.neg], D.lt_half⟩
    · exact ⟨D.radius_lt, by linarith [D.lt_half, D.neg]⟩
  have hl : ((2 * (j / q) : ℤ) : ℝ) < k := by
    push_cast
    nlinarith [Real.pi_pos]
  have hu : (k : ℝ) < ((2 * (j / q) + 1 : ℤ) : ℝ) := by
    push_cast
    nlinarith [Real.pi_pos]
  have h3 : 2 * (j / q) < k := by exact_mod_cast hl
  have h4 : k < 2 * (j / q) + 1 := by exact_mod_cast hu
  omega

omit [RiemannSurface S] in
/-- The slots lie off the levels of the lower circles. -/
theorem slot_notMem_level (j : ℤ) (i : Fin (t + 1)) :
    b + slotLevel q ε j ∉ F.level F.μ i := by
  intro h
  obtain ⟨k, hk⟩ := D.first.slots j
  refine (D.first.gap.level i _ h (2 * k)).not_gt ?_
  rw [show b + slotLevel q ε j - (F.s₀ + ((2 * k : ℤ) : ℝ) * π) =
    b + slotLevel q ε j - k * (2 * π) - F.s₀ by push_cast; ring]
  exact hk

omit [RiemannSurface S] in
/-- The curve of the first family at a height below the zone of the turns. -/
theorem first_level_middle (l : ℤ) {θ : ℝ} (hθ : θ ≤ 5 / 8) :
    b + turnLevel q n ε l θ = b + slotLevel q ε l := by
  rw [turnLevel_of_le hθ]

omit [RiemannSurface S] in
/-- **The segment between the points beside the meridian** misses the lower circles and both upper
families. -/
theorem segment_notMem {x : ℝ} (hx : |x| ≤ 1 / 4) :
    F.band F.μ (F.s₀, x) ∉
      circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) := by
  have hx1 : |x| < 1 := hx.trans_lt (by norm_num)
  rintro ((h | h) | h)
  · exact F.notMem_lower hx1 h
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective (s := F.s₀) (hx.trans (by norm_num))).1 ⟨u, hu⟩
      rw [D.first_level_middle l (by linarith [(abs_le.1 hx).2])] at hl
      exact D.slot_ne_radius (Or.inl rfl) l 0 (by simpa using hl.symm)
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hj] at hu
      exact hj (F.band_disjoint j F.μ _ _
        (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hx1 hu)
  · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (s := F.s₀) (hx.trans (by norm_num))).1 ⟨u, hu⟩
      rw [twistLevel_middle ⟨(abs_le.1 hx).1, (abs_le.1 hx).2⟩] at hl
      exact D.slot_ne_radius (Or.inr rfl) l (2 * a + 1) (by push_cast; linarith)
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hj] at hu
      exact hj (F.band_disjoint j F.μ _ _
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hx1 hu)

/-- **No point is on three of the families.** -/
theorem disjoint_three (m₀ m₁ m₂ m₃ : Fin (t + 1)) :
    range (F.lower m₀) ∩ range (shiftedFamily F φ γ m₁) ∩ range (fractionalFamily F δ m₂) = ∅ ∧
      range (F.lower m₀) ∩ range (shiftedFamily F φ γ m₁) ∩ range (F.core m₃) = ∅ ∧
      range (F.lower m₀) ∩ range (fractionalFamily F δ m₂) ∩ range (F.core m₃) = ∅ ∧
      range (shiftedFamily F φ γ m₁) ∩ range (fractionalFamily F δ m₂) ∩ range (F.core m₃) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine eq_empty_of_forall_notMem fun x hx => ?_
  · obtain ⟨⟨h0, u, rfl⟩, v, hv⟩ := hx
    obtain ⟨rfl, ⟨hi, s, rfl, -, hs⟩ | ⟨rfl, l, l', θ, hθ, -, hpt⟩⟩ := D.first_second_cases hv.symm
    · rw [shiftedFamily_exp φ γ hi] at h0
      exact D.phase.meet_off m₁ m₀ s hi hs (((F.isRadial m₁).mem_iff m₀ (s, shiftHeight φ s)
        (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num))).1 h0)
    · rw [hpt] at h0
      have := ((F.isRadial F.μ).mem_iff m₀ (_, θ)
        (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)).1 h0
      simp only at this
      rw [D.first_level_middle l (by linarith [hθ.2])] at this
      exact D.slot_notMem_level l m₀ this
  · obtain ⟨⟨h0, u, rfl⟩, v, hv⟩ := hx
    obtain ⟨rfl, ⟨hi, s, rfl, hs, -⟩ | ⟨rfl, l, hl⟩⟩ := D.first_core_cases hv.symm
    · rw [shiftedFamily_exp φ γ hi] at h0
      exact D.phase.zero_off m₁ m₀ s hi hs (((F.isRadial m₁).mem_iff m₀ (s, shiftHeight φ s)
        (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num))).1 h0)
    · rw [← hv, hl] at h0
      exact D.first.free l m₀ (((F.isRadial F.μ).mem_iff m₀ (_, 0) (by simp)).1 h0)
  · obtain ⟨⟨⟨w, hw⟩, u, rfl⟩, v, hv⟩ := hx
    exact D.second.notMem_three hv.symm (hw.trans hv.symm)
  · obtain ⟨⟨⟨u, rfl⟩, w, hw⟩, v, hv⟩ := hx
    obtain ⟨rfl, ⟨hi, s, rfl, hs, -⟩ | ⟨rfl, l, hl⟩⟩ := D.first_core_cases hv.symm
    · obtain ⟨rfl, ⟨-, s', hs', -, hm⟩ | ⟨hμ, -⟩⟩ := D.first_second_cases hw.symm
      · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hs'
        rw [hk, (shiftHeight_spec φ).2.1.int_mul k] at hs
        rw [hs, translateHeight] at hm
        rw [shiftHeight] at hs
        have e := Real.sin_sub (s' + φ) s'
        rw [add_sub_cancel_left, show Real.sin (s' + φ) = 0 by linarith,
          show Real.sin s' = 0 by linarith] at e
        simp only [zero_mul, mul_zero, sub_zero] at e
        exact D.phase.sin_ne e
      · exact hi hμ
    · have h2 := hw.trans hv.symm
      obtain ⟨rfl, -, r, hr, ⟨h, -⟩ | ⟨-, -, l', rfl⟩⟩ :=
        D.second.curve.family_core_cases D.second.strands D.second.frame D.second.injective
          D.second.gap D.second.slots h2
      · obtain ⟨hi, -⟩ := D.first_second_cases hw.symm
        exact h hi.symm
      rw [hr, F.core_exp] at hl
      obtain ⟨-, k, hk⟩ := (F.isBand F.μ).injective (_, 0) (_, 0) (by simp) (by simp) hl
      simp only at hk
      have hz : (0 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
      rw [twistLevel_middle hz, D.first_level_middle l (by norm_num)] at hk
      refine slotLevel_sub_ne_odd D.first.strands.pos D.width_pos
        (by rw [abs_of_neg D.neg]; exact D.spread) l l' (a + k) ?_
      push_cast
      linarith

/-- Any two of the families cross. -/
theorem crosses (i j : Fin 4) (hij : i ≠ j) :
    CurveFamily.Crosses (families F φ γ δ i) (families F φ γ δ j) := by
  have hs : ∀ {a b : Fin (t + 1) → Circle → S}, CurveFamily.Crosses a b →
      CurveFamily.Crosses b a := fun h i j u v e hne => h j i v u e.symm <| by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hne ⊢
    linarith
  have h02 := D.second.curve.crosses_lower_family D.second.strands D.second.frame
    D.second.injective D.second.gap D.second.slots D.second.steep
  have h23 := D.second.curve.crosses_family_core D.second.strands D.second.frame
    D.second.injective D.second.gap D.second.slots
  fin_cases i <;> fin_cases j
  exacts [absurd rfl hij, D.crosses_lower_first, h02, F.crosses_lower_core,
    hs D.crosses_lower_first, absurd rfl hij, D.crosses_first_second, D.crosses_first_core,
    hs h02, hs D.crosses_first_second, absurd rfl hij, h23,
    hs F.crosses_lower_core, hs D.crosses_first_core, hs h23, absurd rfl hij]

/-- The families are curve families. -/
theorem isCurveFamily (i : Fin 4) : CurveFamily.IsCurveFamily (families F φ γ δ i) := by
  fin_cases i
  exacts [F.isCurveFamily_lower, D.isCurveFamily_first,
    D.second.curve.isCurveFamily D.second.strands D.second.frame D.second.injective D.second.gap
      D.second.slots, F.isCurveFamily_core]

/-- **The quadruple** about a basepoint off the four families. -/
def quadruple [Nonempty S] (p : S) (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) :
    MultiDiagram 4 where
  two_le := by norm_num
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  curve := families F φ γ δ
  w := fun _ => p
  curve_isSmoothEmbedding := by
    intro i
    fin_cases i
    exacts [F.lower_isSmoothEmbedding, D.isSmoothEmbedding_first,
      D.second.curve.isSmoothEmbedding_family, F.isSmoothEmbedding_core]
  curve_disjoint := fun i => (D.isCurveFamily i).disjoint
  transverse := fun i j hij m₀ m₁ s u he => D.crosses i j hij m₀ m₁ s u he
  no_triple_point := by
    intro i j l hij hjl hil m₀ m₁ m₂
    refine eq_empty_of_forall_notMem fun x hx => ?_
    -- the three are all but one
    obtain ⟨o, ho⟩ := (by decide : ∀ i j l : Fin 4, i ≠ j → j ≠ l → i ≠ l →
      ∃ o, ∀ k, k ≠ o → k = i ∨ k = j ∨ k = l) i j l hij hjl hil
    have hmem : ∀ k, k ≠ o → ∃ r, x ∈ range (families F φ γ δ k r) := fun k hk => by
      rcases ho k hk with rfl | rfl | rfl
      exacts [⟨m₀, hx.1.1⟩, ⟨m₁, hx.1.2⟩, ⟨m₂, hx.2⟩]
    fin_cases o
    · obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three m₀ a₁ a₂ a₃).2.2.2.subset ⟨⟨h₁, h₂⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three a₀ m₀ a₂ a₃).2.2.1.subset ⟨⟨h₀, h₂⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₃, h₃⟩ := hmem 3 (by decide)
      exact (D.disjoint_three a₀ a₁ m₀ a₃).2.1.subset ⟨⟨h₀, h₁⟩, h₃⟩
    · obtain ⟨a₀, h₀⟩ := hmem 0 (by decide)
      obtain ⟨a₁, h₁⟩ := hmem 1 (by decide)
      obtain ⟨a₂, h₂⟩ := hmem 2 (by decide)
      exact (D.disjoint_three a₀ a₁ a₂ m₀).1.subset ⟨⟨h₀, h₁⟩, h₂⟩
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ i => hp i
  component := by
    intro i x hx
    refine ⟨0, ?_, fun m _ => Subsingleton.elim _ _⟩
    have hC : IsPreconnected (circleSet (families F φ γ δ i))ᶜ := by
      fin_cases i
      exacts [F.lower_isPreconnected, D.preconnected, D.second.preconnected,
        F.core_isPreconnected]
    exact hC.subset_connectedComponentIn hx subset_rfl (hp i)

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

end
