/-
Invariant means on groups from finitely additive measures.
-/
import Canon.Lemmas.Links2.InvariantMean.Real
import Mathlib.MeasureTheory.Group.FoelnerFilter
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.FinMeasAdditive

/-!
# Invariant means and finitely additive measures

An invariant mean measures the subsets of a group by the means of their indicator functions. This is
a finitely additive probability, defined on all subsets and invariant under left translations.
Conversely such a measure integrates the functions with finitely many values, and the bounded
functions are their uniform limits.

## Main results

* `Published2.isAmenable_iff_exists_measure`: amenable groups in terms of finitely additive measures.
* `Published2.isAmenable_of_isFoelner`: a group with Følner sets is amenable.
-/

open MeasureTheory
open scoped ENNReal lp ComplexOrder Pointwise

namespace Published2

variable {Γ : Type*} [Group Γ]

/-- An amenable group has a finitely additive probability, defined on all its subsets, that is
invariant under left translations. -/
theorem IsAmenable.exists_measure (hΓ : IsAmenable Γ) : ∃ μ : Set Γ → ℝ≥0∞, μ Set.univ = 1 ∧
    (∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T) ∧ ∀ (g : Γ) (S : Set Γ), μ (g • S) = μ S := by
  obtain ⟨m, hm⟩ := hΓ
  let χ (S : Set Γ) : ℓ^∞(Γ, ℂ) := boundedFunction (S.indicator 1) 1 fun x => by
    by_cases h : x ∈ S <;> simp [h]
  have h0 (S : Set Γ) : 0 ≤ (m (χ S)).re := (Complex.le_def.1 (hm.nonneg (χ S) fun x => by
    by_cases h : x ∈ S <;> simp [χ, h])).1
  refine ⟨fun S => ENNReal.ofReal (m (χ S)).re, ?_, fun S T h => ?_, fun g S => ?_⟩
  · have : χ Set.univ = 1 := by
      ext x
      simp [χ]
    simp only [this, hm.map_one, Complex.one_re, ENNReal.ofReal_one]
  · have : χ (S ∪ T) = χ S + χ T := by
      ext x
      change (S ∪ T).indicator (1 : Γ → ℂ) x = S.indicator 1 x + T.indicator 1 x
      rw [Set.indicator_union_of_disjoint h]
    simp only [this, map_add, Complex.add_re, ENNReal.ofReal_add (h0 S) (h0 T)]
  · refine congrArg (fun z : ℂ => ENNReal.ofReal z.re) (hm.map_translate g _ _ fun x => ?_).symm
    have h : g * x ∈ g • S ↔ x ∈ S := Set.smul_mem_smul_set_iff
    by_cases hx : x ∈ S
    · simp [χ, h.2 hx, hx]
    · simp [χ, mt h.1 hx, hx]

/-- A finitely additive probability on all subsets that is invariant under left translations makes a
group amenable. -/
theorem IsAmenable.of_measure (μ : Set Γ → ℝ≥0∞) (h1 : μ Set.univ = 1)
    (h2 : ∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T)
    (h3 : ∀ (g : Γ) (S : Set Γ), μ (g • S) = μ S) : IsAmenable Γ := by
  let _ : MeasurableSpace Γ := ⊤
  have hne (S : Set Γ) : μ S ≠ ∞ := fun h => by
    have := h2 S _ disjoint_compl_right
    rw [Set.union_compl_self, h1, h, top_add] at this
    exact ENNReal.one_ne_top this
  -- the integral of a function with finitely many values
  let T (S : Set Γ) : ℝ →L[ℝ] ℝ := (μ S).toReal • .id ℝ ℝ
  have hT : FinMeasAdditive (0 : Measure Γ) T := fun S S' _ _ _ _ h => by
    simp only [T, h2 S S' h, ENNReal.toReal_add (hne S) (hne S'), add_smul]
  let J (f : SimpleFunc Γ ℝ) : ℝ := f.setToSimpleFunc T
  have hadd (f g : SimpleFunc Γ ℝ) : J (f + g) = J f + J g :=
    SimpleFunc.setToSimpleFunc_add T hT integrable_zero_measure integrable_zero_measure
  have hconst (c : ℝ) : J (.const Γ c) = c := by
    simp [J, SimpleFunc.setToSimpleFunc_const T hT.map_empty_eq_zero, T, h1]
  have hmono (f g : SimpleFunc Γ ℝ) (c : ℝ) (h : ∀ a, f a ≤ g a + c) : J f ≤ J g + c := by
    rw [← hconst c, ← hadd]
    exact SimpleFunc.setToSimpleFunc_mono hT (fun S _ _ x hx => mul_nonneg ENNReal.toReal_nonneg hx)
      integrable_zero_measure integrable_zero_measure h
  -- the integral of a function that is close to such functions
  have hL (x : Γ → ℝ) : ∃ l : ℝ, ∀ (f : SimpleFunc Γ ℝ) (c : ℝ), (∀ a, |f a - x a| ≤ c) →
      |J f - l| ≤ c := by
    by_cases h : ∃ (f : SimpleFunc Γ ℝ) (c : ℝ), ∀ a, |f a - x a| ≤ c
    · obtain ⟨f₀, c₀, h₀⟩ := h
      obtain ⟨l, hl, hl'⟩ := exists_between_of_forall_le
        (s := {y | ∃ (f : SimpleFunc Γ ℝ) (c : ℝ), (∀ a, |f a - x a| ≤ c) ∧ J f - c = y})
        (t := {y | ∃ (f : SimpleFunc Γ ℝ) (c : ℝ), (∀ a, |f a - x a| ≤ c) ∧ J f + c = y})
        ⟨_, f₀, c₀, h₀, rfl⟩ ⟨_, f₀, c₀, h₀, rfl⟩ (by
          rintro _ ⟨f, c, h, rfl⟩ _ ⟨g, d, h', rfl⟩
          have := hmono f g (c + d) fun a => by
            linarith [(abs_le.1 (h a)).2, (abs_le.1 (h' a)).1]
          linarith)
      refine ⟨l, fun f c h => abs_le.2 ⟨?_, ?_⟩⟩
      · linarith [hl' ⟨f, c, h, rfl⟩]
      · linarith [hl ⟨f, c, h, rfl⟩]
    · exact ⟨0, fun f c h' => (h ⟨f, c, h'⟩).elim⟩
  choose L hL using hL
  have happrox (x : Γ → ℝ) (hx : ∃ C, ∀ a, |x a| ≤ C) {ε : ℝ} (hε : 0 < ε) :
      ∃ f : SimpleFunc Γ ℝ, ∀ a, |f a - x a| ≤ ε := by
    obtain ⟨C, hC⟩ := hx
    refine ⟨⟨fun a => ⌊x a / ε⌋ * ε, fun _ => trivial,
      ((Set.finite_Icc ⌊-C / ε⌋ ⌊C / ε⌋).image fun k : ℤ => (k : ℝ) * ε).subset ?_⟩, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      refine ⟨_, ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩, rfl⟩
      · exact div_le_div_of_nonneg_right (abs_le.1 (hC a)).1 hε.le
      · exact div_le_div_of_nonneg_right (abs_le.1 (hC a)).2 hε.le
    · have h1 := (le_div_iff₀ hε).1 (Int.floor_le (x a / ε))
      have h2 := (div_lt_iff₀ hε).1 (Int.lt_floor_add_one (x a / ε))
      change |⌊x a / ε⌋ * ε - x a| ≤ ε
      rw [abs_le]
      constructor <;> linarith
  refine .of_real L (fun x C hC => ?_) (fun c => ?_) (fun x y hx hy => ?_) fun g x hx => ?_
  · have := hL x (.const Γ 0) C fun a => by simpa using hC a
    rwa [hconst, zero_sub, abs_neg] at this
  · have := hL (fun _ => c) (.const Γ c) 0 fun a => by simp
    rw [hconst] at this
    linarith [abs_nonpos_iff.1 this]
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨f, hf⟩ := happrox x hx (by positivity : 0 < ε / 4)
    obtain ⟨g, hg⟩ := happrox y hy (by positivity : 0 < ε / 4)
    have h1 := abs_le.1 (hL _ f _ hf)
    have h2 := abs_le.1 (hL _ g _ hg)
    have h3 := abs_le.1 (hL (fun a => x a + y a) (f + g) (ε / 2) fun a => by
      have h1 := abs_le.1 (hf a)
      have h2 := abs_le.1 (hg a)
      rw [SimpleFunc.coe_add, Pi.add_apply, abs_le]
      constructor <;> linarith)
    rw [hadd] at h3
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨f, hf⟩ := happrox x hx (by positivity : 0 < ε / 2)
    let f' : SimpleFunc Γ ℝ := f.comp (g * ·) measurable_from_top
    have h1 := abs_le.1 (hL _ f _ hf)
    have h2 := abs_le.1 (hL (fun a => x (g * a)) f' (ε / 2) fun a => hf (g * a))
    have h3 : J f' = J f := by
      have hr : f'.range = f.range := by
        ext y
        simp only [f', SimpleFunc.mem_range, SimpleFunc.coe_comp,
          (Group.mulLeft_bijective g).surjective.range_comp]
      change ∑ y ∈ f'.range, _ = ∑ y ∈ f.range, _
      rw [hr]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : f' ⁻¹' {y} = g⁻¹ • (f ⁻¹' {y}) := by
        ext a
        simp [f', Set.mem_smul_set_iff_inv_smul_mem]
      simp only [T, this, h3]
    rw [h3] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

/-- **Amenable groups and finitely additive measures.** A group is amenable exactly when all its
subsets can be measured by a finitely additive probability that is invariant under left
translations. -/
theorem isAmenable_iff_exists_measure : IsAmenable Γ ↔ ∃ μ : Set Γ → ℝ≥0∞, μ Set.univ = 1 ∧
    (∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T) ∧ ∀ (g : Γ) (S : Set Γ), μ (g • S) = μ S :=
  ⟨fun h => h.exists_measure, fun ⟨μ, h1, h2, h3⟩ => .of_measure μ h1 h2 h3⟩

/-- A group with Følner sets is amenable. -/
theorem isAmenable_of_isFoelner {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Set Γ}
    (h : letI : MeasurableSpace Γ := ⊤; IsFoelner Γ Measure.count l F) : IsAmenable Γ := by
  let _ : MeasurableSpace Γ := ⊤
  have : MeasurableSingletonClass Γ := ⟨fun _ => trivial⟩
  obtain ⟨μ, h1, h2, h3⟩ := h.amenable
  exact .of_measure μ h1 (fun S T hST => h2 S T trivial hST) h3

end Published2
