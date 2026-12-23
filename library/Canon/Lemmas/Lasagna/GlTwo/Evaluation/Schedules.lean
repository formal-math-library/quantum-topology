/-
Existence of schedules and of moving heights in the caps.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Independence

/-!
# Existence of schedules

Above a level of a set of points and below a height past all points the caps can be met in the
order of the heights of the points, each at a good height.  Along a path of parameters that rests
near the ends all caps contain the heights a little above their points.

## Main results

* `CappedSystem.exists_isSchedule`: schedules exist.
* `CappedSystem.exists_margin`: a common margin in the caps along a path.
* `CappedSystem.IsSchedule.sum_eq`: the degrees along a schedule add up to those of its set.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  {X : CappedSystem P ι} {p : P} {a a' : ι → ℝ}

/-- A schedule only sees the heights of its points. -/
theorem IsSchedule.congr_heights : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ},
    X.IsSchedule p a J t l τ → (∀ i ∈ l, a i = a' i) → X.IsSchedule p a' J t l τ
  | _, _, [], _, hs, _ => hs
  | J, t, i :: l, τ, hs, he => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs
    rw [he i List.mem_cons_self] at h₂ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, congr_heights h₆ fun j hj => he j (List.mem_cons_of_mem i hj)⟩

/-- The degrees along a schedule add up to those of its set. -/
theorem IsSchedule.sum_eq {J : Finset ι} {t τ : ℝ} {l : List ι} (hs : X.IsSchedule p a J t l τ)
    (d : ι → ℤ) : (l.map d).sum = ∑ i ∈ J, d i := by
  rw [← hs.toFinset_eq.2, List.sum_toFinset d hs.nodup]

variable (X)

/-- **Schedules exist**, with all heights in the caps of their points. -/
theorem exists_isSchedule [Fintype ι] [FiniteDimensional ℝ P] {τ : ℝ}
    (hτ : X.IsLevel ∅ (p, τ)) : ∀ (J : Finset ι) {t : ℝ}, X.IsLevel J (p, t) → t < τ →
      ∃ a l, X.IsSchedule p a J t l τ ∧ ∀ i, (p, a i) ∈ (X.sect i).dom := by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro t ht htτ
    rcases J.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun i => X.height i p + X.cap i p / 2, [], ⟨rfl, htτ.le, ht, hτ⟩, fun i => ?_⟩
      rw [X.dom_sect']
      exact ⟨by linarith [X.cap_pos' i p], by linarith [X.cap_pos' i p]⟩
    obtain ⟨m, hm, hmin⟩ := J.exists_min_image (fun i => X.height i p) hne
    have hJ := (X.dom_family' J _).1 ht.mem
    have htop := ((X.dom_family' ∅ _).1 hτ.mem).2
    obtain ⟨j, hj, hjmin⟩ := J.exists_min_image (fun i => X.height i p + X.cap i p) hne
    have hlo : max t (X.height m p) < min τ (X.height j p + X.cap j p) := by
      refine max_lt (lt_min htτ (hJ.1 j hj)) (lt_min (htop m (by simp)) ?_)
      linarith [hmin j hj, X.cap_pos' j p]
    obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ := X.exists_isGood p hlo
    obtain ⟨htu, hmu⟩ := max_lt_iff.1 hu₁
    obtain ⟨huτ, huj⟩ := lt_min_iff.1 hu₂
    have hJu : X.IsLevel J (p, u) := X.isLevel_of_isGood hu <| (X.dom_family' J _).2
      ⟨fun i hi => huj.trans_le (hjmin i hi), fun i hi => (hJ.2 i hi).trans htu⟩
    have hd : (p, u) ∈ (X.sect m).dom := by
      rw [X.dom_sect']
      exact ⟨hmu, huj.trans_le (hjmin m hm)⟩
    obtain ⟨a, l, hl, ha⟩ := ih _ (Finset.erase_ssubset hm) (hJu.erase hm hd) huτ
    have hml : m ∉ l := fun h => Finset.notMem_erase m J ((hl.mem_iff m).1 h)
    refine ⟨Function.update a m u, m :: l, ⟨hm, ?_, ht, ?_, ?_, ?_⟩, fun i => ?_⟩
    · simpa using htu.le
    · simpa using hJu
    · simpa using hd
    · simpa using hl.congr_heights fun i hi =>
        (Function.update_of_ne (show i ≠ m from fun h => hml (h ▸ hi)) u a).symm
    · by_cases him : i = m
      · subst him
        simpa using hd
      · simpa [Function.update_of_ne him] using ha i

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A rested path takes all its values in the unit interval of times. -/
theorem exists_mem_Icc_eq {c : ℝ → P}
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) (u : ℝ) :
    ∃ u' ∈ Icc (0 : ℝ) 1, c u = c u' := by
  obtain ⟨ε, hε, h0, h1⟩ := hrest
  rcases lt_or_ge u 0 with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h0 u (h.trans hε)⟩
  rcases lt_or_ge 1 u with h' | h'
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h1 u ((sub_lt_self 1 hε).trans h')⟩
  exact ⟨u, ⟨h, h'⟩, rfl⟩

/-- **A common margin in the caps along a path.** -/
theorem exists_margin [Finite ι] {c : ℝ → P} (hc : Continuous c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) :
    ∃ η > 0, ∀ i u, η < X.cap i (c u) := by
  have hev : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ u, η < X.cap i (c u) := by
    intro i
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      (nonempty_Icc.2 zero_le_one) ((X.cap_continuous' i).comp hc).continuousOn
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (X.cap_pos' i (c u₀)))] with η (hη : η < _) u
    obtain ⟨u', hu', e⟩ := exists_mem_Icc_eq hrest u
    rw [e]
    exact hη.trans_le (hmin hu')
  obtain ⟨η, hη, hpos⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  exact ⟨η, hpos, hη⟩

/-- The heights a margin above the points form rested paths in the caps. -/
theorem isTransversal_margin {c : ℝ → P} (hc : ContDiff ℝ ∞ c)
    (hrest : ∃ ε > 0, (∀ u < ε, c u = c 0) ∧ ∀ u > 1 - ε, c u = c 1) {η : ℝ} (hη : 0 < η)
    (h : ∀ i u, η < X.cap i (c u)) (i : ι) :
    (X.sect i).IsTransversal fun u => (c u, X.height i (c u) + η) := by
  obtain ⟨ε, hε, h0, h1⟩ := hrest
  refine X.isTransversal_sect (hc.prodMk (((X.height_contDiff' i).comp hc).add contDiff_const))
    ⟨ε, hε, fun u hu => by rw [h0 u hu], fun u hu => by rw [h1 u hu]⟩ fun u => ?_
  rw [X.dom_sect']
  exact ⟨lt_add_of_pos_right _ hη, by linarith [h i u]⟩

end Lasagna.GlTwo.CappedSystem

end
