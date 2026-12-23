/-
The fundamental bidifferential of a canonical system of loops is unique.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.SecondKind

/-!
# The fundamental bidifferential

A symmetric bidifferential with a double pole on the diagonal and no other pole is determined by its
periods along the first loops of a canonical system, which need only be known off these loops.

## Main results

* `eq_zero_of_eventually_eq_zero`: the identity theorem for holomorphic forms.
* `eq_of_isSymm_of_hasDoublePole`: uniqueness of the bidifferential.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [ConnectedSpace X]

/-- **The identity theorem.** A holomorphic form which vanishes near a point is zero. -/
theorem eq_zero_of_eventually_eq_zero {η : X → ℂ}
    (hη : ∀ q, AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q)) {p : X}
    (h : ∀ᶠ q in 𝓝 p, η q = 0) : η = 0 := by
  have hθ := isMeromorphicFamily_of_mem (formOf_mem hη)
  have htop : formOrder (formOf η) p = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds ?_)
    have h1 := (chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)
    rw [ContinuousAt, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at h1
    filter_upwards [h1.eventually h, (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)]
      with z h2 h3
    rw [formOf_apply η (chartMem p) h3, h2, zero_mul]
  funext q
  have h1 : formOrder (formOf η) q = ⊤ := by
    by_contra hq
    exact hθ.formOrder_ne_top hq p htop
  have h2 := ((formOf_mem hη (chartMem q) (chartMem q)).1.analyticAt
    ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {chartAt ℂ q q}ᶜ))
  have h3 := tendsto_nhds_unique h2 ((tendsto_const_nhds (x := (0 : ℂ))).congr'
    ((meromorphicOrderAt_eq_top_iff.1 h1).mono fun w hw => hw.symm))
  rwa [formOf_self] at h3

variable [CompactSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

omit [RiemannSurface X] [ConnectedSpace X] [CompactSpace X] in
/-- Some point of the second loops lies on none of the first. -/
theorem exists_forall_ne (h : IsCanonicalLoopSystem A B) (i : Fin g) : ∃ q, ∀ j t, A j t ≠ q := by
  obtain ⟨s₀, t₀, h0⟩ := h.exists_crossing i
  refine ⟨B i (t₀ + 1 / 2), fun j t ht => ?_⟩
  obtain rfl | hij := eq_or_ne j i
  · obtain ⟨m, hm⟩ := exists_eq_add_intCast (h.isSimpleLoop_B j)
      (ht.symm.trans ((h.crossing_unique j t _ s₀ t₀ ht h0).trans h0))
    have h1 : (2 * m : ℝ) = 1 := by linarith
    norm_cast at h1
    omega
  · exact disjoint_left.1 (h.disjoint_A_B j i hij) (mem_range_self t) (ht ▸ mem_range_self _)

/-- **The fundamental bidifferential is unique**: a symmetric bidifferential with the double pole on
the diagonal is determined by its periods along the first loops. -/
theorem eq_of_isSymm_of_hasDoublePole (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) {W W' : X → X → ℂ} (hW : ∀ p, HasDoublePole (W p) p 1)
    (hW' : ∀ p, HasDoublePole (W' p) p 1) (hs : ∀ p q, W p q = W q p)
    (hs' : ∀ p q, W' p q = W' q p)
    (hA : ∀ p, (∀ i t, A i t ≠ p) → ∀ i, integralAlong (W p) (A i) = integralAlong (W' p) (A i))
    {p q : X} (hpq : q ≠ p) : W p q = W' p q := by
  have key : ∀ p, (∀ i t, A i t ≠ p) → ∀ q ≠ p, W p q = W' p q := fun p hp q hq =>
    eq_of_hasDoublePole hg h (hW p) (hW' p) hp (hA p hp) hq
  by_cases hp : ∀ i t, A i t ≠ p
  · exact key p hp q hpq
  push Not at hp
  obtain ⟨i, t, rfl⟩ := hp
  obtain ⟨η, hη, hηW⟩ := (hW (A i t)).exists_sub (hW' (A i t))
  obtain ⟨q₀, hq₀⟩ := exists_forall_ne h i
  have hU : IsClosed (⋃ j, range (A j)) := isClosed_iUnion_of_finite fun j => by
    rw [← (h.isSimpleLoop_A j).periodic.image_Icc one_pos 0]
    exact (isCompact_Icc.image (h.isSimpleLoop_A j).contMDiff.continuous).isClosed
  have h0 : η = 0 := eq_zero_of_eventually_eq_zero hη (p := q₀) (by
    filter_upwards [hU.isOpen_compl.mem_nhds (show q₀ ∈ (⋃ j, range (A j))ᶜ by simpa using hq₀)]
      with x hx
    have hx' : ∀ j t, A j t ≠ x := by simpa using hx
    rw [hηW x (hx' i t).symm, hs, hs' _ x, key x hx' _ (hx' i t), sub_self])
  have h1 := hηW q hpq
  rw [h0] at h1
  exact sub_eq_zero.1 h1.symm

end FurtherTheory.RiemannRelations
