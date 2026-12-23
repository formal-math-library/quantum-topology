/-
Evolutions of time-dependent vector fields with compact support.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.DrivenFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Evolutions of time-dependent vector fields

A smooth time-dependent vector field with compact support in space-time carries each point from
every time to every other one, smoothly in all variables.  A field that is only defined on an open
set is cut off outside a compact part of it.

## Main results

* `SeidelSmith.exists_evolution`: the evolution.
* `SeidelSmith.exists_cutoff`: a field is cut off outside a compact set.
* `SeidelSmith.eqOn_of_isSolution`: solutions with values in an open set where the field is smooth
  are unique.
-/

open Function Set Topology
open scoped ContDiff Manifold NNReal

noncomputable section

namespace SeidelSmith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Evolution of a family of fields.**  The point `Θ a s t y` is where a smooth time-dependent
field, which depends on a parameter `a` and vanishes outside a compact set, carries the point `y` of
the time `s` at the time `t`. -/
theorem exists_familyEvolution {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {X : P × ℝ × V → V} (hX : ContDiff ℝ ∞ X) {C : Set V}
    (hC : IsCompact C) (h0 : ∀ a s, ∀ y ∉ C, X (a, s, y) = 0) :
    ∃ Θ : P → ℝ → ℝ → V → V,
      ContDiff ℝ ∞ (fun p : P × ℝ × ℝ × V => Θ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ a s y, Θ a s s y = y) ∧
      (∀ a s t y, HasDerivAt (fun r => Θ a s r y) (X (a, t, Θ a s t y)) t) ∧
      ∀ a r s t y, Θ a s t (Θ a r s y) = Θ a r t y := by
  let X' : (P × ℝ) × V → V := fun z => X (z.1.1, z.1.2, z.2)
  have hX' : ContDiff ℝ ∞ X' := hX.comp ((contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd))
  have hc : Continuous fun b : P × ℝ => sSup ((fun y => ‖X' (b, y)‖) '' C) :=
    hC.continuous_sSup hX'.continuous.norm
  obtain ⟨Ψ, hΨ, hΨ0, hΨd, hΨa⟩ := Transport.exists_drivenFlow ((0 : P), (1 : ℝ)) hX' hc
    fun b y => by
      have hn : 0 ≤ sSup ((fun y => ‖X' (b, y)‖) '' C) :=
        Real.sSup_nonneg (forall_mem_image.2 fun y _ => norm_nonneg _)
      by_cases hy : y ∈ C
      · have hcb : Continuous fun y => ‖X' (b, y)‖ :=
          (hX'.continuous.comp (Continuous.prodMk_right b)).norm
        exact (le_csSup (hC.bddAbove_image hcb.continuousOn) (mem_image_of_mem _ hy)).trans
          (le_mul_of_one_le_right hn (le_add_of_nonneg_right (norm_nonneg y)))
      · simp only [X', h0 _ _ y hy, norm_zero]
        positivity
  refine ⟨fun a s t y => Ψ (t - s) (a, s) y, ?_, fun a s y => by simp [hΨ0], fun a s t y => ?_,
    fun a r s t y => ?_⟩
  · exact hΨ.comp (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub
      (contDiff_fst.comp contDiff_snd)).prodMk ((contDiff_fst.prodMk (contDiff_fst.comp
      contDiff_snd)).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  · have h := (hΨd (t - s) (a, s) y).comp_sub_const t s
    simpa [X'] using h
  · have h := hΨa (t - s) (s - r) (a, r) y
    rw [sub_add_sub_cancel] at h
    simpa using h.symm

/-- **Evolution of a field.**  The point `Θ s t y` is where a smooth time-dependent field that
vanishes outside a compact set carries the point `y` of the time `s` at the time `t`. -/
theorem exists_evolution {X : ℝ × V → V} (hX : ContDiff ℝ ∞ X) {C : Set V} (hC : IsCompact C)
    (h0 : ∀ s, ∀ y ∉ C, X (s, y) = 0) :
    ∃ Θ : ℝ → ℝ → V → V, ContDiff ℝ ∞ (fun p : ℝ × ℝ × V => Θ p.1 p.2.1 p.2.2) ∧
      (∀ s y, Θ s s y = y) ∧ (∀ s t y, HasDerivAt (fun r => Θ s r y) (X (t, Θ s t y)) t) ∧
      ∀ r s t y, Θ s t (Θ r s y) = Θ r t y := by
  obtain ⟨Θ, hΘ, h1, h2, h3⟩ := exists_familyEvolution (P := ℝ) (hX.comp contDiff_snd) hC
    fun _ => h0
  exact ⟨Θ 0, hΘ.comp (contDiff_prodMk_right 0), h1 0, h2 0, h3 0⟩

/-- **Cutoff.**  An open set around a compact set carries a smooth function of compact support that
is equal to one near the compact set. -/
theorem exists_cutoff {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
  have := FiniteDimensional.proper ℝ V
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, V) (n := ⊤)
    hK.isClosed hKT
  have hs : tsupport χ ⊆ T := closure_minimal (fun x hx => by_contra fun h => hx (h0 x h))
    hT.isClosed
  exact ⟨χ, χ.contMDiff.contDiff, hT.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hTU, h1⟩

omit [FiniteDimensional ℝ V] in
/-- A smooth map of an open set becomes smooth everywhere when it is multiplied by a smooth function
with support inside the open set. -/
theorem contDiff_smul_of_tsupport_subset {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {U : Set V} (hU : IsOpen U) {χ : V → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ U) {X : V → V'}
    (hX : ContDiffOn ℝ ∞ X U) : ContDiff ℝ ∞ fun x => χ x • X x :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hX.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hs h)] with y hy
      simp [hy]

/-- **Uniqueness.**  Two solutions for times in `[0, 1]`, with values in an open set where the field
is smooth, agree if they start at one point. -/
theorem eqOn_of_isSolution {U : Set V} (hU : IsOpen U) {X : ℝ × V → V}
    (hX : ContDiffOn ℝ ∞ X (univ ×ˢ U)) {f g : ℝ → V}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ U ∧ HasDerivWithinAt f (X (s, f s)) (Icc 0 1) s)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ U ∧ HasDerivWithinAt g (X (s, g s)) (Icc 0 1) s)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 1) := by
  have hfc : ContinuousOn f (Icc 0 1) := fun s hs => (hf s hs).2.continuousWithinAt
  have hgc : ContinuousOn g (Icc 0 1) := fun s hs => (hg s hs).2.continuousWithinAt
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_cutoff (isOpen_univ.prod hU)
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      ((isCompact_Icc.image_of_continuousOn hfc).union (isCompact_Icc.image_of_continuousOn hgc)))
    (prod_mono (subset_univ _) (union_subset (image_subset_iff.2 fun s hs => (hf s hs).1)
      (image_subset_iff.2 fun s hs => (hg s hs).1)))
  obtain ⟨K, hK⟩ := ((contDiff_smul_of_tsupport_subset (isOpen_univ.prod hU) hχ hχs hX).of_le
    (by simp)).lipschitzWith_of_hasCompactSupport hχc.smul_right one_ne_zero
  have hχ' := hχ1.self_of_nhdsSet
  refine ODE_solution_unique (v := fun t x => χ (t, x) • X (t, x)) (K := K)
    (fun t => ?_) hfc (fun t ht => ?_) hgc (fun t ht => ?_) h0
  · have h := hK.comp (LipschitzWith.prodMk_left t)
    rw [mul_one] at h
    exact h
  · have h1 := hχ' (t, f t) ⟨Ico_subset_Icc_self ht, .inl ⟨t, Ico_subset_Icc_self ht, rfl⟩⟩
    simp only [h1, one_smul]
    exact (hf t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · have h1 := hχ' (t, g t) ⟨Ico_subset_Icc_self ht, .inr ⟨t, Ico_subset_Icc_self ht, rfl⟩⟩
    simp only [h1, one_smul]
    exact (hg t (Ico_subset_Icc_self ht)).2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

end SeidelSmith
