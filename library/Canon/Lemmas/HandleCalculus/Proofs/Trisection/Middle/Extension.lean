/-
Morse functions with a given sublevel.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftMax
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IndexShift

/-!
# Morse functions with a given sublevel

A smooth function on a closed manifold whose zero level is regular and whose critical points below
it are non-degenerate is the same, near the closed sublevel, as a Morse function that has no other
points at or below zero.

## Main results

* `HandleCalculus.Trisect.exists_morse_extension`
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- A regular level has a neighbourhood without critical points of the levels just above it. -/
theorem exists_regular_band {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → ¬IsCriticalPoint (𝓡 n) g x) :
    ∃ c > 0, ∀ x, 0 ≤ g x → g x ≤ c → ¬IsCriticalPoint (𝓡 n) g x := by
  set O : Set M := {x | ∀ᶠ y in 𝓝 x, ¬IsCriticalPoint (𝓡 n) g y}
  have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
  have h0 : ∀ x, g x = 0 → x ∈ O := fun x hx => by
    obtain ⟨W, hW, V, -, hV⟩ := exists_local_field_pos hg (hreg x hx)
    filter_upwards [hW] with y hy hc
    have := hV y hy
    rw [differential, hc.2] at this
    exact lt_irrefl _ this
  set K : Set M := {x | 0 ≤ g x} ∩ Oᶜ
  have hK : IsCompact K :=
    ((isClosed_le continuous_const hg.continuous).inter hO.isClosed_compl).isCompact
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, c < g x := by
    rcases K.eq_empty_or_nonempty with hK0 | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (by simp [hK0])⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hne hg.continuous.continuousOn
    have hm0 : 0 < g m := lt_of_le_of_ne hm.1 fun e => hm.2 (h0 m e.symm)
    exact ⟨g m / 2, half_pos hm0, fun x hx => by linarith [show g m ≤ g x from hmin hx]⟩
  refine ⟨c, hc, fun x h1 h2 => ?_⟩
  have hxO : x ∈ O := by_contra fun h => (hcK x ⟨h1, h⟩).not_ge h2
  exact Filter.Eventually.self_of_nhds (p := fun y => ¬IsCriticalPoint (𝓡 n) g y) hxO

/-- A function with regular zero level and non-degenerate critical points below it is, near its
closed sublevel, a Morse function with that sublevel. -/
theorem exists_morse_extension {g : M → ℝ} (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → ¬IsCriticalPoint (𝓡 n) g x)
    (hnd : ∀ x, g x ≤ 0 → IsCriticalPoint (𝓡 n) g x → IsNondegenerateCriticalPoint (𝓡 n) g x) :
    ∃ f : M → ℝ, IsMorseFunction (𝓡 n) f ∧ (∀ x, g x ≤ 0 → f =ᶠ[𝓝 x] g) ∧
      ∀ x, f x ≤ 0 ↔ g x ≤ 0 := by
  classical
  obtain ⟨c, hc, hband⟩ := exists_regular_band hg hreg
  -- a positive function which is `g` near the level `c`
  set u : M → ℝ := fun x => softMax (c / 8) (g x) (c / 4)
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u :=
    (contDiff_softMax (c / 8)).contMDiff.comp (hg.prodMk_space contMDiff_const)
  have hupos : ∀ x, 0 < u x := fun x =>
    lt_of_lt_of_le (by linarith [le_max_right (g x) (c / 4)])
      (max_le_softMax (show 0 < c / 8 by linarith) (g x) (c / 4))
  have hueq : ∀ x, c / 2 ≤ g x → u x = g x := fun x hx => by
    show softMax (c / 8) (g x) (c / 4) = g x
    rw [softMax_eq_max (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith),
      max_eq_left (by linarith)]
  have hug : ∀ x, c / 2 < g x → u =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [(hg.continuous.tendsto x).eventually (eventually_gt_nhds hx)] with y hy
    exact hueq y hy.le
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  set B : ℝ := |R| + 1
  have hB : 0 < B := by positivity
  have hI : ∀ x, B⁻¹ * u x ∈ Ioo (0 : ℝ) 1 := fun x => by
    refine ⟨mul_pos (inv_pos.2 hB) (hupos x), ?_⟩
    rw [inv_mul_lt_one₀ hB]
    have := hR x trivial
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (u x), le_abs_self R]
  have hCcl : IsClosed {x | g x = c} := isClosed_eq hg.continuous continuous_const
  have hb : ∀ x ∈ {x | g x = c}, ∀ᶠ y in 𝓝 x, IsCriticalPoint (𝓡 n) (fun z => B⁻¹ * u z) y →
      IsNondegenerateCriticalPoint (𝓡 n) (fun z => B⁻¹ * u z) y := by
    intro x (hx : g x = c)
    obtain ⟨W, hW, V, -, hV⟩ := exists_local_field_pos hg (hband x (by linarith) hx.le)
    filter_upwards [hW, (hug x (by linarith)).eventually_nhds] with y hy hy' hcy
    have hcu : IsCriticalPoint (𝓡 n) u y := by
      have := (isCriticalPoint_affine_iff (hu.mdifferentiableAt (by simp)) 0
        (inv_ne_zero hB.ne')).1 (by simpa using hcy)
      exact this
    have := hV y hy
    rw [differential, ((isCriticalPoint_iff_of_eventuallyEq hy').1 hcu).2] at this
    exact absurd this (lt_irrefl _)
  obtain ⟨f₁, hf₁, hf₁I, hf₁u⟩ := exists_isMorseFunction_eq_near
    (contMDiff_const.mul hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun z => B⁻¹ * u z) hCcl
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hb fun x _ => hI x
  set f₂ : M → ℝ := fun x => B * f₁ x
  have hf₂ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f₂ := contMDiff_const.mul hf₁.1
  have hf₂pos : ∀ x, 0 < f₂ x := fun x => mul_pos hB (hf₁I x (by
    simp [ModelWithCorners.interior, BoundarylessManifold.isInteriorPoint])).1
  set f : M → ℝ := fun x => if g x < c then g x else f₂ x
  have hlow : ∀ x, g x < c → f =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [(hg.continuous.tendsto x).eventually (eventually_lt_nhds hx)] with y hy
    exact if_pos hy
  have hhigh : ∀ x, c < g x → f =ᶠ[𝓝 x] f₂ := fun x hx => by
    filter_upwards [(hg.continuous.tendsto x).eventually (eventually_gt_nhds hx)] with y hy
    exact if_neg hy.not_gt
  have hmid : ∀ x, g x = c → f =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [hf₁u x hx, hug x (by linarith)] with y h1 h2
    by_cases hy : g y < c
    · exact if_pos hy
    · rw [show f y = f₂ y from if_neg hy]
      show B * f₁ y = g y
      rw [h1, Pi.mul_apply, h2]
      field_simp
  have heq : ∀ x, g x ≤ c → f =ᶠ[𝓝 x] g := fun x hx =>
    hx.lt_or_eq.elim (hlow x) (hmid x)
  refine ⟨f, ⟨fun x => ?_, fun x hx => ?_⟩, fun x hx => heq x (by linarith), fun x => ?_⟩
  · rcases le_or_gt (g x) c with h | h
    · exact (hg x).congr_of_eventuallyEq (heq x h)
    · exact (hf₂ x).congr_of_eventuallyEq (hhigh x h)
  · rcases le_or_gt (g x) c with h | h
    · have hcg := (isCriticalPoint_iff_of_eventuallyEq (heq x h)).1 hx
      rcases le_or_gt (g x) 0 with h' | h'
      · exact (hnd x h' hcg).congr_of_eventuallyEq (heq x h)
      · exact absurd hcg (hband x h'.le h)
    · have hc₂ := (isCriticalPoint_iff_of_eventuallyEq (hhigh x h)).1 hx
      have hc₁ : IsCriticalPoint (𝓡 n) f₁ x :=
        (isCriticalPoint_affine_iff (hf₁.1.mdifferentiableAt (by simp)) 0 hB.ne').1
          (by simpa [f₂] using hc₂)
      refine isNondegenerateCriticalPoint_const_add_mul (r := 0) hB.ne' (hf₁.2 x hc₁) ?_
      filter_upwards [hhigh x h] with y hy
      simp [hy, f₂]
  · by_cases hx : g x < c
    · rw [show f x = g x from if_pos hx]
    · rw [show f x = f₂ x from if_neg hx]
      exact iff_of_false (hf₂pos x).not_ge (by linarith [not_lt.1 hx])

end HandleCalculus.Trisect

end
