import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Continuation
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactIsotopic
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.MovedPath

/-!
# Paths between isotopic Lagrangian submanifolds

A path of exact Lagrangian submanifolds over a path in the base of a tame family leads, after a
change, from any submanifold isotopic to its start to any submanifold isotopic to its end.  Gradings
continue along it, and two gradings of a connected submanifold differ by an integer.

## Main results

* `FurtherTheory.SymplecticKhovanov.exists_isExactPath_of_isotopic`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.exists_isGradedPath`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.exists_areJoined`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace FurtherTheory.SymplecticKhovanov

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : B × E → W} {O : Set B} {d : ℕ} {N L L' : Set E} {β : ℝ → B}

/-- **Paths of exact Lagrangians between isotopic submanifolds.**  A path over `β`
that starts with `N` gives one from each `L` isotopic to `N` to each `L'` isotopic to its end. -/
theorem exists_isExactPath_of_isotopic (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {f : ℝ → E → E}
    (hf : IsExactPath d (fun r => level G (β r)) N f) (hL : AreExactIsotopic d (level G (β 0)) N L)
    (hL' : AreExactIsotopic d (level G (β 1)) (f 1 '' N) L') :
    ∃ g, IsExactPath d (fun r => level G (β r)) L g ∧ g 1 '' L = L' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd)
    (σ := fun _ => 0) contDiff_const (S := univ) (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    fun _ _ s hs => mem_image_of_mem β hs
  replace hφ : IsEvolution G (fun p : ℝ × ℝ => β p.2) (fun _ => 0) univ (Icc 0 1) fun _ => φ 0 :=
    ⟨hφ.contDiff.comp (f := fun p : ℝ × ℝ × ℝ × E => (0, p.2)) (by fun_prop),
      fun _ => hφ.self 0, fun _ => hφ.comp 0, fun _ _ => hφ.mem 0 trivial,
      fun _ _ => hφ.slope_fderiv 0 trivial, fun _ _ => hφ.velocity 0 trivial,
      fun _ _ => hφ.unique 0 trivial, fun _ _ => hφ.symplectic 0 trivial⟩
  have hid : ContDiff ℝ ∞ fun r : ℝ => r := contDiff_id
  have hc : ∀ r s t y, φ 0 s t (φ 0 r s y) = φ 0 r t y := hφ.comp 0
  have hs : ∀ r y, φ 0 r r y = y := hφ.self 0
  -- all is carried to the end of the path, and the submanifold found there is brought back
  obtain ⟨f₀, hf₀, rfl⟩ := hL
  have h2 := hf₀.evolution (b := fun p => β p.2) (p := fun _ => 0) (q := fun _ => 1) h
    contDiff_const (subset_univ _) ordConnected_Icc hφ contDiff_const contDiff_const (fun _ _ => h0)
    (fun _ _ => h1) fun _ _ => hO 0 h0
  have h3 := hf.evolution (b := fun p => β p.2) (p := fun r => r) (q := fun _ => 1) h contDiff_const
    (subset_univ _) ordConnected_Icc hφ hid contDiff_const (fun _ hr => hr) (fun _ _ => h1) hO
  have hY := h.isRegularFibre (hO 1 h1)
  obtain ⟨g, hg, hgL⟩ := (AreExactIsotopic.trans hY (AreExactIsotopic.symm hY ⟨_, h2, rfl⟩)
    ⟨_, h3, by simp only [image_image, hc, hs]⟩).trans hY hL'
  have h4 := hg.evolution (b := fun p => β p.2) (p := fun _ => 1) (q := fun r => r) h contDiff_const
    (subset_univ _) ordConnected_Icc hφ contDiff_const hid (fun _ _ => h1) (fun _ hr => hr)
    fun _ _ => hO 1 h1
  rw [← hgL]
  simp only [image_image, hc, hs] at h4 ⊢
  exact ⟨_, h4, by simp only [hs]⟩

omit [FiniteDimensional ℝ B] in
/-- **Gradings continue along paths** of exact Lagrangians. -/
theorem IsExactPath.exists_isGradedPath (hG : IsTameFamily G O) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : IsVolumeFamily G O η) (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {f : ℝ → E → E}
    (h : IsExactPath d (fun r => level G (β r)) L f) {a : E → ℝ} (ha : IsGrading η L a) :
    ∃ θ, IsGradedPath η (fun r => level G (β r)) L f θ ∧ ∀ y ∈ L, θ y 0 = a y := by
  obtain ⟨k, hk, hk'⟩ := h.exact
  have hf : ∀ s, ContDiff ℝ ∞ (f s) := fun s => h.contDiff.comp (contDiff_prodMk_right s)
  have hf0 : f 0 '' L = L := (image_congr h.zero).trans (image_id' L)
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ v : Fin d → E, LinearIndependent ℝ v →
      (∀ i, v i ∈ tangent (f s '' L) (f s y)) →
        (∃ b ∈ O, f s y ∈ level G b ∧ ∀ i, slope G (b, f s y) (v i) = 0) ∧ η (f s y) v ≠ 0 :=
    fun s hs y hy v hv hvt => by
      have hm := h.mapsTo s hs
      have hs0 : ∀ i, slope G (β s, f s y) (v i) = 0 := fun i =>
        (hG.mem_tangent_iff (hO s hs) (hm hy) (v i)).1
          (Submodule.span_mono (tangentConeAt_mono hm.image_subset) (hvt i))
      refine ⟨⟨β s, hO s hs, hm hy, hs0⟩, hη.ne_zero _ (hO s hs) _ (hm hy) v hv hs0 fun i j => ?_⟩
      have h2 := (isSubmanifold_image h.isCompact h.isSubmanifold (hf s) (h.injOn s hs)
        (h.injective_fderiv s hs)).2 y hy
      obtain ⟨v', hv', h3⟩ := h2 ▸ hvt i
      obtain ⟨w', hw', h4⟩ := h2 ▸ hvt j
      rw [← h3, ← h4]
      exact symplecticForm_eq_zero_of_exact h.isSubmanifold (hf s)
        (hk.comp (contDiff_prodMk_right s)) (hk' s hs) hy hv' hw'
  obtain ⟨Θ, hΘ, hΘ0, hΘp⟩ := exists_continued_grading h.isCompact h.isSubmanifold zero_le_one
    (fun s _ => hf s) h.injOn h.injective_fderiv h.contDiff.continuous.continuousOn
    (ContDiff.fderiv (f := fun (p : ℝ × E) y => f p.1 y) (m := ∞) (n := 0)
      (h.contDiff.comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) (by fun_prop))
      contDiff_snd (by simp)).continuous.continuousOn hη.continuousOn
    hS ha.1 fun y hy => by
      rw [hf0, h.zero y hy]
      exact ha.2 y hy
  exact ⟨Θ, { h with continuousOn := hΘ, hasSquaredPhase := hΘp }, hΘ0⟩

omit [FiniteDimensional ℝ B] in
/-- **Gradings of the ends of a path.**  A path of exact Lagrangians joins any gradings of its ends,
if the submanifold is connected, up to the addition of an integer. -/
theorem IsExactPath.exists_areJoined (hG : IsTameFamily G O) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hη : IsVolumeFamily G O η) (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {f : ℝ → E → E}
    (h : IsExactPath d (fun r => level G (β r)) L f) (hL : IsPreconnected L) {a a' : E → ℝ}
    (ha : IsGrading η L a) (ha' : IsGrading η (f 1 '' L) a') :
    ∃ m : ℤ, AreJoined η (fun r => level G (β r)) L a (f 1 '' L) fun y => a' y + m := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hf1 : ContDiff ℝ ∞ (f 1) := h.contDiff.comp (contDiff_prodMk_right 1)
  obtain ⟨Θ, hΘ, hΘ0⟩ := h.exists_isGradedPath hG hη hO ha
  have hp : ∀ y ∈ L, Circle.exp (2 * Real.pi * a' (f 1 y)) = Circle.exp (2 * Real.pi * Θ y 1) :=
    fun y hy => phase_unique (ha'.2 _ (mem_image_of_mem _ hy)) (hΘ.hasSquaredPhase y hy 1 h1)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ y ∈ L, a' (f 1 y) + m = Θ y 1 := by
    rcases L.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
    · exact ⟨0, fun _ h => h.elim⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hp y₀ hy₀).symm
    have hm' : ∀ t : ℝ, 2 * Real.pi * t + m * (2 * Real.pi) = 2 * Real.pi * (t + m) := fun t => by
      ring
    refine ⟨m, fun y hy => mul_left_cancel₀ Real.two_pi_pos.ne'
      (Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hL (g₁ := fun y => 2 * Real.pi * (a' (f 1 y) + m))
        (g₂ := fun y => 2 * Real.pi * Θ y 1) ?_ ?_ (fun y hy => ?_) hy₀ ?_ hy)⟩
    · exact continuousOn_const.mul ((ha'.1.comp hf1.continuous.continuousOn
        (mapsTo_image _ _)).add continuousOn_const)
    · exact continuousOn_const.mul (hΘ.continuousOn.comp (f := fun y => (y, (1 : ℝ)))
        (by fun_prop) fun y hy => ⟨hy, h1⟩)
    · rw [comp_apply, comp_apply, ← hp y hy, ← hm', Circle.exp_eq_exp]
      exact ⟨m, rfl⟩
    · rw [hm, hm']
  exact ⟨m, f, Θ, hΘ, hΘ0, rfl, hm⟩

end FurtherTheory.SymplecticKhovanov
