/-
Coherence of a capping and a cocapping operator by linear gluing of their solutions.
-/
import Canon.Lemmas.Supplements.DeterminantLine.CarriedOrientations
import Canon.Lemmas.KnotContact.LinearGluing.PairGluing

/-!
# Coherence by linear gluing

The operators on the closed disc with real boundary values have a canonical orientation: the
determinant lines of the operators with the terms of order zero `(1 - t) B`, `0 ≤ t ≤ 1`, are a line
bundle, and at `t = 1` the solutions are the real constants.  A capping and a cocapping operator of
a chord are coherent if linear gluing carries the orientations that their equations give to their
solutions to the canonical orientation of the glued operator.

## Main definition

* `KnotContact.GivesCanonicalOrientation`: solutions that give the canonical orientation.

## Main result

* `KnotContact.IsCapping.areCoherent_iff_givesCanonicalOrientation`: coherence is linear gluing.
-/

open Set Filter Topology SingularInstanton
open Supplements.DeterminantLine
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {C C' : EndOperator} {r : Vec} {R : ℝ} {K : SpaceKnot} {p : Space}
  {J : Phase → Phase →L[ℝ] Phase} {c : LinkChord K p}

/-- The real constants are solutions of the equation without a term of order zero. -/
theorem dbarOperator_constSection (a : Fin 3 → ℝ) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) 0 (constSection a) = 0 := by
  funext z
  by_cases hz : z ∈ upperHalf
  · have h1 : fderivWithin ℝ (constSection a).1 upperHalf z = 0 :=
      (fderivWithin_congr (fun w hw => indicator_of_mem hw _) (indicator_of_mem hz _)).trans
        (fderivWithin_const_apply _)
    rw [dbarOperator_apply _ _ hz, h1]
    simp
  · exact if_neg fun h => hz h.1

/-- **The canonical orientation.**  Solutions `e` on the closed disc of the equation with the term
of order zero `B`, extended by the vectors `ψ`, give the determinant line of this operator an
orientation.  Continuous orientations of the determinant lines of the operators with the terms
`(1 - t) B` join it to that which the real constants give at the end. -/
def GivesCanonicalOrientation {m n : ℕ} (B : ℂ → Vec →L[ℝ] Vec) (ψ : Fin m → ℂ → Vec)
    (e : Fin n → closedSectionSpace × (Fin m → ℝ)) : Prop :=
  ∃ o : ∀ t : Icc (0 : ℝ) 1,
      Module.Ray ℝ (Line (isLinearMap_closed fun z => (1 - (t : ℝ)) • B z) closedTargetSpace),
    (∀ t, IsContinuousAt closedRealisation (fun t : Icc (0 : ℝ) 1 =>
      isLinearMap_closed fun z => (1 - (t : ℝ)) • B z) o t) ∧
    IsGivenBy ψ e (o 0) ∧
      IsGivenBy Fin.elim0 (fun i : Fin 3 => (constSection (Pi.single i 1), Fin.elim0)) (o 1)

/-- Framings have the sign one if and only if solutions on which they are positive give the
canonical orientation. -/
theorem hasClosedSign_one_iff {m n : ℕ} {B : ℂ → Vec →L[ℝ] Vec} (hB : B ∈ closedPotentials)
    {ψ : Fin m → ℂ → Vec} {Q : (ℂ → Vec) → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (hf : ClosedFrames ⟨m, n, ψ, Q, M⟩ B) {e : Fin n → closedSectionSpace × (Fin m → ℝ)}
    (he : ∀ i, dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (e i).1 + ∑ j, (e i).2 j • ψ j = 0)
    (h : 0 < (Matrix.of fun i j => (Q (e j).1 + M.mulVec (e j).2) i).det) :
    HasClosedSign B ⟨m, n, ψ, Q, M⟩ 1 ↔ GivesCanonicalOrientation B ψ e := by
  have hfam := isClosedFamily_segment hB
  refine (transportSign_iff_exists_isContinuousAt (fun t ht => realises_closed (hfam.mem t ht))
    (fun t ht => (isFredholm_closedOperator (hfam.mem t ht)).1) hfam.continuousOn_operator
    (f₀ := ⟨m, n, ψ, Q, M⟩) (f₁ := ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩)
    (by rw [segment_start]; exact hf) (by rw [segment_end]; exact closedFrames_standard) 1).trans
      (exists_congr fun o => and_congr_right fun _ => and_congr ?_ ?_)
  · refine (isGivenBy_iff (T0 := closedTargetSpace) (Q0 := discForms (Fin.elim0 : Fin 0 → ℝ))
      ?_ ?_ h).symm
    · rw [Icc.coe_zero, segment_start]
      exact hf
    · rwa [Icc.coe_zero, segment_start]
  · rw [one_smul]
    refine (isGivenBy_iff (T0 := closedTargetSpace) (Q0 := discForms (Fin.elim0 : Fin 0 → ℝ))
      ?_ (fun i => ?_) ?_).symm
    · rw [Icc.coe_one, segment_end]
      exact closedFrames_standard
    · rw [Icc.coe_one, segment_end, Fin.sum_univ_zero, add_zero]
      exact dbarOperator_constSection _
    · have h1 : (Matrix.of fun i j => standardForms i (constSection (Pi.single j 1))) = 1 := by
        ext i j
        have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
        simp [standardForms, constSection, indicator_of_mem hI, Matrix.one_apply, Pi.single_apply]
      simp only [Matrix.zero_mulVec, add_zero, h1, Matrix.det_one, one_pos]

/-- **Coherence is linear gluing.**  A capping operator `C` and a cocapping operator `C'` of a chord
are coherent if and only if linear gluing, which exists at each small scale, carries the
orientations of their solutions to the canonical orientation of the operator glued from them.  The
latter is read in any trivialisation `Φ` over the closed disc. -/
theorem IsCapping.areCoherent_iff_givesCanonicalOrientation (h : HasMorseLinkChords K p)
    (hC : IsCapping J c C) (hC' : IsCocapping J c C') (hR : C'.IsStatic R)
    {b : Fin C.index → halfPlaneSolutions C.frame C.potential (c.radial J)}
    (hb : 0 < (Matrix.of fun i j => C.forms i (b j)).det)
    {b' : Fin C'.index → halfPlaneSolutions C'.frame C'.potential (c.radial J)}
    (hb' : 0 < (Matrix.of fun i j => C'.forms i (b' j)).det) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∃ Φ, IsClosedGauge C C' ε Φ) ∧ ∀ Φ, IsClosedGauge C C' ε Φ →
      (∃ G, IsLinearGluing C C' (c.radial J) R ε η Φ G) ∧
        ∀ G, IsLinearGluing C C' (c.radial J) R ε η Φ G →
          (AreCoherent J c C C' ↔
            GivesCanonicalOrientation (gaugePotential Φ (closedPotential C C' ε))
              (neckVector C' (c.radial J) R Φ) fun i => (G (pairBasis b b' i)).1) := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasClosedSign h hC'
  obtain ⟨ε₀, hε₀, hκR⟩ := hκ R hR
  obtain ⟨R₀, hR₀⟩ := hC.exists_isOpposite hC'
  obtain ⟨η, hη, hdet⟩ := eventually_det_pos (R := R) hC.2.2.2.2.2.2.1 hC'.2.2.2.2 hb hb'
  have h0 : Tendsto (fun ε : ℝ => 2 * √ε * (R₀ + 1)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ⟨η, hη, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε₀),
    h0.eventually_le_const one_pos, hdet,
    hC.eventually_exists_isLinearGluing h hC' hR hη] with ε hε hε' hεR hdet hex
  refine ⟨(hκR ε ⟨hε, hε'⟩).1, fun Φ hΦ => ⟨hex Φ hΦ, fun G hG => ?_⟩⟩
  replace hε : 0 < ε := hε
  have hs := (hκR ε ⟨hε, hε'⟩).2 Φ hΦ
  have hb : ClosedFrames ⟨1, C.index + C'.index, neckVector C' (c.radial J) R Φ, pairForms C C' ε Φ,
      neckMatrix C C' (c.radial J) R⟩ (gaugePotential Φ (closedPotential C C' ε)) :=
    hs.closedFrames κ.ne_zero
  have hB : closedPotential C C' ε ∈ closedPotentials :=
    (hR₀.isClosedStar hC.2.2.1 hC.2.2.2.2.1 hC'.2.2.2.1 hε le_rfl le_rfl
      (by rw [Real.exp_zero, one_mul]; nlinarith [hR₀.isStatic.1, Real.sqrt_nonneg ε])
      (by rw [Real.exp_zero, one_mul]; nlinarith [Real.sqrt_nonneg ε])).mem_closedPotentials
        hC'.2.2.2.1.2.2.1
  have hB' : gaugePotential Φ (closedPotential C C' ε) ∈ closedPotentials :=
    EndProblem.IsClosedGauge.gaugePotential_mem (E := C.toProblem.closedStar C' (c.radial J) R ε
      (closedFrame C C' ε) (closedPotential C C' ε)) hΦ hB
  refine Iff.trans ⟨fun h1 => ?_, fun h1 => ?_⟩
    (hasClosedSign_one_iff hB' hb (fun i => (G (pairBasis b b' i)).2) (hdet Φ G hG))
  · obtain ⟨⟨R', hR'⟩, h2⟩ := areCoherent_iff.1 h1
    obtain ⟨ε₁, hε₁, h2⟩ := h2 R' hR'
    obtain ⟨ε₂, hε₂, h3⟩ := hκ R' hR'.isStatic
    obtain ⟨ε', hε'⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
    obtain ⟨⟨Φ', hΦ'⟩, h2⟩ := h2 ε' ⟨hε'.1, hε'.2.trans_le (min_le_left _ _)⟩
    have h4 := ((h3 ε' ⟨hε'.1, hε'.2.trans_le (min_le_right _ _)⟩).2 Φ' hΦ').unique (h2 Φ' hΦ')
    rwa [h4] at hs
  · rw [Units.val_eq_one.1 (hs.unique h1)] at hκ
    exact areCoherent_iff.2 ⟨hC'.2.2.1.2, fun R hR => hκ R hR.isStatic⟩

end KnotContact

end
