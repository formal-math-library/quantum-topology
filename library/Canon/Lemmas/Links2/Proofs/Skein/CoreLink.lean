import Canon.Lemmas.Links2.Proofs.Skein.SameBand
import Canon.Lemmas.Skein.IsotopyExtension.Stages

/-!
# The framed core curves of annuli and Möbius bands

A family of germs of annuli and Möbius bands gives a link in the sense of the proofs
(`Canon.BandLink`): the core curves, with the vectors across the bands. Its isotopy class does not
change along smooth families of germs. In an oriented three-manifold it depends only on the set
that the bands sweep out.

## Main definitions and results

* `Published2.Links.BandLink.coreLink`: the link of the cores.
* `Published2.Links.BandLink.isotopyStep_coreLink_of_family`: invariance along families of germs.
* `Published2.Links.BandLink.isotopyStep_coreLink_of_bandSet`: dependence on the set of the bands.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandLink

open Canon (IsBandFamily negVector)
open Skein (IsTwistedBandFamily IsTwistedBandGerm bandSet)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The cores of germs of annuli and Möbius bands, with the vectors across the bands. -/
theorem isBandFamily_core (hb : IsTwistedBandGerm I b) : IsBandFamily fun (i : Fin n) (t : ℝ) =>
    pushVector I (b i) (2 * Real.pi * t, 0) (0, 1) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc : ContDiff ℝ ∞ fun t : ℝ => ((2 * Real.pi * t, 0) : ℝ × ℝ) := by fun_prop
  have ht : ∀ t : ℝ, 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi := fun t => by ring
  refine ⟨fun i => contMDiff_pushVector (hb.1 i) hc contDiff_const, fun i => ?_,
    fun i j s t h => ?_, fun i t => ?_⟩
  · refine (hb.2.1 i).imp (fun h t => ?_) fun h t => ?_
    · have := pushVector_once (I := I) (hb.1 i) (ε := 1) (fun s u => by rw [one_mul, h])
        (2 * Real.pi * t) 0 0 1
      rwa [mul_zero, mul_one, ← ht] at this
    · have := pushVector_once (I := I) (hb.1 i) (ε := -1)
        (fun s u => by rw [neg_one_mul, h, neg_neg]) (2 * Real.pi * t) 0 0 (-1)
      rw [mul_zero, ← ht, neg_one_mul, neg_neg] at this
      rw [this, ← pushVector_neg]
      simp
  · obtain ⟨hij, m, hm⟩ := hb.eq_of_core_eq h
    refine ⟨hij, -m, mul_left_cancel₀ hpi.ne' ?_⟩
    push_cast
    linear_combination -hm
  · have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t, 0) : ℝ × ℝ)) (2 * Real.pi, 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).prodMk (hasDerivAt_const t (0 : ℝ))
    exact linearIndependent_pushVector (hb.1 i) (ν := fun _ => (0, 1)) h1.differentiableAt
      (hb.2.2.1 i _) (area_ne_zero_iff.1 (by
        rw [h1.deriv]
        simp [area]))

/-- The link of the cores of germs of annuli and Möbius bands, with the vectors across the
bands. -/
def coreLink (hb : IsTwistedBandGerm I b) : Canon.BandLink I M :=
  ⟨n, _, isBandFamily_core hb⟩

/-- **Invariance along a family of germs.** -/
theorem isotopyStep_coreLink_of_family {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsTwistedBandGerm I (G u)) :
    (coreLink (hgerm 0 (left_mem_Icc.2 zero_le_one))).IsotopyStep
      (coreLink (hgerm 1 (right_mem_Icc.2 zero_le_one))) := by
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  refine ⟨Equiv.refl _, fun _ => false, fun _ => false, fun i p =>
    pushVector I (G (Real.smoothTransition p.1) i) (2 * Real.pi * p.2, 0) (0, 1), fun i => ?_,
    fun u => isBandFamily_core (hgerm _ (hT u)), fun i t => ?_, fun i t => ?_⟩
  · have h1 : ∀ p : ℝ × ℝ,
        pushVector I (G (Real.smoothTransition p.1) i) (2 * Real.pi * p.2, 0) (0, 1) =
          pushVector I (fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
            (Real.smoothTransition p.1, 2 * Real.pi * p.2, 0) (0, 0, 1) := fun p =>
      pushVector_comp (hG i) ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
        (Eventually.of_forall fun _ => rfl) _
    refine (contMDiff_pushVector (hG i) ?_ contDiff_const).congr h1
    exact (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (by fun_prop)
  · simp only [Real.smoothTransition.zero]
    rfl
  · simp only [Real.smoothTransition.one]
    rfl

/-- **Dependence on the set of the bands alone.** In an oriented three-manifold two families of
annuli and Möbius bands with the same union have isotopic cores. -/
theorem isotopyStep_coreLink_of_bandSet [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsTwistedBandFamily I b) (hb' : IsTwistedBandFamily I b')
    (h : bandSet b = bandSet b') :
    (coreLink hb.isTwistedBandGerm).IsotopyStep (coreLink hb'.isTwistedBandGerm) := by
  obtain ⟨e, he⟩ := hb.exists_equiv_band_eq hb' h
  obtain ⟨W, hW, hbW, hWd⟩ :=
    Skein.exists_pairwise_disjoint_isOpen_of_isCompact hb.isCompact_band hb.pairwise_disjoint_band
  choose κ ε hκ hε hp using fun i =>
    exists_isBandPath_of_band_eq o hE hb hb' (he i) (hW i) (hbW i)
  classical
  refine isotopyStep_of_isBandPath _ _ hWd e (fun i => decide (κ i = -1))
    (fun i => decide (ε i = -1)) fun i => (hp i).congr (fun _ => rfl) fun t => ?_
  have h1 : (-1 : ℝ) ≠ 1 := by norm_num
  have h2 : κ i * (2 * Real.pi * t) =
      2 * Real.pi * (if decide (κ i = -1) = true then -t else t) := by
    rcases hκ i with h | h
    · simp [h, h1.symm]
    · simp [h]
  rw [h2]
  rcases hε i with h | h
  · simp [h, h1.symm]
  · simp only [h, decide_true, if_true]
    rw [← pushVector_neg]
    simp

end Published2.Links.BandLink
