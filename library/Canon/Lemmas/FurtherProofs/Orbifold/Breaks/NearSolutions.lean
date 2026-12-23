/-
Near solutions on a four-orbifold whose energy does not concentrate and which lose nothing on the
ends have limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitBefore

/-!
# Limits of near solutions without concentration

Connections on a four-orbifold with cylindrical ends solve the perturbed equation of
anti-self-duality up to errors which tend to zero in Lebesgue spaces.  Their energy does not
concentrate, and they lose nothing on the ends.  Then they have a limit, and their charges tend to
its charge.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_limit_of_isCalmAt`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} (W : F.Ends N ε)
  {ι : Type*} {l : Ultrafilter ι} {Q : Perturbation F} {𝓠 : Set (Perturbation F)}
  {𝓑 : Set (M → FormSpace)} {A : ι → M → FormSpace} {R : ℝ} {u : ∀ k, (N k).CriticalClass}

/-- **Near solutions without concentration which lose nothing on the ends** have a limit. -/
theorem exists_limit_of_isCalmAt (hN : ∀ k, (N k).term.IsRegular)
    (hQR : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun R) (hQ : Q.HasQuietEnds 𝓠 W.time 𝓑)
    (hA : ∀ n, F.IsConnection (A n)) (hu : ∀ᶠ n in l, A n ∈ W.withLimits u)
    (hF : ∀ x, F.IsCalmAt l A x) (hq : Q.HasQuietTails W.time 𝓑 l A)
    (h0 : ∀ p ∈ errorExponents,
      Tendsto (fun n => eLpNorm (Q.equation (A n)) p T.volume) l (𝓝 0)) :
    ∃ B, F.theory.IsField B ∧ F.IsSolution Q.toFun B ∧ B ∈ W.withLimits u ∧
      Integrable (F.chargeDensity B) T.volume ∧
      Tendsto (fun n => F.charge (A n)) l (𝓝 (F.charge B)) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · obtain ⟨n, hn⟩ := hu.exists
    have h1 (n' : ι) : A n' = A n := Subsingleton.elim _ _
    refine ⟨A n, ⟨hA n, 0, isEmptyElim⟩, ⟨hA n, fun _ => isEmptyElim⟩, hn, ?_, by simp [h1]⟩
    rw [Subsingleton.elim (F.chargeDensity (A n)) 0]
    exact integrable_zero _ _ _
  have h := W.isEndSystem
  obtain ⟨C, hC⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨B, hB, hBb, -, hBn⟩ := hQ.exists_isSolution_isClose h T.finrank_eq hC hA hF
    hq.exists_isQuiet hq.exists_eq h0
  have hBc := hB.isConnection
  have hBs (k : κ) : ∃ R, (W.toEnd k).IsSolutionAfter B R := ⟨R, (hQR k).isSolutionAfter hB⟩
  obtain ⟨K, -, hn⟩ := hBn 1 one_pos
  have key : ∀ᶠ n in l, B ∈ W.withLimits u ∧ F.charge (A n) = F.charge B := by
    filter_upwards [hn, hu, hq.exists_eq] with n hn ⟨A₀, R₀, hA₀, hAn, hc⟩ ⟨R', hR'⟩
    have h1 : F.InClass A₀ B :=
      (InClass.of_isClose hn (hA n) hBc ENNReal.one_ne_top).symm.trans hAn
    refine ⟨⟨A₀, R₀, hA₀, h1, hc⟩, (charge_eq hN hA₀ hAn hc (hA n) fun k => ⟨max (max R R') 0,
      fun t y ht i => ?_⟩).trans (charge_eq hN hA₀ h1 hc hBc hBs).symm⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := (max_lt_iff.1 ht).imp_left max_lt_iff.1
    have h4 := hR' ((W.toEnd k).toEnd.map (t, y))
      (h2.trans_eq (h.apply_map k (t, y) (((W.toEnd k).toEnd.mem_source_map (t, y)).2 h3)).symm)
    rw [Perturbation.equation, Pi.add_apply, hQR k _ (hA n) t y h1] at h4
    exact congrArg (fun a : FormSpace => a i.succ) h4
  have hBu := key.exists.choose_spec.1
  exact ⟨B, ⟨hBc, hBb⟩, hB, hBu, integrable_chargeDensity hN hBc hBu hBs,
    tendsto_nhds_of_eventually_eq (key.mono fun n hn => hn.2)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
