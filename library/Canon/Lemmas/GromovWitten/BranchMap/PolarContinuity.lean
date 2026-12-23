/-
The branch map of polar parts is continuous.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Continuity
import Canon.Lemmas.GromovWitten.BranchMap.FrameCoordinates
import Canon.Lemmas.GromovWitten.BranchMap.PolarBundle
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy

/-!
# Continuity of the branch map

The centred power sums of the branch divisor are continuous functions of the curve and of the vector
that describes the polar parts at the marks.

## Main results

* `GromovWitten.continuousOn_branchPowerSum`: in the frames over a model family.
* `GromovWitten.continuousOn_branchMap`: on the total space of the polar bundle.
-/

open Set Filter Topology
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ}

/-- **Continuity of the branch map**: over a model family the centred power sums of the branch
divisor are continuous in the curve and in the vector of polar parts, read in the frames of the
tangent lines at the marks, as far as there are functions with these polar parts. -/
theorem continuousOn_branchPowerSum (hμ : ∀ i, 0 < μ i) {N : ℕ} (hμN : ∀ i, μ i ≤ N)
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hz : IsMarkCoordinates (N + 1) z)
    {C : StableNodalCurve g n} (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r) (l : ℕ) :
    ContinuousOn (fun q : (Fin F.paramDim → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) =>
        branchPowerSum (F.curveFamily hN q.1) (z _)
          (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2)) l)
      {q | ‖F.paramEquiv q.1‖ < 1 / 8 ∧ ∃ f, IsPolarFunction (F.curveFamily hN q.1)
        (polarParts (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2)) (z _)) f} := by
  classical
  set S := {q : (Fin F.paramDim → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) | ‖F.paramEquiv q.1‖ < 1 / 8 ∧
    ∃ f, IsPolarFunction (F.curveFamily hN q.1)
      (polarParts (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2)) (z _)) f}
  set Φ : ∀ q : (Fin F.paramDim → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)),
      (F.curveFamily hN q.1).carrier → ℂ := fun q => if h : ∃ f, IsPolarFunction
    (F.curveFamily hN q.1) (polarParts (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2))
      (z _)) f then h.choose else 0
  have hΦ : ∀ q ∈ S, IsPolarFunction (F.curveFamily hN q.1) (polarParts
      (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2)) (z _)) (Φ q) := fun q hq => by
    simp only [Φ, dif_pos hq.2]
    exact hq.2.choose_spec
  have hR : ∀ q ∈ S, IsPolarFunction (F.curveFamily hN q.1)
      (polarParts q.2 (frameCoordinate F hN z q.1)) (Φ q) := fun q hq => by
    rw [← polarParts_frame]
    exact hΦ q hq
  intro q₀ hq₀
  have key := tendsto_centredPowerSum_branchDivisor (F := F) (hN := hN) (l := 𝓝[S] q₀)
    (w := fun q => F.familyParam q.1) (hw := fun q => F.norm_familyParam_lt q.1)
    (w₀ := F.familyParam q₀.1) (hw₀ := F.norm_familyParam_lt q₀.1) ?_ hμ
    (Q := fun q i => polarPolynomial (μ i) (q.2 i).2)
    (Q₀ := fun i => polarPolynomial (μ i) (q₀.2 i).2)
    (fun q i => ⟨monic_polarPolynomial _, natDegree_polarPolynomial _,
      eval_zero_polarPolynomial (hμ i) _⟩) (fun i => ⟨monic_polarPolynomial _,
        natDegree_polarPolynomial _, eval_zero_polarPolynomial (hμ i) _⟩) ?_
    (u := fun q i => (q.2 i).1) (u₀ := fun i => (q₀.2 i).1) ?_ hμN
    (z := fun q => frameCoordinate F hN z q.1) (z₀ := frameCoordinate F hN z q₀.1) ?_ ?_ ?_
    (Φ := Φ) ?_ (Φ₀ := Φ q₀) ?_ l
  · have hval : ∀ q ∈ S, branchPowerSum (F.curveFamily hN q.1) (z _)
        (fun i => ((markFrame F hN i q.1).symm (q.2 i).1, (q.2 i).2)) l = centredPowerSum l
          (branchDivisor (F.curveFamily hN q.1) (fun i => polarPolynomial (μ i) (q.2 i).2)
            (fun i => (q.2 i).1) (Φ q)) := fun q hq => by
      rw [(hΦ q hq).branchPowerSum_eq, polarBranch, branchDivisor_congr]
      exact fun i => LinearEquiv.map_eq_zero_iff _
    rw [ContinuousWithinAt, hval q₀ hq₀]
    exact key.congr' (eventually_mem_nhdsWithin.mono fun q hq => (hval q hq).symm)
  · have hp : Tendsto (fun q : (Fin F.paramDim → ℂ) × (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) =>
        F.paramEquiv q.1) (𝓝[S] q₀) (𝓝 (F.paramEquiv q₀.1)) :=
      (F.paramEquiv.continuous.comp continuous_fst).continuousWithinAt
    rw [F.familyParam_eq hq₀.1]
    exact hp.congr' (eventually_mem_nhdsWithin.mono fun q hq => (F.familyParam_eq hq.1).symm)
  · intro i j
    simp only [coeff_polarPolynomial]
    split_ifs
    · exact tendsto_const_nhds
    · exact Continuous.continuousWithinAt (by fun_prop)
    · exact tendsto_const_nhds
  · exact fun i => Continuous.continuousWithinAt (f := fun q : (Fin F.paramDim → ℂ) ×
      (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) => (q.2 i).1) (by fun_prop)
  · exact Eventually.of_forall fun q i =>
      ⟨hz.mdifferentiableAt_frameCoordinate q.1 i, hz.frameCoordinate_mark q.1 i⟩
  · exact fun i => ⟨hz.mdifferentiableAt_frameCoordinate q₀.1 i, hz.frameCoordinate_mark q₀.1 i,
      deriv_comp_discPoint_ne_zero _ (hz.mdifferentiableAt_frameCoordinate q₀.1 i).self_of_nhds
        (hz.curveDeriv_frameCoordinate_ne_zero q₀.1 i)⟩
  · exact fun i j hj => (hz.continuousOn_frameCoordinate i hj q₀.1 hq₀.1).comp
      (f := Prod.fst) (s := S) (x := q₀) continuous_fst.continuousWithinAt fun q hq => hq.1
  · exact eventually_mem_nhdsWithin.mono hR
  · exact hR q₀ hq₀

variable {k : Fin n → ℕ} {N : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}

/-- **Continuity of the branch map** where the pairing with the differentials vanishes. -/
theorem continuousOn_branchMap (hg : 2 < 2 * g + n) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (r : ℕ) {κ : Type} [Finite κ]
    (e : κ ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1)) :
    ContinuousOn (X := ((polarBundle g μ k).reindex e).Total) (branchMap (μ := μ) (k := k) z r)
      {x | ∀ C v, x = .mk v → polarForm (μ := μ) (k := k) hz C v = 0} := by
  refine CurveBundle.Total.continuousOn_of_frames hg fun {C} F hN' y hy =>
    tendsto_pi_nhds.2 fun l => ?_
  let T : (Fin F.paramDim → ℂ) × (κ → ℂ) → (Fin F.paramDim → ℂ) × ∀ i, ℂ × (Fin (μ i - 1) → ℂ) :=
    fun q => (q.1, fun i => (q.2 (e.symm ⟨i, .inl ()⟩), fun j => q.2 (e.symm ⟨i, .inr j⟩)))
  have hT : Continuous T := by fun_prop
  have h1 : ∀ᶠ q : (Fin F.paramDim → ℂ) × (κ → ℂ) in 𝓝 (0, y), ‖F.paramEquiv q.1‖ < 1 / 8 :=
    (F.paramEquiv.continuous.comp continuous_fst).norm.continuousAt.eventually_lt
      continuousAt_const (by simp)
  have h2 : Tendsto T (𝓝[CurveBundle.Total.ofFrame ((polarBundle g μ k).reindex e) F hN' ⁻¹'
      {x | ∀ C v, x = .mk v → polarForm (μ := μ) (k := k) hz C v = 0}] (0, y))
      (𝓝[{q | ‖F.paramEquiv q.1‖ < 1 / 8 ∧ ∃ f, IsPolarFunction (F.curveFamily hN' q.1)
        (polarParts (fun i => ((markFrame F hN' i q.1).symm (q.2 i).1, (q.2 i).2)) (z _)) f}]
          (T (0, y))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds h1] with q hq hq'
    exact ⟨hq', (polarForm_eq_zero_iff hz _).1 (hq _ _ rfl)⟩
  have h3 := (continuousOn_branchPowerSum hμ hN hz F hN' (l + 2) (T (0, y))
    ⟨h1.self_of_nhds, (polarForm_eq_zero_iff hz _).1 (hy _ _ rfl)⟩).tendsto.comp h2
  have h4 : ∀ q, branchMap (μ := μ) (k := k) z r
      (CurveBundle.Total.ofFrame ((polarBundle g μ k).reindex e) F hN' q) l = branchPowerSum
        (F.curveFamily hN' q.1) (z _)
          (fun i => ((markFrame F hN' i q.1).symm ((T q).2 i).1, ((T q).2 i).2)) (l + 2) :=
    fun q => branchMap_mk hz hN hμ _ l
  simp only [h4]
  exact h3

end GromovWitten
