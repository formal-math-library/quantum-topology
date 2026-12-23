/-
Complete data over orbifolds with a given metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.MetricFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.Complete
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylindricalData
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTerm

/-!
# Complete data with a given metric

A metric over an orbifold with ends, which is constant on the ends, and the given term there are
complete after a small change of the term on the ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLateTerm.exists_isOver`: the metric with the
  given term.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLateTerm.exists_isComplete`: complete data.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {R c : ℝ}

/-- **One metric with the given term** as a constant family.  On the ends the metric is constant
from the time `q` on. -/
theorem QuaternionBundle.Ends.IsLateTerm.exists_isOver (hQ : W.IsLateTerm Q R) {q : ℝ} (hq : q < R)
    (hRc : R ≤ c) (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c) {G : T.Stretch}
    (hG : ∀ x, IsStraight (G.toFun x)) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ x ∉ K, G.toFun x = 1) (hGW : ∀ x, q < W.time x → G.toFun x = 1) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] : ∃ P : Family F Λ, P.IsOver W Q ∧
      P.IsCylindricalAfter W c ∧ ∀ l, P.metric l = G ∧ P.term l = Q.toFun := by
  have hW : Continuous W.time := W.isEndSystem.contMDiff.continuous
  obtain ⟨P, hPQ, hPK, hPI, hP⟩ := Family.exists_of_metrics (Λ := Λ) Q
    (MetricFrame.isSmoothFamily_const G)
    (hK.inter_right (isClosed_le hW (continuous_const (y := q)))) fun _ x hx => by
      by_cases h : x ∈ K
      · exact hGW x (not_le.1 fun h' => hx ⟨h, h'⟩)
      · exact hGK x h
  have h1 : P.fixedTerm.IsLocalOver fun x => max c (W.time x) :=
    hPQ ▸ hQ.isLocalOver.mono fun x y h => by rw [h]
  have h2 (k) : (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun c := hPQ ▸ hQc k
  have h3 (l : Λ) (x : M) : IsStraight ((P.metric l).toFun x) := (hP l).1 ▸ hG x
  refine ⟨P, ⟨⟨h3, ⟨c, h2⟩, c, h1, hPI.elim⟩, hPQ, fun l x hx => ?_⟩,
    ⟨h3, fun hx => ?_, h2, h1, hPI.elim⟩, hP⟩
  · have h4 : R ≤ W.time x := closure_minimal hQ.le_time (isClosed_le continuous_const hW) hx
    filter_upwards [(isOpen_lt continuous_const hW).mem_nhds (hq.trans_le h4)] with y hy
    exact (hP l).1 ▸ hGW y hy
  · rw [hPK] at hx
    exact le_trans hx.2 (hq.le.trans hRc)

variable [J.Boundaryless] [I.Boundaryless] [T2Space M] [Finite κ]

/-- **Complete data with a given metric.**  Their term is near the given one. -/
theorem QuaternionBundle.Ends.IsLateTerm.exists_isComplete (hQ : W.IsLateTerm Q R) (hR : 0 < R)
    (hRc : R ≤ c) (hQc : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun c)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    {G : T.Stretch} (hG : ∀ x, IsStraight (G.toFun x)) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ x ∉ K, G.toFun x = 1) (hGW : ∀ x, 0 < W.time x → G.toFun x = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Family F Unit, P.IsIn W Q (W.lateData R) ∧ P.IsCylindricalAfter W (c + 2) ∧
      P.IsComplete W ∧ P.metric () = G ∧
        ∀ A, F.IsConnection A → ∀ x, ‖P.term () A x - Q.toFun A x‖ ≤ δ := by
  have _ (k) := (hN k).connectedSpace
  have _ (k) := (hN k).finite
  have := OrbifoldSpace.sigmaCompactSpace_quotient I M
  obtain ⟨P₀, h1, h2, h3⟩ := hQ.exists_isOver hR hRc hQc hG hK hGK hGW (Λ := Unit)
  have h4 : P₀.IsIn W Q (W.lateData R) := ⟨h1, fun l => by
    rw [(h3 l).1, (h3 l).2]
    exact ⟨hGW, fun A x hx => Q.eq_zero fun h => (hQ.le_time x h).not_gt hx, hQ.isLate⟩⟩
  obtain ⟨P, h4, h5, h6, h7, h8⟩ := h4.exists_isComplete_near h2 (hR.le.trans hRc) hRc
    ((QuaternionBundle.Ends.isLateClosed_lateData hR).isContinuationClass hR hM) hM
      (fun k => (hN k).isRegular) h𝓣 hδ
  refine ⟨P, h4, h5, h6, (congrFun h7 ()).trans (h3 ()).1, fun A hA x => ?_⟩
  rw [← (h3 ()).2]
  exact h8 A hA x

end FurtherProofs.Orbifold
