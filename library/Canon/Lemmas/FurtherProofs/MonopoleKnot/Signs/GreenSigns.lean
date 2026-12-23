/-
The signs over a manifold with ends as signs of operators on paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ValueMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LateCutoff
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SlicePaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ValueSigns

/-!
# Signs over a manifold with ends on paths

Let the manifold be a cylinder, whose metric may move in the middle.  Then pairs over the manifold
are paths, and if an end is cut off, they are cut like paths.  So coherent signs of the linearised
monopole equations become signs of operators on paths.  They multiply with the signs of the
operators with Green operators at the ends.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.isCarried_values`: **the ends are cut like paths.**
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.exists_greenSigns`: **signs on paths.**
-/

open scoped ContDiff
open Function Set Filter MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SpincBundle.Ends

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

section Cuts

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) {k : κ} {D : SliceDatum}
  {j : OpenPartialHomeomorph (ℝ × D.Slice) M} (hs : j.source = univ) (ht : j.target = univ)
  {s : D.Slice → (N k).Slice} (hs' : Surjective s) {c : ℝ}
  (hc : ∀ p : ℝ × D.Slice, 0 < ε k * p.1 → W.map k (p.1, s p.2) = j (p.1 + ε k * c, p.2))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hs ht hs' hc in
private theorem neckLeft_eq {r : ℝ} (hr : 0 < r) (p : ℝ × D.Slice) :
    PropertyP.neckLeft ((ε k * p.1 + 2 * (-(3 + c) / 2)) / r - 1) =
      PropertyP.neckLeft
        (lateTimeOn W.time (fun k => (W.toEnd k).toMetricEnd) {k} (j p) / r - 1) := by
  have h0 (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have hj' (q) : j.symm (j q) = q := j.left_inv (hs ▸ mem_univ q)
  have h1 := W.isEndSystem.neckLeft_lateTimeOn (k := k)
    (s := fun y => ε k * (j.symm y).1 + (1 - c)) (fun q hq => ?_) (fun y hy => ?_) hr (j p)
  · refine (h1.trans (congrArg _ ?_)).symm
    rw [hj']
    ring
  · obtain ⟨t, y⟩ := q
    obtain ⟨y, rfl⟩ := hs' y
    show ε k * (j.symm (W.map k (t, s y))).1 + (1 - c) = ε k * t + 1
    rw [hc (t, y) ((W.mem_source_map k _).1 hq), hj', mul_add, h0]
    ring
  · have h2 : 0 < ε k * ((j.symm y).1 - ε k * c) := by
      rw [mul_sub, h0]
      linarith
    have h3 := hc ((j.symm y).1 - ε k * c, (j.symm y).2) h2
    rw [sub_add_cancel, j.right_inv (ht ▸ mem_univ y)] at h3
    exact h3 ▸ (W.map k).map_source ((W.mem_source_map k _).2 h2)

variable {a : S.pairs.jets ≃L[ℝ] D.spinc.pairs.jets}
  {b : Lp PairSpace 2 T.volume ≃L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
  {a₀ : (N k).spinc.pairs.jets ≃L[ℝ] D.spinc.pairs.jets}
  {b₀ : Lp PairSpace 2 (N k).metric.cylinder.volume ≃L[ℝ]
    Lp PairSpace 2 D.metric.cylinder.volume}

include hs ht hs' hc in
/-- The end is cut like the cylinder over a slice. -/
private theorem isCarried_pieces_along
    (ha : IsCarriedAlong a b j (fun _ => .id ℝ _) fun _ => .id ℝ _)
    (ha₀ : IsCarriedAlong a₀ b₀ (fun p => (p.1, s p.2)) (fun _ => .id ℝ _) fun _ => .id ℝ _)
    (r : Ioi (0 : ℝ)) : (W.pieces k r).IsCarried
      (D.cuts (ε k) (W.sign_mul_self k) (-(3 + c) / 2) r) a b (a.prodCongr a₀)
        (b.prodCongr b₀) := by
  refine LongNeck.isCarried_pieces ha ha ha₀ (fun p => W.neckLeft_eq hs ht hs' hc r.2 p)
    (fun _ => rfl) (fun _ _ => ⟨rfl, rfl, rfl⟩) fun p hp => ⟨?_, rfl, rfl⟩
  have h3 : -ε k * p.1 < 3 / 2 * r := hp
  have h4 : 0 < (r : ℝ) := r.2
  refine Eq.trans ?_ (hc (p.1 + ε k * (2 * r + 3), p.2) ?_).symm
  · exact congrArg (fun t => j (t, p.2))
      (show p.1 + ε k * (2 * r - 2 * (-(3 + c) / 2)) = p.1 + ε k * (2 * r + 3) + ε k * c by ring)
  · dsimp only
    rw [mul_add, ← mul_assoc, W.sign_mul_self]
    linarith

include hs ht hs' hc in
/-- **The ends are cut like paths** of pairs over a slice. -/
theorem isCarried_values (ha : IsCarriedAlong a b j (fun _ => .id ℝ _) fun _ => .id ℝ _)
    (ha₀ : IsCarriedAlong a₀ b₀ (fun p => (p.1, s p.2)) (fun _ => .id ℝ _) fun _ => .id ℝ _)
    {e : Lp PairSpace 2 (N k).metric.cylinder.volume ≃L[ℝ]
      SquarePaths (Completion (SmoothSection D.pairs))} (he : ∀ f, D.valuePaths (b₀ f) = e f)
    (r : Ioi (0 : ℝ)) : (W.pieces k r).values.IsCarried
      (timePieces (W.sign_mul_self k) (-(3 + c) / 2) r) (b.trans D.valuePaths)
        (b.trans D.valuePaths) ((b.trans D.valuePaths).prodCongr e)
          ((b.trans D.valuePaths).prodCongr e) := by
  obtain rfl : b₀.trans D.valuePaths = e := ContinuousLinearEquiv.ext (funext he)
  have h1 := W.isCarried_pieces_along hs ht hs' hc ha ha₀ r
  have h2 := D.isCarried_valuePaths (W.sign_mul_self k) (-(3 + c) / 2) r
  have h3 (f) := (h2.cutF (b f)).trans (congrArg (D.valuePaths.prodCongr D.valuePaths) (h1.cutF f))
  have h4 (f) := (h2.glueF (b.prodCongr b₀ f)).trans (congrArg D.valuePaths (h1.glueF f))
  exact ⟨h3, h3, h4, h4⟩

end Cuts

section Signs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Operators over the cylinder on paths in an isomorphic space. -/
private theorem hull_carriedClass_lines {N : SliceDatum} {β : N.ZeroTerm}
    (hβ : (N.line (.const ℝ β)).IsInvertible) (A : Completion (SmoothSection N.pairs) ≃L[ℝ] V)
    {ε : ℝ} (hε : ε * ε = 1) (β₀ β₁ : N.ZeroTerm) :
    hull (carriedClass ((SliceDatum.jetPaths hβ).trans (pathEquiv A))
      (N.valuePaths.trans (pathEquiv A)) (N.lines ε hε β₀ β₁)) =
        greenHull ε (operatorEquiv A (N.green β)) (A.arrowCongr A (β₀ - β))
          (A.arrowCongr A (β₁ - β)) := by
  rw [← carriedClass_greenHull, greenHull, ← SliceDatum.carriedClass_lines hβ hε,
    ← hull_carriedClass]
  rfl

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}
  {χ : (∀ k, (N k).Label) → ∀ k, (N k).Label → ℤ}
  {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  [CompleteSpace V]

/-- **Signs over a manifold with ends on paths.**  They multiply with the signs of operators with
Green operators at the ends. -/
theorem AreCoherent.exists_greenSigns (hσ : W.AreCoherent χ σ₀ σ) (hN : ∀ k, (N k).IsRegular)
    {x₀ : ∀ k, (N k).Label} {G : T.Metric} {K : S.pairs.jets ≃L[ℝ] Lp PairSpace 2 T.volume}
    (hK : K.toContinuousLinearMap ∈ W.operators x₀ G)
    (h₀ : ∀ k, ((N k).line (.const ℝ (x₀ k).term)).IsInvertible)
    {b : Lp PairSpace 2 T.volume ≃L[ℝ] SquarePaths V}
    {A : ∀ k, Completion (SmoothSection (N k).pairs) ≃L[ℝ] V} {a : κ → ℝ}
    (hb : ∀ k r, (W.pieces k r).values.IsCarried (timePieces (W.sign_mul_self k) (a k) r) b b
      (b.prodCongr ((N k).valuePaths.trans (pathEquiv (A k))))
      (b.prodCongr ((N k).valuePaths.trans (pathEquiv (A k))))) :
    ∃ ς : (∀ k, (N k).Label) → BorderFunction (SquarePaths V) (SquarePaths V),
      (∀ x, Orients (W.valueOperators K b x G) (ς x) ∧
        ∀ p q, ∀ S : S.pairs.jets × (Fin p → ℝ) →L[ℝ] Lp PairSpace 2 T.volume × (Fin q → ℝ),
          corner S ∈ W.operators x G → S.IsInvertible →
            ς x (carried (K.trans b) b S) = σ x G S) ∧
      ∀ k x t,
        IsGlueing atTop (timePieces (W.sign_mul_self k) (a k))
          (W.valueOperators K b (update x k t) G) (W.valueOperators K b x G)
          (greenHull (ε k) (operatorEquiv (A k) ((N k).green (x₀ k).term))
            ((A k).arrowCongr (A k) ((x k).term - (x₀ k).term))
            ((A k).arrowCongr (A k) (t.term - (x₀ k).term))) ∧
        ∀ {τ : BorderFunction (SquarePaths V) (SquarePaths V)},
          Orients (greenHull (ε k) (operatorEquiv (A k) ((N k).green (x₀ k).term))
            ((A k).arrowCongr (A k) ((x k).term - (x₀ k).term))
            ((A k).arrowCongr (A k) (t.term - (x₀ k).term))) τ →
          (∀ p q (S : (N k).spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
            Lp PairSpace 2 (N k).metric.cylinder.volume × (Fin q → ℝ)),
              corner S ∈ (N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term →
                S.IsInvertible → τ (carried ((SliceDatum.jetPaths (h₀ k)).trans (pathEquiv (A k)))
                  ((N k).valuePaths.trans (pathEquiv (A k))) S) = σ₀ k (x k) t S) →
          Multiplies atTop (timePieces (W.sign_mul_self k) (a k)) (χ x k t)
            (W.valueOperators K b (update x k t) G) (ς (update x k t))
            (W.valueOperators K b x G) (ς x)
            (greenHull (ε k) (operatorEquiv (A k) ((N k).green (x₀ k).term))
              ((A k).arrowCongr (A k) ((x k).term - (x₀ k).term))
              ((A k).arrowCongr (A k) (t.term - (x₀ k).term))) τ := by
  have h1 (k : κ) (u) : ((SliceDatum.jetPaths (h₀ k)).trans (pathEquiv (A k))) u =
      ((N k).valuePaths.trans (pathEquiv (A k))) ((x₀ k).operator u) :=
    congrArg (pathEquiv (A k)) (SliceDatum.jetPaths_apply (h₀ k) u)
  have h2 := hσ.exists_valueSigns hN hK h1 (fun k => isExhausting_timePieces _ (a k)) hb
  simp only [hull_carriedClass_lines] at h2
  exact h2

end Signs

end FurtherProofs.MonopoleKnot.SpincBundle.Ends
