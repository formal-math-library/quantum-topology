/-
Parities and coherent signs of the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineOrder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CoherentSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TermDegrees

/-!
# Parities of the linearised monopole equations

The limits of the linearised monopole equations at the ends of a four-manifold have degrees modulo
two.  At a monopole it is the degree of the critical class, and at complex linear limits it is zero.
The parity of an operator is the sum of the degrees of its limits, up to a constant which depends on
the four-manifold.  So coherent signs exist for all limits and metrics.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Label.degree p s`: the degree of the limit `s`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isGlueing_lines`: operators over the cylinder are glued.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasParity_lines`: **the parities over the cylinder**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_hasParity`: **the parities over a manifold
  with ends**.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.exists_areCoherent`: **coherent signs exist**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Function Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

set_option maxSynthPendingDepth 3

variable {N : SliceDatum}

/-- The degree of a limit, for given degrees `p` of the critical classes.  That of a complex linear
limit is zero. -/
def Label.degree (p : N.CriticalClass → ZMod 2) : N.Label → ZMod 2
  | .inl x => p x.toClass
  | .inr _ => 0

/-- **The operators over the cylinder are glued** from operators over two cylinders. -/
theorem isGlueing_lines (hN : N.HasRegularLines) (ε : ℝ) (hε : ε * ε = 1) (a : ℝ)
    (r s t : N.Label) : IsGlueing atTop (N.cuts ε hε a) (N.lines ε hε r.term t.term)
      (N.lines ε hε r.term s.term) (N.lines ε hε s.term t.term) :=
  MetricBundle.isGlueing_lineOperators (Ψ := N.metric.cylinderEnd ε hε) (F := N.pairs)
    (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs (β := Label.term)
    (isInvertible_line hN) a r s t

section Degrees

variable {d : N.InvertibleTerm → ZMod 2} (hd : N.IsDegree d) (hN : N.HasRegularLines)

include hd hN

/-- Gauge transformations keep the degrees. -/
private theorem IsDegree.apply_smul (g : N.turns) (s : N.Label) :
    d ⟨(g • s).term, isInvertible_line hN _⟩ = d ⟨s.term, isInvertible_line hN s⟩ := by
  let β : N.ComplexTerm := Classical.arbitrary _
  have h0 (β : N.ComplexTerm) : d ⟨β.1, β.2.2⟩ = 0 := hd.eq_zero _ (line_comp_jetsI β.2.1)
  obtain ⟨p, q, S, hS, i⟩ :=
    (isGlueing_lines hN 1 (one_mul 1) 0 s s (.inr β)).second.exists_isInvertible
  have h1 := hd.hasParity ⟨s.term, isInvertible_line hN s⟩ ⟨β.1, β.2.2⟩ hS i
  have h2 : corner (carried (N.jetTurns g) (N.lpTurns g) S) ∈
      N.lines 1 (one_mul 1) (g • s).term (g • β).1 :=
    mem_of_eq_of_mem (corner_carried S) ((isLineAction 1 (one_mul 1) carriesTerm_smul).mem g hS)
  have h3 := hd.hasParity ⟨(g • s).term, isInvertible_line hN _⟩ ⟨(g • β).1, (g • β).2.2⟩ h2
    (isInvertible_carried i)
  rw [h0, add_zero] at h1 h3
  exact h3.symm.trans h1

/-- The degree of a limit is that of the critical class. -/
private theorem IsDegree.eq_degree (o : N.OrientationData) {p : N.CriticalClass → ZMod 2}
    (hp : ∀ a, p a = ((o.framing a).n + (o.framing a).m : ℕ)) (s : N.Label) :
    d ⟨s.term, isInvertible_line hN s⟩ = s.degree p := by
  match s with
  | .inr β => exact hd.eq_zero _ (line_comp_jetsI β.2.1)
  | .inl x =>
    obtain ⟨ha, hf⟩ := o.isOrientation x.toClass
    have hr := x.toClass.radius_ne_zero ha
    have hy := x.toClass.isRepresentedBy_blowDown ha
    obtain ⟨g, hg, hx⟩ := hy.iff.1 x.isRepresentedBy
    let g' : N.turns := ⟨fun z => ⟨g z, mem_sphere_zero_iff_norm.2 (hg.2 z)⟩, hg.1⟩
    let y : N.Monopole := ⟨_, hy.isGenerator⟩
    have hgx : g' • y = x := Subtype.ext hx.symm
    have h2 := hd.apply_smul hN g' (.inl y)
    have h3 := hd.eq_framing (blowUp_blowDown ha.choose.1 hr ▸
      (hN.isNondegenerate hy.isMonopole).2) hr hf hy.isMonopole.smooth
      (t := ⟨Label.term (.inl y), isInvertible_line hN (.inl y)⟩) rfl
    have h4 : (.inl x : N.Label) = g' • .inl y := congrArg Sum.inl hgx.symm
    refine (congrArg (fun s : N.Label => d ⟨s.term, isInvertible_line hN s⟩) h4).trans
      ((h2.trans h3.symm).trans ((congrArg _ (add_comm _ _)).trans (hp _).symm))

/-- The parities at an end of the sign `1`. -/
private theorem IsDegree.hasParity_term (o : N.OrientationData) {p : N.CriticalClass → ZMod 2}
    (hp : ∀ a, p a = ((o.framing a).n + (o.framing a).m : ℕ)) (s t : N.Label) :
    HasParity (N.lines 1 (one_mul 1) s.term t.term) (s.degree p + t.degree p) :=
  (congrArg (HasParity _) (congrArg₂ (· + ·) (hd.eq_degree hN o hp s)
    (hd.eq_degree hN o hp t))).mp
      (hd.hasParity ⟨s.term, isInvertible_line hN s⟩ ⟨t.term, isInvertible_line hN t⟩)

end Degrees

/-- The cylinder over an end of the other sign. -/
private theorem lines_eq_of_neg {ε : ℝ} (hε : ε * ε = 1) (h : ε = -1) (β₀ β₁ : N.ZeroTerm) :
    N.lines ε hε β₀ β₁ = N.lines 1 (one_mul 1) β₁ β₀ := by
  subst h
  have h := MetricBundle.lineOperators_neg (T := N.metric) (hε := one_mul 1) (F := N.pairs)
    (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) hε β₀ β₁
  exact h

/-- **The parities of the operators over the cylinder** are the sums of the degrees of the limits.
-/
theorem hasParity_lines (hN : N.HasRegularLines) (o : N.OrientationData)
    {p : N.CriticalClass → ZMod 2} (hp : ∀ a, p a = ((o.framing a).n + (o.framing a).m : ℕ))
    (ε : ℝ) (hε : ε * ε = 1) (s t : N.Label) :
    HasParity (N.lines ε hε s.term t.term) (s.degree p + t.degree p) := by
  have h (s t : N.Label) := N.exists_isDegree.choose_spec.hasParity_term hN o hp s t
  rcases mul_self_eq_one_iff.1 hε with rfl | h1
  · exact h s t
  · rw [lines_eq_of_neg hε h1, add_comm (s.degree p)]
    exact h t s

end SliceDatum

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} (W : S.Ends N ε) (hN : ∀ k, (N k).IsRegular)
  (o : ∀ k, (N k).OrientationData) {p : ∀ k, (N k).CriticalClass → ZMod 2}
  (hp : ∀ k a, p k a = (((o k).framing a).n + ((o k).framing a).m : ℕ))

include hN hp

/-- **The parities of the operators with given limits** are the sums of the degrees of the limits,
up to a constant. -/
theorem exists_hasParity :
    ∃ c, ∀ x G, HasParity (W.operators x G) (c + ∑ k, (x k).degree (p k)) := by
  classical
  have h : ∃ c, ∀ x, HasParity (W.operators x 1) (c + ∑ k, (x k).degree (p k)) :=
    HasEnds.exists_hasParity ((W.hasEnds_isMoving hN).1 1) fun k =>
      (N k).hasParity_lines (hN k).hasRegularLines (o k) (hp k) (ε k) (W.sign_mul_self k)
  exact h.imp fun c hc x => ((W.hasEnds_isMoving hN).2 x).hasParity (hc x)

variable [DecidableEq κ] {σ₀ : ∀ k, (N k).Label → (N k).Label →
    BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {R : Type*} [LinearOrder R] {r : κ → R}

/-- **Coherent signs exist** for all limits and metrics, if the ends on each side are ordered and if
the signs over the cylinders multiply in the order of time. -/
theorem exists_areCoherent
    (hσ₀ : ∀ k s t, Orients ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hm : ∀ k (r s t : (N k).Label), ∃ᶠ b : Ioi (0 : ℝ) in atTop,
      Multiplies atTop ((N k).cuts (ε k) (W.sign_mul_self k) b)
        (if ε k = 1 then (-1) ^ ((r.degree (p k) + s.degree (p k)) *
          (s.degree (p k) + t.degree (p k))).val else 1)
        ((N k).lines (ε k) (W.sign_mul_self k) r.term t.term) (σ₀ k r t)
        ((N k).lines (ε k) (W.sign_mul_self k) r.term s.term) (σ₀ k r s)
        ((N k).lines (ε k) (W.sign_mul_self k) s.term t.term) (σ₀ k s t))
    (hr : ∀ j k, ε j = ε k → r j = r k → j = k) {a : (∀ k, (N k).Label) → ZMod 2}
    (ha : ∀ x G, HasParity (W.operators x G) (a x)) :
    ∃ σ, W.AreCoherent (endSign ε r (fun k s => s.degree (p k)) a) σ₀ σ := by
  have h : ∃ c, (∀ x G, HasParity (W.operators x G) (c + ∑ k, (x k).degree (p k))) ∧
      ∃ σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume),
        (∀ x, OrientsMoving S.metricOperator (W.operators x) (σ x)) ∧ ∀ x k t G,
        Multiplies atTop (W.pieces k)
          (endSign ε r (fun k s => s.degree (p k)) (fun x => c + ∑ k, (x k).degree (p k)) x k t)
          (W.operators (update x k t) G) (σ (update x k t) G) (W.operators x G) (σ x G)
          ((N k).lines (ε k) (W.sign_mul_self k) (x k).term t.term) (σ₀ k (x k) t) :=
    HasEnds.exists_orientsMoving_endSign (W.hasEnds_isMoving hN).1 (W.hasEnds_isMoving hN).2 hσ₀ hm
      (fun k => (N k).hasParity_lines (hN k).hasRegularLines (o k) (hp k) (ε k) (W.sign_mul_self k))
      W.sign_mul_self hr
  obtain ⟨c, hc, σ, hσ, hσ'⟩ := h
  obtain rfl : a = fun x => c + ∑ k, (x k).degree (p k) := funext fun x =>
    (ha x 1).unique (hc x 1) ((hσ x).isOperatorClass 1)
  exact ⟨σ, hσ, hσ'⟩

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
