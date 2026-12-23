/-
Transported signs of framings of operators with given limits, which are switched at another time.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.TransportedSigns

/-!
# Transported signs for given limits

The terms of a family of operators over `ℝ × S³` depend on two times, which change places.  At both
ends of the family the operator is glued from two others, whose limits are given terms or their
complex linear parts.  So transport along the family compares the framings of four operators.

## Main result

* `FurtherProofs.Orbifold.WeightedSpaces.isTransportSign_iff_of_areLimitSigns`
-/

open scoped Manifold Quaternion BoundedContinuousFunction RealInnerProductSpace Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm Multiplies Orients cylinderSymbol diagonal
  imaginaryPair imaginarySymbol imaginary pairSymbol pairsIn valuesIn)

set_option maxSynthPendingDepth 3

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {ε : ℝ} (hε : ε * ε = 1)

/-- **Signs that multiply** are coherent signs for the operators on pairs. -/
theorem areLineSigns_of_multiplies {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (h1 : ∀ s, (N.line (.const ℝ (β s))).IsInvertible)
    (h2 : ∀ s t, Orients (N.lines ε (β s) (β t)) (σ s t))
    (h3 : ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop, Multiplies atTop (N.cuts ε hε a) 1
      (N.lines ε (β r) (β t)) (σ r t) (N.lines ε (β r) (β s)) (σ r s) (N.lines ε (β s) (β t))
        (σ s t)) :
    AreLineSigns (Ψ := N.frame.cylinderEnd ε hε) (F := N.bundle.imaginaryPairs)
      (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
      N.bundle.imaginaryPairs.isIdentification_translate β
      fun s t => (σ s t).carried N.bundle.toPairJets (toPairs N.frame) := by
  simp only [line_eq hε] at h1
  simp only [lines_eq hε] at h2 h3
  exact AreLineSigns.toPairs (Ψ := N.frame.cylinderEnd ε hε) (F := N.bundle)
    (hF' := fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
      ⟨h1, h2, h3⟩

end SliceDatum

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {v : N.UnitForm}

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {K : C(EReal × EReal, N.ZeroTerm)}
  {D : ℝ → ℝ → PairPath → PairPath} {ι : Type*} {x : ι → N.ZeroTerm} {ε₀ : ℝ}
  {ς : ι ⊕ ι → ι ⊕ ι → N.WeightSigns} {i i' j j' : ι ⊕ ι} {b c f g : Border PairPath PairPath}
  {sb sc sf sg s : ℤ}

private theorem pairLine_eq (K : C(EReal × EReal, N.ZeroTerm)) (z : N.ZeroTerm) (p q : EReal) :
    N.pairLine (diagonal K p q - .const ℝ z) =
      diagonalOperator (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs)
        (cylinderSymbol pairSymbol) (K - .const _ z) p q := by
  unfold SliceDatum.pairLine diagonalOperator MetricBundle.lineOperator
  rfl

private theorem isCompactBorder_classBorder (𝒮 : WeightedSpaces N V G) (ε : ℝ)
    (hb : (cylinderData V G).IsTestBorder b) :
    IsCompactBorder (𝒮.unknowns ε) (𝒮.values ε) (cylinderData V G).forms 𝒮.path
      (classBorder b) := by
  have h1 := 𝒮.isCompactBorder_biUnion hb {ε}
  simp only [mem_singleton_iff, iUnion_iUnion_eq_left, iInter_iInter_eq_left] at h1
  exact h1

/-- **The transported sign** along operators which are switched at another time is the product of
the signs of four framings. -/
theorem isTransportSign_iff_of_areLimitSigns (hς : SliceDatum.AreLimitSigns v x ε₀ ς)
    (hD : ∀ p q : ℝ, 𝒮.IsLine (D p q) (diagonal K p q))
    (hx : K (⊤, ⊥) = i.elim x fun k => v.complexPart (x k))
    (hx' : K (⊥, ⊥) = i'.elim x fun k => v.complexPart (x k))
    (hy : K (⊤, ⊤) = j.elim x fun k => v.complexPart (x k))
    (hy' : K (⊥, ⊤) = j'.elim x fun k => v.complexPart (x k))
    (hb : (cylinderData V G).IsTestBorder b) (hc : (cylinderData V G).IsTestBorder c)
    (hf : (cylinderData V G).IsTestBorder f) (hg : (cylinderData V G).IsTestBorder g)
    (hb' : 𝒮.HasSign (diagonal K ⊤ 0) (ς j i) b sb)
    (hc' : 𝒮.HasSign (diagonal K ⊥ 0) (ς j' i') c sc)
    (hf' : 𝒮.HasSign (diagonal K 0 ⊥) (ς i i') f sf)
    (hg' : 𝒮.HasSign (diagonal K 0 ⊤) (ς j j') g sg) (hcm : Even c.m) (hcn : Even c.n) :
    (cylinderData V G).IsTransportSign
      (fun T r => D (T * (1 - 2 * r)) (T * (2 * r - 1)))
      (fun T => (b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
      (fun T => (c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T))))
      s ↔ s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) := by
  refine SobolevData.isTransportSign_iff_of_eventually (U₀ := fun ε => 𝒮.unknowns ε)
    (fun T r ε => (hD _ _).domain_eq ε) ?_
  filter_upwards [Ioc_mem_nhdsGT hς.pos, hb', hc', hf', hg'] with ε hε hb' hc' hf' hg'
  simp only [classBorder_append, classBorder_transport hb, classBorder_transport hc,
    classBorder_transport hf, classBorder_transport hg, ← 𝒮.coe_values]
  rw [pairLine_eq] at hb' hc' hf' hg'
  have h1 (e : Border PairPath PairPath) := 𝒮.isCompactBorder_classBorder (b := e) ε
  have h0 := SliceDatum.areLineSigns_of_multiplies (by norm_num) (hς.isInvertible hε)
    (σ := fun s t => ς s t ε) (fun s t => (hς.orientsMoving s t).elim fun _ h => h.orients ⟨ε, hε⟩)
    (hς.multiplies hε)
  have h2 := AreLineSigns.eventually_transportSign_iff_of_realises
    (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs) h0 rfl
    (𝒮.areWeightedPaths ε) (fun p q => pairLine_eq K _ p q ▸ (hD p q).realises ε)
    (x := i) (x' := i') (y := j) (y' := j') (congrArg (· - _) hx.symm) (congrArg (· - _) hx'.symm)
    (congrArg (· - _) hy.symm) (congrArg (· - _) hy'.symm) (h1 b hb) (h1 c hc) (h1 f hf) (h1 g hg)
    hb' hc' hf' hg' hcm hcn
  filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually h2] with T h3 s
  have h4 := h3 T (-T) s
  have e1 : T - 2 * T = -T := by ring
  have e2 : 2 * T - T = T := by ring
  have e3 : -T + 2 * T = T := by ring
  have e4 (r : ℝ) : (1 - r) * T - r * T = T * (1 - 2 * r) := by ring
  have e5 (r : ℝ) : -((1 - r) * T + r * -T) = T * (2 * r - 1) := by ring
  simp only [id, e1, e2, e3, e4, e5, neg_neg] at h4
  exact h4

end WeightedSpaces

end FurtherProofs.Orbifold
