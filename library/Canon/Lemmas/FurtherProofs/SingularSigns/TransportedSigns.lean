/-
Transported signs of framings of operators over an orbifold which are switched at another time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PairLines
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedBorders

/-!
# Transported signs of framings

The terms of a family of operators over `ℝ × S³` depend on two times, which change places.  At both
ends of the family the operator is glued from two others.  So transport along the family compares
the framings of four operators.  Over an orbifold their signs multiply.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.isTransportSign_iff`: **the transported sign**.
* `FurtherProofs.Orbifold.WeightedSpaces.isTransportSign_switch_iff`: that along a switch from one
  constant operator to another.
-/

open scoped Manifold Quaternion BoundedContinuousFunction RealInnerProductSpace Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm cylinderSymbol diagonal pairSymbol)

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {v : N.UnitForm}

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {K : C(EReal × EReal, N.ZeroTerm)}
  {D : ℝ → ℝ → PairPath → PairPath} {ε₀ : ℝ} {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  {x x' y y' : N.EndLabel} {b c f g : Border PairPath PairPath} {sb sc sf sg s : ℤ}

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
theorem isTransportSign_iff (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
    (hD : ∀ p q : ℝ, 𝒮.IsLine (D p q) (diagonal K p q))
    (hx : ∀ ε, SliceDatum.endTerm v ε x = K (⊤, ⊥) - ε • .id ℝ _)
    (hx' : ∀ ε, SliceDatum.endTerm v ε x' = K (⊥, ⊥) - ε • .id ℝ _)
    (hy : ∀ ε, SliceDatum.endTerm v ε y = K (⊤, ⊤) - ε • .id ℝ _)
    (hy' : ∀ ε, SliceDatum.endTerm v ε y' = K (⊥, ⊤) - ε • .id ℝ _)
    (hb : (cylinderData V G).IsTestBorder b) (hc : (cylinderData V G).IsTestBorder c)
    (hf : (cylinderData V G).IsTestBorder f) (hg : (cylinderData V G).IsTestBorder g)
    (hb' : 𝒮.HasSign (diagonal K ⊤ 0) (fun ε => ς ε y x) b sb)
    (hc' : 𝒮.HasSign (diagonal K ⊥ 0) (fun ε => ς ε y' x') c sc)
    (hf' : 𝒮.HasSign (diagonal K 0 ⊥) (fun ε => ς ε x x') f sf)
    (hg' : 𝒮.HasSign (diagonal K 0 ⊤) (fun ε => ς ε y y') g sg) (hbm : b.m = 0) (hcm : Even c.m)
    (hcn : Even c.n) : (cylinderData V G).IsTransportSign
      (fun T r => D (T * (1 - 2 * r)) (T * (2 * r - 1)))
      (fun T => (b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
      (fun T => (c.transport (shift (-T)) (shift T)).append (g.transport (shift T) (shift (-T))))
      s ↔ s = sb * sf * (sc * sg) := by
  refine SobolevData.isTransportSign_iff_of_eventually (U₀ := fun ε => 𝒮.unknowns ε)
    (fun T r ε => (hD _ _).domain_eq ε) ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀, hb', hc', hf', hg'] with ε hε hb' hc' hf' hg'
  simp only [classBorder_append, classBorder_transport hb, classBorder_transport hc,
    classBorder_transport hf, classBorder_transport hg, ← 𝒮.coe_values]
  rw [pairLine_eq] at hb' hc' hf' hg'
  have h1 (e : Border PairPath PairPath) := 𝒮.isCompactBorder_classBorder (b := e) ε
  have h2 := AreLineSigns.eventually_transportSign_iff_of_realises
    (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs)
    (SliceDatum.areLineSigns_carried (by norm_num) (hς.isInvertible hε) (hς.isNormalLine hε)) rfl
    (𝒮.areWeightedPaths ε) (fun p q => pairLine_eq K _ p q ▸ (hD p q).realises ε) (hx ε) (hx' ε)
    (hy ε) (hy' ε) (h1 b hb) (h1 c hc) (h1 f hf) (h1 g hg) hb' hc' hf' hg' hcm hcn
  filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually h2] with T h3 s
  have h4 := h3 T (-T) s
  have e1 : T - 2 * T = -T := by ring
  have e2 : 2 * T - T = T := by ring
  have e3 : -T + 2 * T = T := by ring
  have e4 (r : ℝ) : (1 - r) * T - r * T = T * (1 - 2 * r) := by ring
  have e5 (r : ℝ) : -((1 - r) * T + r * -T) = T * (2 * r - 1) := by ring
  rw [show (classBorder b).m = 0 from hbm, zero_mul, pow_zero, one_mul] at h4
  simp only [id, e1, e2, e3, e4, e5, neg_neg] at h4
  exact h4

/-- Coherent signs for several terms of order zero. -/
private theorem exists_areLineSigns {𝓛 : Type*} {β : 𝓛 → N.ZeroTerm}
    (hβ : ∀ s, (N.line (.const ℝ (β s))).IsInvertible) :
    ∃ σ, AreLineSigns (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs)
      (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
      N.bundle.imaginaryPairs.isIdentification_translate β σ := by
  have h1 : (-1 : ℝ) * -1 = 1 := by norm_num
  simp only [SliceDatum.line_eq h1] at hβ
  obtain ⟨σ, h2, h3⟩ := MetricBundle.exists_lineSigns (Ψ := N.frame.cylinderEnd (-1) h1)
    (F := N.bundle.imaginaryPairs) (F' := N.bundle.cylinder.imaginaryForms)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hβ
    (χ := fun _ _ => 1) fun _ _ => one_mul 1
  exact ⟨_, AreLineSigns.toPairs ⟨hβ, h2, h3⟩⟩

/-- **The transported sign along a switch** from one constant operator to another is the product of
the relative signs of the framings. -/
theorem isTransportSign_switch_iff {c : C(EReal, N.ZeroTerm)}
    (h₀ : ∀ x y, ⟪c ⊥ x, y⟫ = ⟪x, c ⊥ y⟫) (h₁ : ∀ x y, ⟪c ⊤ x, y⟫ = ⟪x, c ⊤ y⟫)
    {D : EReal → PairPath → PairPath}
    (hD : ∀ p, 𝒮.IsLine (D p) (diagonal (c.comp ⟨Prod.fst, continuous_fst⟩) p 0))
    {e k : Border PairPath PairPath} (he : e.m = 0 ∧ e.n = 0)
    (hb : (cylinderData V G).IsFraming (D ⊤) b) (hk : (cylinderData V G).IsFraming (D ⊥) k)
    (hf : (cylinderData V G).IsFraming (D 0) f) (hg : (cylinderData V G).IsFraming (D 0) g)
    (hb' : (cylinderData V G).HasRelSign (D ⊤) e b sb)
    (hk' : (cylinderData V G).HasRelSign (D ⊥) e k sc)
    (hf' : (cylinderData V G).HasRelSign (D 0) f g sf) (hkm : Even k.m) (hkn : Even k.n) :
    (cylinderData V G).IsTransportSign (fun T r => D (T * (1 - 2 * r) : ℝ))
      (fun T => b.append (f.transport (shift (-T)) (shift T)))
      (fun T => k.append (g.transport (shift T) (shift (-T)))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sc * sf) := by
  obtain ⟨_, hς⟩ := SliceDatum.exists_areSmallSigns h₀ h₁
  refine SobolevData.isTransportSign_iff_of_eventually (U₀ := fun ε => 𝒮.unknowns ε)
    (fun T r ε => (hD _).domain_eq ε) ?_
  filter_upwards [hς.eventually_isInvertible, hb.2, hk.2, hf.2, hg.2, hb', hk', hf'] with ε hi b₁ k₁
    f₁ g₁ b₂ k₂ f₂
  rw [(hD _).domain_eq, ← 𝒮.coe_values] at b₁ k₁ f₁ g₁ b₂ k₂ f₂
  simp only [classBorder_append, classBorder_transport hf.1, classBorder_transport hg.1,
    ← 𝒮.coe_values]
  have hi' (i : Bool) : (N.line (.const ℝ (cond i (c ⊤) (c ⊥) - ε • .id ℝ _))).IsInvertible := by
    cases i
    exacts [hi.1, hi.2]
  obtain ⟨σ, hσ⟩ := exists_areLineSigns hi'
  have h1 (e : Border PairPath PairPath) := 𝒮.isCompactBorder_classBorder (b := e) ε
  let c' : C(EReal, N.ZeroTerm) := c - .const _ (ε • .id ℝ _)
  have h2 := hσ.eventually_transportSign_iff_of_switch (x := true) (y := false) (c := c')
    (D := fun p => (cylinderData V G).extend (D p) ε) (e := classBorder e) rfl
    (𝒮.areWeightedPaths ε) (fun p => pairLine_eq (c.comp ⟨Prod.fst, continuous_fst⟩) _ p 0 ▸
      (hD p).realises ε) rfl rfl he (h1 b hb.1) (h1 k hk.1) (h1 f hf.1) (h1 g hg.1) b₁ k₁ f₁ g₁
    hkm hkn
  have h3 {b : Border PairPath PairPath} (hb : (cylinderData V G).IsTestBorder b) :
      (classBorder b).transport (mapClass (shift 0)) (mapClass (shift 0)) = classBorder b := by
    have h4 : shift 0 = id := funext fun u => funext fun t => congrArg u (sub_zero t)
    rw [← classBorder_transport hb, h4]
    rfl
  rw [b₂, k₂, f₂, h3 hb.1, h3 hk.1] at h2
  exact h2

private theorem mapClass_shift_zero (u : SectionClass) : mapClass (shift 0) u = u := by
  refine AEEqFun.ext ((coeFn_mapClass_shift 0 u).trans (.of_forall fun p => ?_))
  simp only [sub_zero]

/-- **The transported sign** along operators which do not depend on the time, but for a switch that
moves: it is the product of the signs of three framings. -/
theorem isTransportSign_iff_of_constant (hε₀ : 0 < ε₀) (hς : SliceDatum.AreEndSigns v (Ioc 0 ε₀) ς)
    (hD : ∀ p q : ℝ, 𝒮.IsLine (D p q) (diagonal K p q)) (hK : ∀ p q q', K (p, q) = K (p, q'))
    (hx : ∀ ε, SliceDatum.endTerm v ε x = K (⊤, ⊤) - ε • .id ℝ _)
    (hx' : ∀ ε, SliceDatum.endTerm v ε x' = K (⊥, ⊥) - ε • .id ℝ _)
    (hc : (cylinderData V G).IsTestBorder c) (hf : (cylinderData V G).IsTestBorder f)
    (hg : (cylinderData V G).IsTestBorder g)
    (hc' : 𝒮.HasSign (diagonal K ⊥ 0) (fun ε => ς ε x' x') c sc)
    (hf' : 𝒮.HasSign (diagonal K 0 0) (fun ε => ς ε x x') f sf)
    (hg' : 𝒮.HasSign (diagonal K 0 0) (fun ε => ς ε x x') g sg) (hcm : Even c.m)
    (hcn : Even c.n) : (cylinderData V G).IsTransportSign (fun T r => D (T * (1 - 2 * r)) 0)
      (fun T => f.transport (shift (-T)) (shift T))
      (fun T => c.append (g.transport (shift T) (shift (-T)))) s ↔ s = sf * (sc * sg) := by
  refine SobolevData.isTransportSign_iff_of_eventually (U₀ := fun ε => 𝒮.unknowns ε)
    (fun T r ε => (hD _ _).domain_eq ε) ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀, hc', hf', hg'] with ε hε hc' hf' hg'
  simp only [classBorder_append, classBorder_transport hf, classBorder_transport hg,
    ← 𝒮.coe_values]
  rw [pairLine_eq] at hc' hf' hg'
  have h1 (e : Border PairPath PairPath) := 𝒮.isCompactBorder_classBorder (b := e) ε
  exact AreLineSigns.eventually_transportSign_iff_of_constant
    (Ψ := N.frame.cylinderEnd (-1) (by norm_num)) (F := N.bundle.imaginaryPairs)
    (SliceDatum.areLineSigns_carried (by norm_num) (hς.isInvertible hε) (hς.isNormalLine hε)) rfl
    (𝒮.areWeightedPaths ε) mapClass_shift_zero
    (fun p q => pairLine_eq K _ p q ▸ (hD p q).realises ε)
    (fun p q q' => congrArg (· - _) (hK p q q')) (hx ε) (hx' ε) (h1 c hc) (h1 f hf) (h1 g hg) hc'
    hf' hg' hcm hcn

end WeightedSpaces

end FurtherProofs.Orbifold
