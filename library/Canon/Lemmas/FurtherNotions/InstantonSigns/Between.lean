/-
Linearised operators over the cylinder for a perturbation which changes with the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.TimeFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LinePairs
import Canon.Lemmas.FurtherProofs.SingularForms.TransitionOperator
import Canon.Lemmas.FurtherProofs.SingularSigns.WeightedSpaces

/-!
# Perturbations which change with the time

An operator over the cylinder which changes with the time from one operator `d/dt + D₀ + b₁ t` over
an orbifold to another one, `d/dt + D₀ + b₂ t`, is an operator of this kind.  So are the linearised
operators of paths of singular connections for a perturbation which changes with the time from one
function of the connections to another.

## Main results

* `FurtherProofs.Orbifold.IsLineOnTests.between`: operators between two operators.
* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isLine_between`: **linearised operators** for
  a perturbation which changes with the time.
-/

open scoped Manifold Quaternion BoundedContinuousFunction RealInnerProductSpace
open MeasureTheory UniformSpace SingularInstanton
open FurtherProofs.InstantonKnot (imaginary imaginaryPair pairsIn readForm readPair valuesIn)

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {b b₁ b₂ B₁ B₂ : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {ρ : ℝ →ᵇ ℝ}

/-- Terms of order zero between two terms are sums of products with functions of the time. -/
private theorem sliceTerm_between (hb : ∀ t, b t = (1 - ρ t) • b₁ t + ρ t • b₂ t)
    (h₁ : ∀ t x, B₁ t x = (1 - ρ t) • x) (h₂ : ∀ t x, B₂ t x = ρ t • x)
    (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm b f = F.sliceTerm B₁ (F.sliceTerm b₁ f) + F.sliceTerm B₂ (F.sliceTerm b₂ f) := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  rw [map_add]
  filter_upwards [F.coeFn_sliceEquiv_sliceTerm b f, F.coeFn_sliceEquiv_sliceTerm b₁ f,
    F.coeFn_sliceEquiv_sliceTerm b₂ f, F.coeFn_sliceEquiv_sliceTerm B₁ (F.sliceTerm b₁ f),
    F.coeFn_sliceEquiv_sliceTerm B₂ (F.sliceTerm b₂ f),
    Lp.coeFn_add (F.sliceEquiv (F.sliceTerm B₁ (F.sliceTerm b₁ f)))
      (F.sliceEquiv (F.sliceTerm B₂ (F.sliceTerm b₂ f)))] with t e1 e2 e3 e4 e5 e6
  rw [e1, e6, Pi.add_apply, e4, e5, e2, e3, h₁, h₂, hb]
  rfl

/-- Terms of order zero between two terms. -/
private theorem coeFn_sliceTerm_between (hb : ∀ t, b t = (1 - ρ t) • b₁ t + ρ t • b₂ t)
    (f : Lp V 2 T.cylinder.volume) : F.sliceTerm b f =ᵐ[T.cylinder.volume] fun p =>
      (1 - ρ p.1) • F.sliceTerm b₁ f p + ρ p.1 • F.sliceTerm b₂ f p := by
  let L (c : ℝ →ᵇ ℝ) : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Completion (SmoothSection F) →L[ℝ]
      Completion (SmoothSection F)).compLeftContinuousBounded ℝ c
  have hL (c : ℝ →ᵇ ℝ) (t x) : L c t x = c t • x := rfl
  rw [sliceTerm_between hb (hL (1 - ρ)) (hL ρ)]
  filter_upwards [Lp.coeFn_add (F.sliceTerm (L (1 - ρ)) (F.sliceTerm b₁ f))
      (F.sliceTerm (L ρ) (F.sliceTerm b₂ f)),
    F.coeFn_sliceTerm_smul (hL (1 - ρ)) (F.sliceTerm b₁ f),
    F.coeFn_sliceTerm_smul (hL ρ) (F.sliceTerm b₂ f)] with p e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3]
  rfl

/-- Operators between two operators over the cylinder. -/
private theorem ae_evolution_between {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (l : V →L[ℝ] W) {β : Fin n → V →L[ℝ] V} (hb : ∀ t, b t = (1 - ρ t) • b₁ t + ρ t • b₂ t)
    {K : F.cylinder.jets} {w w₁ w₂ : ℝ × N → W}
    (h : ∀ᵐ p ∂T.cylinder.volume, l (F.evolution β b K p) = w p)
    (h₁ : ∀ᵐ p ∂T.cylinder.volume, l (F.evolution β b₁ K p) = w₁ p)
    (h₂ : ∀ᵐ p ∂T.cylinder.volume, l (F.evolution β b₂ K p) = w₂ p) :
    ∀ᵐ p ∂T.cylinder.volume, w p = (1 - ρ p.1) • w₁ p + ρ p.1 • w₂ p := by
  have h0 (b) := Lp.coeFn_add (F.cylinder.diracOperator (InstantonKnot.cylinderSymbol β) 0 K)
    (F.sliceTerm b (F.cylinder.jetValue K))
  filter_upwards [h0 b, h0 b₁, h0 b₂, coeFn_sliceTerm_between hb (F.cylinder.jetValue K), h, h₁, h₂]
    with p e1 e2 e3 e4 e e' e''
  rw [← e, ← e', ← e'', ← map_smul, ← map_smul, ← map_add]
  refine congrArg l (e1.trans (Eq.trans ?_
    (congrArg₂ (fun x y => (1 - ρ p.1) • x + ρ p.1 • y) e2 e3).symm))
  rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, e4]
  module

end FurtherProofs.Orbifold.MetricBundle

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

section Tests

variable {N : SliceDatum (𝓡 3)} {b b₁ b₂ : ℝ →ᵇ N.ZeroTerm} {ρ : ℝ →ᵇ ℝ}

/-- The operator over the cylinder in terms of pairs. -/
private theorem coe_evolution (J : N.bundle.cylinder.imaginaryForms.jets) (b : ℝ →ᵇ N.ZeroTerm) :
    ∀ᵐ p ∂N.frame.cylinder.volume, (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL
      (N.bundle.imaginaryPairs.evolution (fun i => (InstantonKnot.hessianSymbol ℍ[ℝ] i).restrict
        (InstantonKnot.QuaternionBundle.hessianSymbol_mem i)) b (N.bundle.toPairJets J) p) =
          (imaginaryPair (N.line b J p)).1 := by
  rw [← SliceDatum.toPairs_line]
  exact (coeFn_toPairs _).mono fun p hp => congrArg Subtype.val hp

/-- Operators between two operators, on forms. -/
private theorem imaginaryPair_line_between (hb : ∀ t, b t = (1 - ρ t) • b₁ t + ρ t • b₂ t)
    (J : N.bundle.cylinder.imaginaryForms.jets) : ∀ᵐ p ∂N.frame.cylinder.volume,
      (imaginaryPair (N.line b J p)).1 = (1 - ρ p.1) • (imaginaryPair (N.line b₁ J p)).1 +
        ρ p.1 • (imaginaryPair (N.line b₂ J p)).1 :=
  MetricBundle.ae_evolution_between (F := N.bundle.imaginaryPairs) (b := b) (b₁ := b₁) (b₂ := b₂)
    (K := N.bundle.toPairJets J) (pairsIn imaginary (valuesIn 3 imaginary)).subtypeL hb
      (coe_evolution J b) (coe_evolution J b₁) (coe_evolution J b₂)

private theorem readPair_smul {X : Type*} {R : Gram} {r : X → ℍ[ℝ]} (c : ℝ) (q : Pair) (x : X) :
    readPair R r (c • q) x = c • readPair R r q x :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => by
    simp [readPair, readForm, Finset.smul_sum, smul_comm c]))

/-- **Operators between two operators** over the cylinder. -/
theorem IsLineOnTests.between {V : Set ℍ[ℝ]} {G R : Gram} {r : N.Slice → ℍ[ℝ]} {ε : ℝ}
    {D D₁ D₂ : PairPath → PairPath} (h₁ : IsLineOnTests V G R r ε D₁ b₁)
    (h₂ : IsLineOnTests V G R r ε D₂ b₂) (hb : ∀ t, b t = (1 - ρ t) • b₁ t + ρ t • b₂ t)
    (hD : ∀ φ ∈ (cylinderData V G).testSections, ∀ t,
      D φ t = (1 - ρ t) • D₁ φ t + ρ t • D₂ φ t) :
    IsLineOnTests V G R r ε D b where
  eq_zero {φ} hφ t x hx := by
    obtain ⟨e1, e2⟩ := h₁.eq_zero hφ t x hx
    obtain ⟨e3, e4⟩ := h₂.eq_zero hφ t x hx
    rw [hD _ hφ]
    exact ⟨by simp [e1, e3], fun a => by simp [e2 a, e4 a]⟩
  ae_eq {φ} hφ u e J hJ := by
    filter_upwards [h₁.ae_eq hφ e hJ, h₂.ae_eq hφ e hJ, imaginaryPair_line_between hb J]
      with p e1 e2 e3
    rw [e3, e1, e2, hD _ hφ, IsSphere.readPair_add, readPair_smul, readPair_smul]
    module

end Tests

private theorem sub_eq_deformed {X : Type*} [AddCommGroup X] [Module ℝ X] (x y z : X) :
    x - z = (1 - (0 : ℝ)) • x + (0 : ℝ) • y - z := by
  simp

private theorem sub_between {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y z w : X →L[ℝ] X} {s : ℝ} (h : x = (1 - s) • y + s • z) :
    x - w = (1 - s) • (y - w) + s • (z - w) := by
  rw [h]
  module

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}
  {f₀ f₁ : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {v : N.UnitForm} {𝒮 : WeightedSpaces N V G}
  {S₀ S₁ : SliceTerm N.bundle} {ρ : ℝ →ᵇ ℝ}

/-- The one-form over the same slice with another term. -/
private def unitFormOf (S : SliceTerm N.bundle) (v : N.UnitForm) :
    ({ N with term := S } : SliceDatum (𝓡 3)).UnitForm where
  toFun := v.toFun
  norm_eq_one := v.norm_eq_one
  product := v.product
  commutator := v.commutator
  jetStructure := v.jetStructure
  coeFn_valueTerm := v.coeFn_valueTerm
  jetValue_jetStructure := v.jetValue_jetStructure
  line_jetStructure := v.line_jetStructure
  inner_commutator := v.inner_commutator

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)]

/-- The operators of paths of connections for the function of another slice term. -/
theorem IsSphere.isLineOnTests_of_isTermOf (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f₀ S₀) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀)) {ε : ℝ} {s : ℝ → ℝ}
    (hs : Continuous s) {b : ℝ →ᵇ N.ZeroTerm} (hb : ∀ t, b t =
      (1 - s t) • S₀.limitTerm (hc.isConnection t) +
        s t • v.complexPart (S₀.limitTerm (hc.isConnection t)) - ε • .id ℝ _) :
    IsLineOnTests V G R r ε (transitionOperator V G f₀ w B s) b := by
  have h1 := IsSphere.isLineOnTests_transitionOperator (N := { N with term := S₀ })
    (v := unitFormOf S₀ v) (ε := ε) h hf hw hv hB hc hs (b := b) hb
  exact ⟨h1.eq_zero, h1.ae_eq⟩

/-- The linearised operators of paths of connections, for the function of a slice term. -/
private theorem isLineOnTests_path (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f₀ S₀) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀)) {ε : ℝ}
    {b : ℝ →ᵇ N.ZeroTerm} (hb : ∀ t, b t = S₀.limitTerm (hc.isConnection t) - ε • .id ℝ _) :
    IsLineOnTests V G R r ε (transitionOperator V G f₀ w B fun _ => 0) b :=
  h.isLineOnTests_of_isTermOf hf hw hv hB hc continuous_const fun t =>
    (hb t).trans (sub_eq_deformed (X := N.ZeroTerm) _ _ _)

/-- **The linearised operators of paths of connections** for a perturbation which changes with the
time. -/
theorem WeightedSpaces.IsReadBy.isLine_between (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (h₀ : IsTermOf V R r G A₀ f₀ S₀)
    (h₁ : IsTermOf V R r G A₀ f₁ S₁) (hw : ∀ a, SmoothOn (w a) V)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
    {B : ℝ → Form} (hB : ∀ t, B t ∈ configurationSpace V G A₀)
    (hc : N.bundle.IsConnectionPath fun t => toForm V R r N.bundle (B t - A₀))
    {b₀ b₁ c : ℝ →ᵇ N.ZeroTerm} (e₀ : ∀ t, b₀ t = S₀.limitTerm (hc.isConnection t))
    (e₁ : ∀ t, b₁ t = S₁.limitTerm (hc.isConnection t))
    (e : ∀ t, c t = (1 - ρ t) • b₀ t + ρ t • b₁ t) {D : PairPath → PairPath}
    (hD : ∀ φ ∈ (cylinderData V G).testSections, ∀ t,
      D φ t = (1 - ρ t) • transitionOperator V G f₀ w B (fun _ => 0) φ t +
        ρ t • transitionOperator V G f₁ w B (fun _ => 0) φ t) : 𝒮.IsLine D c :=
  h𝒮.isLine h fun {ε _} hA => by
    have h2 (t : ℝ) : (b₀ - .const ℝ (ε • .id ℝ _)) t =
      S₀.limitTerm (hc.isConnection t) - ε • .id ℝ _ := congrArg (· - _) (e₀ t)
    have h3 (t : ℝ) : (b₁ - .const ℝ (ε • .id ℝ _)) t =
      S₁.limitTerm (hc.isConnection t) - ε • .id ℝ _ := congrArg (· - _) (e₁ t)
    have h4 (t : ℝ) : (c - .const ℝ (ε • .id ℝ _)) t = (1 - ρ t) • (b₀ - .const ℝ (ε • .id ℝ _)) t +
      ρ t • (b₁ - .const ℝ (ε • .id ℝ _)) t := sub_between (e t)
    exact (IsLineOnTests.between (isLineOnTests_path h h₀ hw hv hB hc h2)
      (isLineOnTests_path h h₁ hw hv hB hc h3) h4 hD).isClosure h hA

end FurtherProofs.Orbifold
