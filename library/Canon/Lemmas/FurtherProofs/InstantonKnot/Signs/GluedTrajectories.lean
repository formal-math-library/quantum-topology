/-
The official sign of a trajectory is the product of the signs of four borders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SlidingSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.DeformedTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Transport

/-!
# Glued borders of a trajectory

The official sign of a trajectory compares two pairs of borders: that of its linearised equation
late with that of its start early, and a complex one early with that of its end late.  After a small
exponential weight all four borders have signs over the cylinder, and if these are coherent then the
sign of the comparison is their product.

## Main definition

* `FurtherProofs.InstantonKnot.FloerSlice.HasSignAt X Y a δ b c f g s`: the sign of the comparison
  after a weight.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_isDeformedTerm`: the terms of the equations after
  a weight.
* `FurtherProofs.InstantonKnot.FloerSlice.eventually_hasSignAt`: the product of the signs.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace InstantonWeb GaugeAnalysis
open FarTopology.InstantonClosed.Cylinder
open InstantonFloer.Admissible (FramePairPath IsTestBorder classBorder classForms shift
  sobolevSpace)
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Equal operators give a border the same sign. -/
private theorem hasSign_congr {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X}
    {W : WeakSpaces U E F} {L L' : E →L[ℝ] F} {σ : BorderFunction E F} {f : Border X X} {s : ℤ}
    (h : L = L') (hf : W.HasSign L σ f s) : W.HasSign L' σ f s :=
  h ▸ hf

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I} {v : N.UnitForm}
  {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : N.term.IsTrajectory X Y a) {K : C(EReal × EReal, N.ZeroTerm)}
  (h₀ : ∀ p q (u : SmoothSection N.bundle.imaginaryPairs), K (p, q) u =
    (h.switchedHessian (-v.sections) switchTime p q u : SmoothSection N.bundle.imaginaryPairs))

include h₀

/-- The terms for two times after a weight. -/
private theorem isDeformedTerm (δ : ℝ) (p q : EReal) :
    IsDeformedTerm v (N.term.hessian (h.isConnection_withEnds q)) (switchTime p) δ
      (K (p, q) - δ • .id ℝ _) := by
  refine isDeformedTerm_sub_smul (T := -N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun u => ?_) fun u => (h₀ p q u).trans ?_
  · rw [LinearMap.neg_apply, QuaternionBundle.hessian_eq_operator]
  · rw [SliceTerm.IsTrajectory.switchedHessian, sub_eq_add_neg]

private theorem eq_sub_smul_id {δ s : ℝ} {p q : EReal} (hs : switchTime p = s)
    {Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (e : withEnds X Y a q = Z)
    {hZ : N.bundle.IsConnection Z} {c : N.ZeroTerm}
    (hc : IsDeformedTerm v (N.term.hessian hZ) s δ c) : c = K (p, q) - δ • .id ℝ _ := by
  subst hs e
  exact hc.eq (isDeformedTerm h h₀ δ p q)

/-- The equations for two times after a weight. -/
private theorem evolution_eq {δ : ℝ} {s : ℝ → ℝ} {p q : EReal}
    (hs : ∀ t : ℝ, switchTime (t + p) = s t) {Z : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (e : ∀ t : ℝ, withEnds X Y a (t + q) = Z t) {hZ : ∀ t, N.bundle.IsConnection (Z t)}
    {c : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t, IsDeformedTerm v (N.term.hessian (hZ t)) (s t) δ (c t)) :
    N.bundle.imaginaryPairs.evolution pairSymbol c = slidingOperator pairSymbol K δ p q :=
  evolution_eq_slidingOperator fun t => eq_sub_smul_id h h₀ (hs t) (e t) (hc t)

end SliceDatum

namespace FloerSlice

open SliceDatum

variable {N : FloerSlice}

/-- **The terms of the equations** along a trajectory which are switched to complex linear ones,
after a weight. -/
theorem exists_isDeformedTerm {X Y : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a)
    (p q : EReal) (δ : ℝ) : ∃ c : ℝ →ᵇ N.datum.ZeroTerm, ∀ t : ℝ, IsDeformedTerm N.unitForm
      (N.datum.term.hessian (h.isConnection_withEnds (t + q))) (switchTime (t + p)) δ (c t) := by
  refine (exists_isSlidingFamily h).elim fun K hK =>
    ⟨diagonal K p q - .const ℝ (δ • .id ℝ _), fun t => ?_⟩
  exact isDeformedTerm h hK.1 δ (t + p) (t + q)

/-- For large times, the operators along the path `a` from `X` to `Y`, which are switched to complex
linear ones, carry the border `b` late followed by `f` early to the border `c` early followed by `g`
late with the sign `s`, after the weight `exp (δ t)`. -/
def HasSignAt (X Y : {B // N.datum.term.IsCritical B})
    (a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (δ : ℝ)
    (b c f g : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)) (s : ℤ) : Prop :=
  ∀ᶠ T : ℝ in atTop, TransportSign
    (fun x => InstantonFloer.Admissible.extend N.reference.bundle δ
      (Official.switchedOperator N.orientation.field N.data.perturbation N.reference.spin
        (fun q => N.connection (withEnds X.1 Y.1 a q)) ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal)))
    (sobolevSpace N.reference.bundle δ 1) (sobolevSpace N.reference.bundle δ 0)
    (classForms N.data.atlas)
    (classBorder ((b.transport (shift 0) (shift (-0))).append
      (f.transport (shift (-(2 * T))) (shift (2 * T)))))
    (classBorder ((c.transport (shift (-(2 * T))) (shift (2 * T))).append
      (g.transport (shift 0) (shift (-0))))) s

set_option maxHeartbeats 1000000 in
-- The operators live on several layers of completions.
/-- **The sign of a trajectory after a weight** is the product of the signs of four borders. -/
theorem eventually_hasSignAt
    {hA : SolvableOperator (-N.datum.bundle.hessian N.datum.bundle.isConnection_zero.1)}
    (hΦ : IsSlowSpace hA (Official.sectionPath N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0)
    {X Y : {B // N.datum.term.IsCritical B}}
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.datum.term.IsTrajectory X Y a) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*} {γ : 𝓛 → N.datum.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction N.datum.bundle.imaginaryPairs.cylinder.jets
        (Lp (pairsIn imaginary (valuesIn 3 imaginary)) 2 N.datum.frame.cylinder.volume)},
      AreLineSigns (Ψ := N.datum.frame.earlyEnd) (F := N.datum.bundle.imaginaryPairs)
        (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
          N.datum.bundle.imaginaryPairs.isIdentification_translate γ σ →
      ∀ {x x' y y' : 𝓛}, IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 0 δ (γ x) →
        IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) 1 δ (γ x') →
        IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) 0 δ (γ y) →
        IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) 1 δ (γ y') →
      ∀ {cb cc cf cg : ℝ →ᵇ N.datum.ZeroTerm},
        (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds t)) 0 δ
          (cb t)) →
        (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian (h.isConnection_withEnds t)) 1 δ
          (cc t)) →
        (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian X.2.1) (switchTime t) δ (cf t)) →
        (∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian Y.2.1) (switchTime t) δ (cg t)) →
      ∀ {b c f g : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)}
        {sb sc sf sg : ℤ},
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol cb)
          (σ y x) b sb →
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol cc)
          (σ y' x') c sc →
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol cf)
          (σ x x') f sf →
        (hΦ.fasterSpaces hδ).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol cg)
          (σ y y') g sg →
        IsTestBorder N.reference.bundle b → IsTestBorder N.reference.bundle c →
        IsTestBorder N.reference.bundle f → IsTestBorder N.reference.bundle g →
        Even c.m → Even c.n →
          HasSignAt X Y a δ b c f g ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg))) := by
  have : Nonempty N.datum.Slice := inferInstanceAs (Nonempty N.Space)
  refine (exists_isSlidingFamily h).elim fun K hK => ?_
  have h₀ := hK.1
  refine (hK.2.eventually_transportSign hΦ).mono fun δ h1 hδ 𝓛 γ σ hσ x x' y y' hx hx' hy hy' cb
    cc cf cg hcb hcc hcf hcg b c f g sb sc sf sg hb hc hf hg hb' hc' hf' hg' hm hn => ?_
  have e1 := eq_sub_smul_id h h₀ (p := ⊤) (q := ⊥) rfl rfl hx
  have e2 := eq_sub_smul_id h h₀ (p := ⊥) (q := ⊥) rfl rfl hx'
  have e3 := eq_sub_smul_id h h₀ (p := ⊤) (q := ⊤) rfl rfl hy
  have e4 := eq_sub_smul_id h h₀ (p := ⊥) (q := ⊤) rfl rfl hy'
  have e5 := hasSign_congr (evolution_eq h h₀ (fun t => congrArg switchTime (EReal.coe_add_top t))
    (fun t => congrArg (withEnds X.1 Y.1 a) (add_zero _)) hcb) hb
  have e6 := hasSign_congr (evolution_eq h h₀ (fun t => congrArg switchTime (EReal.add_bot t))
    (fun t => congrArg (withEnds X.1 Y.1 a) (add_zero _)) hcc) hc
  have e7 := hasSign_congr (evolution_eq h h₀ (fun t => congrArg switchTime (add_zero _))
    (fun t => congrArg (withEnds X.1 Y.1 a) (EReal.add_bot t)) hcf) hf
  have e8 := hasSign_congr (evolution_eq h h₀ (fun t => congrArg switchTime (add_zero _))
    (fun t => congrArg (withEnds X Y a) (EReal.coe_add_top t)) hcg) hg
  exact (h1 hδ hσ e1 e2 e3 e4 e5 e6 e7 e8 hb' hc' hf' hg' hm hn).mono fun _ h2 => (h2 _).2 rfl

end FloerSlice

end FurtherProofs.InstantonKnot
