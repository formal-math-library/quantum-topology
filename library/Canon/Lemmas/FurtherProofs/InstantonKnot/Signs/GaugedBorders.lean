/-
Isomorphisms of marked bundles carry the borders which orient critical connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Automorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Conjugation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.WeightedSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FieldStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SliceSigns

/-!
# Borders and gauge transformations

An automorphism of a marked bundle over a closed three-manifold is given by rotations of the frames.
It lies under a gauge transformation of the quaternion bundle, and it acts on connections and on
pairs of forms as this gauge transformation.  So it carries the borders of one critical connection
to borders of another one, and these have the same signs.

## Main definition

* `FurtherProofs.InstantonKnot.SliceDatum.IsDeformedTerm v D s δ c`: the operator `D`, deformed to
  a complex linear one.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_conjugatePairs`: **automorphisms of a marked
  bundle** act as gauge transformations.
* `FurtherProofs.InstantonKnot.SliceDatum.hasSign_transport`: **the sign of a border** which is
  carried along by a gauge transformation.
* `FurtherProofs.InstantonKnot.FloerSlice.hasSign_transport_conjugate`: **the framing of a
  generator** has one sign.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Quaternion
open Set Filter MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open GaugeAnalysis.ConvexCharts
open InstantonFloer.Admissible (IsTransverseCurve FramePairPath)
open SingularInstanton (Border)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe complexPart
  complexPart_apply)
open SpectralFlow (SolvableOperator)
open GaugeAnalysis.TwistedOrientation (conjugateBy_mem)

noncomputable section

namespace FurtherProofs.InstantonKnot

set_option maxSynthPendingDepth 3

/-- The conjugation of the pairs over a point in terms of forms. -/
private theorem consForm_conjugateFibre {M : Type*} (u : M → ℍ[ℝ]) (x : M)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) :
    consForm 3 ℍ[ℝ] (conjugateFibre u x p).1 =
      PropertyP.twistForm u x (consForm 3 ℍ[ℝ] p.1) := by
  have h1 (a : ImaginaryForm 4) : consForm 3 ℍ[ℝ] (imaginaryPair a).1 = toForm a :=
    (consForm 3 ℍ[ℝ]).apply_symm_apply _
  refine (h1 _).trans ((toForm_conjugate _ _ _).trans (congrArg _ ((h1 _).symm.trans ?_)))
  exact congrArg (fun q : pairsIn imaginary (valuesIn 3 imaginary) => consForm 3 ℍ[ℝ] q.1)
    (imaginaryPair.apply_symm_apply p)

namespace Official

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] [CompactSpace Y]
  {A : BifoldAtlas 3 J Y (∅ : Set Y)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {τ : FrameZeroForm A}
  {q : ℍ[ℝ]} {x : Y}

/-- Conjugation of a section of the adjoint bundle. -/
private theorem toSection_conj (hq : LiftsRotation q (τ (baseChart (I := J) g ho hA x)
    (inv A (baseChart (I := J) g ho hA x) x))) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    toSection (I := J) g ho hA (fun i x => τ i x * γ i x * star (τ i x)) x =
      q * toSection (I := J) g ho hA γ x * q⁻¹ := by
  rw [← PropertyP.star_eq_inv_of_norm hq.1]
  exact spinValue_conj hq (hγ.2.2.1 _ _)

/-- Conjugation of a one-form with values in the adjoint bundle. -/
private theorem toForm_conj (hq : LiftsRotation q (τ (baseChart (I := J) g ho hA x)
    (inv A (baseChart (I := J) g ho hA x) x))) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (j : Fin 3) : toForm (I := J) g ho hA (fun i x μ => τ i x * b i x μ * star (τ i x)) x j =
      q * toForm (I := J) g ho hA b x j * q⁻¹ := by
  rw [← PropertyP.star_eq_inv_of_norm hq.1]
  refine Eq.trans (congrArg spinValue ?_) (spinValue_conj hq (star_formValue hb.2.2.1 _ _ _))
  simp only [formValue_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

variable [T2Space Y] [J.Boundaryless] [MeasurableSpace Y] [BorelSpace Y]

/-- Automorphisms act on paths of pairs. -/
private theorem sectionPath_conjugate (hB : P.IsConnection B)
    (u : (quaternionBundle (I := J) g ho hA hB).gaugeGroup)
    (hu : ∀ x, LiftsRotation (u.1 x) (τ (baseChart (I := J) g ho hA x)
      (inv A (baseChart (I := J) g ho hA x) x))) {p q : weightedSubmodule (P := P)}
    (h : q = InstantonFloer.Admissible.conjugate τ p) (t : ℝ) :
    sectionPath g ho hA hB q t =
      QuaternionBundle.conjugatePairs _ u (sectionPath g ho hA hB p t) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext ((consForm 3 ℍ[ℝ]).injective ?_)
  rw [QuaternionBundle.conjugatePairs_apply, consForm_conjugateFibre]
  have h1 : q.1 t = InstantonFloer.Admissible.conjugate τ p t := congrFun h t
  refine PiLp.ext (Fin.cases ?_ fun j => ?_)
  · exact (congrArg (fun v : FramePair A => toSection (I := J) g ho hA v.1 x) h1).trans
      (toSection_conj g ho hA (hu x) (p.2.1 t).1)
  · exact (congrArg (fun v : FramePair A => toForm (I := J) g ho hA v.2 x j) h1).trans
      (toForm_conj g ho hA (hu x) (p.2.1 t).2 j)

/-- **Automorphisms of a marked bundle** act as gauge transformations, also on paths of pairs. -/
theorem exists_conjugatePairs {θ : Y → ℂ} {w : Set Y} (hw : IsTransverseCurve J θ w)
    (c : MarkedConnection A univ w) (hτ : c.bundle.IsBundleIso c.bundle τ)
    (hs : c.spin.IsCompatible c.spin (univ \ (∅ ∪ w)) τ) :
    ∃ u : (quaternionBundle (I := J) g ho hA c.isConnection).gaugeGroup,
      (∀ {B₁ B₂ : FrameOneForm A}, c.bundle.IsConnection B₁ → c.bundle.IsConnection B₂ →
        Carries τ B₁ B₂ → toForm (I := J) g ho hA (B₂ - c.form) =
          (quaternionBundle (I := J) g ho hA c.isConnection).gaugeTransform (u⁻¹).1
            (toForm (I := J) g ho hA (B₁ - c.form))) ∧
      (∀ p : weightedSubmodule (P := c.bundle), ∃ q : weightedSubmodule (P := c.bundle),
        q = InstantonFloer.Admissible.conjugate τ p ∧ ∀ t, sectionPath g ho hA c.isConnection q t =
          QuaternionBundle.conjugatePairs _ u (sectionPath g ho hA c.isConnection p t)) ∧
      ∀ q : weightedSubmodule (P := c.bundle), ∃ p : weightedSubmodule (P := c.bundle),
        p = InstantonFloer.Admissible.conjugate (fun i x => star (τ i x)) q ∧
          ∀ t, sectionPath g ho hA c.isConnection q t =
            QuaternionBundle.conjugatePairs _ u (sectionPath g ho hA c.isConnection p t) := by
  obtain ⟨u, hu, hl⟩ := (isCompatible_iff_exists_isSmooth g ho hA hw c hτ).1 hs
  have h1 (x : Y) : LiftsRotation (u x) (τ (baseChart (I := J) g ho hA x)
      (inv A (baseChart (I := J) g ho hA x) x)) := by
    have hx := mem_baseChart (I := J) g ho hA x
    have h2 := hl ((frameCover (I := J) g ho hA).first x) x hx
    have h3 := (turn_eq_chartTurn (I := J) g ho hA c.isConnection hx (u x)).trans
      (chartTurn_baseChart (I := J) g ho hA c.bundle x (u x))
    exact h3 ▸ h2
  have h2 : u ∈ (quaternionBundle (I := J) g ho hA c.isConnection).gaugeGroup :=
    ⟨hu, fun x => (h1 x).1⟩
  let v : (quaternionBundle (I := J) g ho hA c.isConnection).gaugeGroup := ⟨u, h2⟩
  refine ⟨v, fun {B₁ B₂} hB₁ hB₂ hc => ?_, fun p => ?_, fun q => ?_⟩
  · have h3 := QuaternionBundle.gaugeTransform_mul h2 (v⁻¹).2
      (toForm (I := J) g ho hA (B₂ - c.form))
    rw [gaugeTransform_toForm g ho hA c.isConnection hB₁ hB₂ hc hu hl] at h3
    refine Eq.trans ?_ h3
    rw [show u * (v⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel v),
      QuaternionBundle.gaugeTransform_one]
  · exact ⟨⟨_, conjugateBy_mem hτ p.2⟩, rfl,
      sectionPath_conjugate g ho hA c.isConnection v h1 rfl⟩
  · refine ⟨⟨_, conjugateBy_mem (isBundleIso_star hτ) q.2⟩, rfl,
      sectionPath_conjugate g ho hA c.isConnection v h1 ?_⟩
    exact (conjugate_star_conjugate hτ.2.1 q.2).2.symm

end Official

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

/-- Gauge transformations act on pairs of class `L²_1` as on square integrable ones. -/
private theorem jetValue_conj (g : N.bundle.gaugeGroup)
    (K : N.bundle.imaginaryPairs.cylinder.jets) : N.bundle.imaginaryPairs.cylinder.jetValue
      (N.bundle.toPairJets.symm.trans ((N.conjugateJets g).trans N.bundle.toPairJets) K) =
        (toPairs N.frame).symm.trans ((N.conjugateLp g).trans (toPairs N.frame))
          (N.bundle.imaginaryPairs.cylinder.jetValue K) := by
  have h1 : N.bundle.imaginaryPairs.cylinder.jetValue K =
      toPairs N.frame (N.bundle.cylinder.imaginaryForms.jetValue (N.bundle.toPairJets.symm K)) :=
    (congrArg _ (N.bundle.toPairJets.apply_symm_apply K).symm).trans
      (QuaternionBundle.jetValue_toPairJets _)
  refine (QuaternionBundle.jetValue_toPairJets _).trans (congrArg (toPairs N.frame) ?_)
  refine (jetValue_conjugateJets g _).trans (congrArg (N.conjugateLp g) ?_)
  exact (congrArg (toPairs N.frame).symm h1).trans ((toPairs N.frame).symm_apply_apply _) |>.symm

/-- The slices of the image of a square integrable form. -/
private theorem sliceEquiv_conjugateLp (g : N.bundle.gaugeGroup)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame (N.conjugateLp g f)) =
      ContinuousLinearMap.compLpL 2 volume (completionCongr
        (N.bundle.conjugatePairs g)).toContinuousLinearEquiv.toContinuousLinearMap
          (N.bundle.imaginaryPairs.sliceEquiv (toPairs N.frame f)) :=
  sliceEquiv_compLpL (Ψ := N.frame.cylinderEnd 1 (one_mul 1))
    (F' := N.bundle.cylinder.imaginaryForms) (ρ := imaginaryPair.toContinuousLinearEquiv)
    (σ := imaginaryPair.toContinuousLinearEquiv) N.bundle.isParallel_imaginaryPair
    (U := N.bundle.conjugatePairs g) (Z := conjugateFibre g.1)
    (QuaternionBundle.conjugatePairs_apply g) (A := conjugate g.1)
    (fun _ => conjugateFibre_imaginaryPair) (B := conjugate g.1)
    (fun _ => conjugateFibre_imaginaryPair) (a := (N.conjugateJets g).toContinuousLinearMap)
    (fun _ _ => QuaternionBundle.isJet_conjugateJets (N.constantGauge g))
    (b := (N.conjugateLp g).toContinuousLinearMap) (coeFn_conjugateLp g) f

/-- **The sign of a border** which is carried along by a gauge transformation. -/
theorem hasSign_transport {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
    {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection N.bundle.imaginaryPairs} {φ : ℝ → ℝ} (h : IsSquareSpace Φ φ)
    (hφ : ContDiff ℝ ∞ φ) (g : N.bundle.gaugeGroup) {τ τ' : X → X}
    (hτ : ∀ u : U₀, ∃ v : U₀, v = τ u ∧ ∀ t, Φ v t = N.bundle.conjugatePairs g (Φ u t))
    (hτ' : ∀ v : U₀, ∃ u : U₀, u = τ' v ∧ ∀ t, Φ v t = N.bundle.conjugatePairs g (Φ u t))
    {c c' : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator
      (N.bundle.conjugatePairs g) (c t) (c' t))
    {σ σ' : BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    {𝒟 : Set (N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hc𝒟 : N.line c ∈ 𝒟)
    (hσ : IsMultiple 1 𝒟 σ (σ'.carried (N.conjugateJets g).symm (N.conjugateLp g).symm))
    {f : Border X X} {s : ℤ}
    (hf : (h.weakSpaces hφ).HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c)
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) f s) :
    (h.weakSpaces hφ).HasSign (N.bundle.imaginaryPairs.evolution pairSymbol c')
      (σ'.carried N.bundle.toPairJets (toPairs N.frame)) (f.transport τ τ') s :=
  hf.carried_conj (h.isCarried hφ (U := N.bundle.conjugatePairs g) (jetValue_conj g)
    (forall_conj (sliceEquiv_conjugateLp g)) hτ hτ') (fun K => (toPairs_line c K).symm)
      (fun K => (toPairs_line c' K).symm) (line_conjugateJets g hc) hc𝒟 hσ

variable (v : N.UnitForm)

/-- The Hessian `D` moved by `s` towards its complex linear part plus the complex structure. -/
def UnitForm.deform (D : Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)) (s : ℝ) :
    Module.End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  D + s • (complexPart (-v.sections) D - D) - s • v.sections

/-- The term of the Hessian `D`, deformed by `s`, after the weight `exp (δ t)`. -/
def IsDeformedTerm (D : Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)) (s δ : ℝ)
    (c : N.ZeroTerm) : Prop :=
  ∀ u : SmoothSection N.bundle.imaginaryPairs, c u = ((v.deform D s u - δ • u -
    N.bundle.isParallelSymbol_imaginaryPairs.operator u : SmoothSection N.bundle.imaginaryPairs) :
      Completion (SmoothSection N.bundle.imaginaryPairs))

variable {v} {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Terms of operators which are carried along. -/
private theorem carriesTerm_of_forall_eq {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D P P' : Module.End ℝ S} {U : S ≃ₗᵢ[ℝ] S} {c c' : Completion S →L[ℝ] Completion S} {δ : ℝ}
    (hc : ∀ u : S, c u = ((P u - δ • u - D u : S) : Completion S))
    (hc' : ∀ u : S, c' u = ((P' u - δ • u - D u : S) : Completion S))
    (h : ∀ u, P' (U u) = U (P u)) : CarriesTerm D U c c' := fun u => by
  rw [hc, hc', ← Completion.coe_add, ← Completion.coe_add, sub_add_cancel, sub_add_cancel, h,
    completionCongr_coe, map_sub, map_smul]

private theorem deform_conjugatePairs {g : N.bundle.gaugeGroup}
    {D D' : Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (h : ∀ u, D' (N.bundle.conjugatePairs g u) = N.bundle.conjugatePairs g (D u)) (s : ℝ)
    (u : SmoothSection N.bundle.imaginaryPairs) :
    v.deform D' s (N.bundle.conjugatePairs g u) = N.bundle.conjugatePairs g (v.deform D s u) := by
  have h1 (u) : v.sections (N.bundle.conjugatePairs g u) =
      N.bundle.conjugatePairs g (v.sections u) := (conjugatePairs_sections v g u).symm
  simp only [UnitForm.deform, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    complexPart_apply, LinearMap.neg_apply, h, h1, map_add, map_sub, map_smul, map_neg]

/-- **Gauge transformations carry** the deformed operators of connections. -/
theorem IsDeformedTerm.carriesTerm {hB : N.bundle.IsConnection B} {s δ : ℝ} {c c' : N.ZeroTerm}
    (hc : IsDeformedTerm v (N.term.hessian hB) s δ c) {B' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {hB' : N.bundle.IsConnection B'} (hc' : IsDeformedTerm v (N.term.hessian hB') s δ c')
    {g : N.bundle.gaugeGroup} (h : B' = N.bundle.gaugeTransform (g⁻¹).1 B) :
    CarriesTerm N.bundle.isParallelSymbol_imaginaryPairs.operator (N.bundle.conjugatePairs g)
      c c' := by
  subst h
  exact carriesTerm_of_forall_eq hc hc' (deform_conjugatePairs (v := v) (fun u =>
    N.term.hessian_gaugeTransform hB (QuaternionBundle.inv_mem_gaugeGroup g.2) u) s)

/-- The term is determined by the Hessian. -/
theorem IsDeformedTerm.eq {D : Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)} {s δ : ℝ}
    {c c' : N.ZeroTerm} (hc : IsDeformedTerm v D s δ c) (hc' : IsDeformedTerm v D s δ c') :
    c = c' :=
  ContinuousLinearMap.coeFn_injective (Completion.ext c.continuous c'.continuous fun u =>
    (hc u).trans (hc' u).symm)

private theorem sub_smul_id_apply {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D P P' : Module.End ℝ S} {c : Completion S →L[ℝ] Completion S}
    (hc : ∀ u : S, c u = ((P u - D u : S) : Completion S)) (h : ∀ u, P' u = P u) (δ : ℝ) (u : S) :
    (c - δ • .id ℝ _) u = ((P' u - δ • u - D u : S) : Completion S) := by
  rw [h, sub_right_comm, Completion.coe_sub, Completion.coe_smul, ← hc]
  rfl

/-- The term of a connection which is not deformed. -/
theorem isDeformedTerm_limitTerm (hB : N.bundle.IsConnection B) (δ : ℝ) :
    IsDeformedTerm v (N.term.hessian hB) 0 δ (N.term.limitTerm hB - δ • .id ℝ _) :=
  sub_smul_id_apply (N.term.limitTerm_coe hB) (fun u => by simp [UnitForm.deform]) δ

/-- **The deformed operators** tend to the linearised equations late and to the complex linear
operator early. -/
theorem IsDeformedTerm.line_mem_lines {hB : N.bundle.IsConnection B} {δ : ℝ} {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t : ℝ, IsDeformedTerm v (N.term.hessian hB) (switchTime t) δ (c t)) {β₀ β₁ : N.ZeroTerm}
    (h₀ : IsDeformedTerm v (N.term.hessian hB) 0 δ β₀)
    (h₁ : IsDeformedTerm v (N.term.hessian hB) 1 δ β₁) : N.line c ∈ N.lines (-1) β₀ β₁ := by
  have h {t r : ℝ} {β : N.ZeroTerm} (ht : switchTime t = r)
      (hβ : IsDeformedTerm v (N.term.hessian hB) r δ β) : β = c t := by
    subst ht
    exact hβ.eq (hc t)
  exact ⟨c, tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun t ht =>
    h (Real.smoothTransition.zero_of_nonpos (by linarith)) h₀),
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun t ht =>
      h (Real.smoothTransition.one_of_one_le (by linarith)) h₁), rfl⟩

end SliceDatum

namespace FloerSlice

variable {N : FloerSlice}

open SliceDatum

/-- **The framing of a generator** has the same sign at all connections of its class. -/
theorem hasSign_transport_conjugate {τ : FrameZeroForm N.data.atlas}
    (hτ : N.reference.bundle.IsBundleIso N.reference.bundle τ)
    (hs : N.reference.spin.IsCompatible N.reference.spin (univ \ (∅ ∪ N.marked.curve)) τ)
    {α β : FrameOneForm N.data.atlas} (hα : N.reference.bundle.IsConnection α)
    (hβ : N.reference.bundle.IsConnection β) (hαβ : Carries τ α β)
    {B B' : {B // N.datum.term.IsCritical B}}
    (hB : B.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (α - N.reference.form))
    (hB' : B'.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) (β - N.reference.form))
    {T : Module.End ℝ (SmoothSection N.datum.bundle.imaginaryPairs)} {hT : SolvableOperator T}
    (hΦ : IsSlowSpace hT (Official.sectionPath N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) N.reference.isConnection) 0) {δ : ℝ} (hδ : 0 < δ)
    {σ : Label N.unitForm → Label N.unitForm →
      BorderFunction N.datum.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.datum.frame.cylinder.volume)}
    {b : Label N.unitForm → N.datum.ZeroTerm}
    (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.datum.cuts (-1) (by norm_num) a)
      (fun s t : Label N.unitForm => N.datum.lines (-1) (b s) (b t))
      N.datum.conjugateJets N.datum.conjugateLp (range .inr)
      (fun _ _ => complexSigns N.unitForm.jetStructure N.unitForm.lpStructure) σ)
    {c c' : ℝ →ᵇ N.datum.ZeroTerm} {κ κ' : ComplexTerm N.unitForm}
    (hc : ∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian B.2.1) (switchTime t) δ (c t))
    (hc' : ∀ t : ℝ, IsDeformedTerm N.unitForm (N.datum.term.hessian B'.2.1) (switchTime t) δ (c' t))
    (hκ : IsDeformedTerm N.unitForm (N.datum.term.hessian B.2.1) 1 δ κ.1)
    (hκ' : IsDeformedTerm N.unitForm (N.datum.term.hessian B'.2.1) 1 δ κ'.1)
    (hb : IsDeformedTerm N.unitForm (N.datum.term.hessian B.2.1) 0 δ (b (.inl B)))
    (hbκ : IsDeformedTerm N.unitForm (N.datum.term.hessian B.2.1) 1 δ (b (.inr κ)))
    {f : Border (FramePairPath N.data.atlas) (FramePairPath N.data.atlas)} {s : ℤ}
    (hf : (((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ)).weakSpaces
      (hasRates_mul δ).contDiff).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol c)
        ((σ (.inl B) (.inr κ)).carried N.datum.bundle.toPairJets (toPairs N.datum.frame)) f s) :
    (((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ)).weakSpaces
      (hasRates_mul δ).contDiff).HasSign (N.datum.bundle.imaginaryPairs.evolution pairSymbol c')
        ((σ (.inl B') (.inr κ')).carried N.datum.bundle.toPairJets (toPairs N.datum.frame))
        (f.transport (InstantonFloer.Admissible.conjugate τ)
          (InstantonFloer.Admissible.conjugate fun i x => star (τ i x))) s := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  have h0 := Official.exists_conjugatePairs (J := 𝓡 3) N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.marked.isTransverseCurve N.reference hτ hs
  obtain ⟨(u : N.datum.bundle.gaugeGroup), hu, hu₁, hu₂⟩ := h0
  have h1 : B'.1 = N.datum.bundle.gaugeTransform (u⁻¹).1 B.1 :=
    hB'.trans ((hu hα hβ hαβ).trans (congrArg _ hB.symm))
  have h2 : u • (.inl B : Label N.unitForm) = .inl B' := by
    obtain ⟨B'', h2, h3⟩ := Label.smul_inl (v := N.unitForm) u B
    exact h2.trans (congrArg Sum.inl (Subtype.ext (h3.trans h1.symm)))
  have h3 : u • (.inr κ : Label N.unitForm) = .inr κ' :=
    Label.smul_inr_eq (hκ.carriesTerm hκ' h1)
  have h4 := IsSlowSpace.exists_fasterPart hΦ (δ := δ)
    (A := (N.datum.bundle.conjugatePairs u).symm.toLinearEquiv.toLinearMap) fun q =>
      (hu₂ q).imp fun p hp => ⟨hp.1, fun t =>
        ((N.datum.bundle.conjugatePairs u).symm_apply_eq.2 (hp.2 t)).symm⟩
  refine hasSign_transport ((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ))
    (hasRates_mul δ).contDiff u
    (hΦ.exists_fasterPart (A := (N.datum.bundle.conjugatePairs u).toLinearEquiv.toLinearMap) hu₁)
    (fun v => (h4 v).imp fun w hw => ⟨hw.1, fun t =>
      (N.datum.bundle.conjugatePairs u).symm_apply_eq.1 (hw.2 t).symm⟩)
    (fun t => (hc t).carriesTerm (hc' t) h1) (IsDeformedTerm.line_mem_lines hc hb hbκ) ?_ hf
  have h5 {s t : Label N.unitForm} (hs : u • (.inl B : Label N.unitForm) = s)
      (ht : u • (.inr κ : Label N.unitForm) = t) :
      IsMultiple 1 (N.datum.lines (-1) (b (.inl B)) (b (.inr κ))) (σ (.inl B) (.inr κ))
        ((σ s t).carried (N.datum.conjugateJets u).symm (N.datum.conjugateLp u).symm) := by
    subst hs ht
    exact hσ.isKept u _ _
  exact h5 h2 h3

end FloerSlice

end FurtherProofs.InstantonKnot
