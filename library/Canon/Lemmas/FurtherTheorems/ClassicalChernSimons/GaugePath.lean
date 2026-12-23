/-
The lifts of a path of gauge transformations and the transport along the path of pullbacks.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Gauge
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentPhase
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.PairingForm

/-!
# Lifts of paths of gauge transformations

A path `Φ` of gauge transformations pulls a connection `A` back to a path of connections. The
transport along this path and the lifts of the gauge transformations to the Chern–Simons lines
differ by `exp (2πi ∫ 2 ⟨F, ζ⟩)`, with `F` the curvature of the path of connections and `ζ` the
velocity of `Φ`: this is the vertical part of the lifted action.

## Main definitions and results

* `FurtherTheorems.ClassicalChernSimons.gaugeVelocity`: the velocity of a path of gauge
  transformations.
* `FurtherTheorems.ClassicalChernSimons.gaugeLift_eq_exp_smul`: the comparison.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

/-- The map `(t, q) ↦ Φ_t q` of a path of gauge transformations. -/
def gaugePathMap (Φ : ℝ → P.Gauge) (z : ℝ × P.bundle.E) : P.bundle.E :=
  (Φ z.1).toDiffeomorph z.2

/-- The velocity of a path of gauge transformations as a function with values in the Lie algebra:
the value of a connection on the vertical vector `∂_t (Φ_t q)`. -/
def gaugeVelocity (A : P.Connection) (Φ : ℝ → P.Gauge) (z : ℝ × P.bundle.E) :
    GroupLieAlgebra I G :=
  A.1 (gaugePathMap Φ z) (mfderiv (pathModel P) P.IQ (gaugePathMap Φ) z ((1, 0) : ℝ × P.EQ))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullbacks of a connection by a path of gauge transformations, through the map of the
path. -/
theorem gaugePath_apply {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A)
    (t : ℝ) (q : P.bundle.E) (w : TangentSpace P.IQ q) :
    (γ t).1 q w = A.1 (gaugePathMap Φ (t, q))
      (mfderiv (pathModel P) P.IQ (gaugePathMap Φ) (t, q) ((0, w) : ℝ × P.EQ)) := by
  have e := mfderiv_comp_apply_of_eq (g := gaugePathMap Φ) (f := fun q : P.bundle.E => (t, q))
    q (hΦ.mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rfl w
  rw [mfderiv_prod_right] at e
  exact (congrArg (fun l : TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G => l w)
    (congrFun (hγ t) q)).trans
      (congrArg (fun v : P.EQ => A.1 (gaugePathMap Φ (t, q)) v) e)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullbacks of a connection by a smooth path of gauge transformations are a smooth path. -/
theorem isSmoothFamily_gaugePath {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A) : P.IsSmoothFamily γ := by
  have hz : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun t : ℝ => (⟨t, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type)
  have hι := contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (I' := P.IQ) (M' := P.bundle.E) |>.comp ((hz.comp contMDiff_fst).prodMk
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := P.IQ.tangent) (N := TangentBundle P.IQ P.bundle.E)))
  exact (A.2.contMDiff.comp ((hΦ.contMDiff_tangentMap le_rfl).comp hι)).congr fun z =>
    congrArg (@id E) (gaugePath_apply hΦ hγ z.1 z.2.1 z.2.2)

/-- A classifying map of `A` after a path of gauge transformations is a map of `ℝ × P` whose
component along the line, seen from a classifying family, is the velocity of the path. -/
theorem verticalGap_comp_gaugePathMap {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ)) {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : P.IsClassifyingFamily D γ K) (F : PrincipalBundle.connectionMaps D.connection A.1)
    (z : ℝ × P.bundle.E) : verticalGap K (F.1 ∘ gaugePathMap Φ) z = gaugeVelocity A Φ z := by
  have h1 : lineValue K z = 0 := by
    refine (ContinuousLinearMap.ext_iff.1 (hK.2.2 z) ((1, 0) : ℝ × P.EQ)).trans ?_
    show (γ z.1).1 z.2 (mfderiv (pathModel P) P.IQ Prod.snd z ((1, 0) : ℝ × P.EQ)) = 0
    rw [mfderiv_snd]
    exact map_zero _
  have h2 : lineValue (F.1 ∘ gaugePathMap Φ) z = gaugeVelocity A Φ z := by
    refine (ContinuousLinearMap.ext_iff.1 (comp_mfderiv_comp (F.2.1.mdifferentiable (by simp))
      (hΦ.mdifferentiable (by simp)) D.connection z) ((1, 0) : ℝ × P.EQ)).trans ?_
    exact ContinuousLinearMap.ext_iff.1 (F.2.2.2 (gaugePathMap Φ z)) _
  rw [verticalGap, h1, h2, sub_zero]

/-- **The lifts of a path of gauge transformations.** They differ from the transport along the
path of pullbacks by the exponential of the integral of `2 ⟨ζ, F⟩`. -/
theorem gaugeLift_eq_exp_smul {A : P.Connection} {Φ : ℝ → P.Gauge} {γ : ℝ → P.Connection}
    (hΦ : ContMDiff (pathModel P) P.IQ ∞ (gaugePathMap Φ))
    (hγ : ∀ t, P.IsPullback (Φ t) (γ t) A)
    {β : ℝ → (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ t, IsCurvaturePairing D.form (γ t) (fun q => gaugeVelocity A Φ (t, q)) (β t))
    (y : SmoothFundamentalCycle P.surface.orientation 2)
    {Ψ₀ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection}
    {Ψ₁ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ]
      D.line (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection}
    {T : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection →ₗ[ℂ]
      D.line (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection}
    (hΨ₀ : IsGaugeLift D P (Φ 0) Ψ₀) (hΨ₁ : IsGaugeLift D P (Φ 1) Ψ₁)
    (hT : IsTransport D P γ 0 1 T) :
    Ψ₁ = Complex.exp (2 * Real.pi * Complex.I *
      ((∫ t in (0 : ℝ)..1, 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) • T.comp Ψ₀ := by
  obtain ⟨K, k, hK, hk, hkK⟩ := SurfaceBundle.exists_classifyingFamily (D := D) hT.1
  obtain ⟨⟨F⟩, -⟩ := exists_classifying_cycle D (P.field A)
  obtain ⟨f, hf, hfF⟩ := P.isSmooth.exists_baseMap D.isSmooth F.2.1 F.2.2.1
  have hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1 :=
    (SurfaceBundle.isClassifyingFamily_iff.1 hK).slice
  have hJs : ∀ t, (fun q => F.1 (gaugePathMap Φ (t, q))) ∈
      PrincipalBundle.connectionMaps D.connection (γ t).1 := fun t =>
    PrincipalBundle.comp_mem_connectionMaps F.2 (hγ t).mem_connectionMaps
  have hJ : ContMDiff (pathModel P) D.IP ∞ (F.1 ∘ gaugePathMap Φ) := F.2.1.comp hΦ
  refine LinearMap.ext fun s => lineOf_ext_apply (F := ⟨_, hJs 1⟩) (y := y) ?_
  have e := segmentPhase_eq_exp_mul hK.1 hK.2.1 hKs hJ
    (fun g t q => (congrArg F.1 ((Φ t).map_smul g q)).trans (F.2.2.1 g _)) hJs hk
    (j := fun p => f p.2) (hf.comp contMDiff_snd) hkK
    (fun t q => (congrArg f ((Φ t).proj_apply q).symm).trans (hfF _))
    (β := β) (fun t q u v => (hβ t q u v).trans (by
      rw [verticalGap_comp_gaugePathMap hΦ hK F, invariantForm_comm])) (Ka := ⟨_, hKs 0⟩)
    (Kb := ⟨_, hKs 1⟩) (Ja := ⟨_, hJs 0⟩) (Jb := ⟨_, hJs 1⟩) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (Ψ₀ s) (T (Ψ₀ s)) y
  have hT' := hT.2 (Ψ₀ s) K k hk hK hkK ⟨_, hKs 0⟩ ⟨_, hKs 1⟩ (fun _ => rfl) (fun _ => rfl) y
  have h0 := hΨ₀.apply_eq s F ⟨_, hJs 0⟩ (fun _ => rfl) y
  have h1 := hΨ₁.apply_eq s F ⟨_, hJs 1⟩ (fun _ => rfl) y
  have hone : D.productPhase (k := fun p : ℝ × P.surface.carrier => f p.2)
      (hf.comp contMDiff_snd) (Finsupp.single (segmentPath 0 1) 1) y.chain = 1 := by
    rw [D.productPhase_segment]
    exact D.cylinderPhase_const _ hf (fun _ => rfl) y.chainBoundary_eq_zero
  rw [hone, one_mul, h0, ← hT'] at e
  rw [h1]
  show s.1 F y = Complex.exp _ * (T (Ψ₀ s)).1 ⟨_, hJs 1⟩ y
  by_cases hz : (T (Ψ₀ s)).1 ⟨_, hKs 1⟩ y = 0
  · have hz' : (Ψ₀ s).1 ⟨_, hKs 0⟩ y = 0 := by
      rw [hz] at hT'
      refine (mul_eq_zero.1 hT'.symm).resolve_left fun hp => ?_
      have h := D.norm_segmentPhase hk 0 1 y.chain
      rw [hp, norm_zero] at h
      exact zero_ne_one h
    rw [← h0, D.apply_eq_zero (F' := ⟨_, hJs 0⟩) (y' := y) hz',
      D.apply_eq_zero (F' := ⟨_, hJs 1⟩) (y' := y) hz, mul_zero]
  have e' : (T (Ψ₀ s)).1 ⟨_, hJs 1⟩ y = Complex.exp (-2 * Real.pi * Complex.I *
      ((∫ t in (0 : ℝ)..1, 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) * s.1 F y :=
    mul_right_cancel₀ hz (e.trans (by ring))
  rw [e', ← mul_assoc, ← Complex.exp_add, ← add_mul]
  simp

end FurtherTheorems.ClassicalChernSimons

end
