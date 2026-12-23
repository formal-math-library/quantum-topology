/-
The Hessian of the Chern-Simons-Dirac functional on the slice of the gauge action, and
non-degenerate monopoles.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.GaugeProjection
import Canon.Lemmas.SeibergWitten.FrameTransport.GaugeOrthogonal
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Flow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Range

/-!
# The Hessian of a monopole

The linearised operator with gauge fixing at a configuration `c = (ψ, A)` has the form
`T = (F + G, G^*)`.  Here `F` is the derivative at `c` of the Seiberg-Witten map, `G` is the
infinitesimal action of the gauge group on `c`, and `G^*` is the formal adjoint of `G`.  The Hessian
of the Chern-Simons-Dirac functional on the space of gauge classes is the operator
`H = P ∘ F` from the kernel of `G^*` in `L²_1` to the kernel of `G^*` in `L²`, where `P` is the
orthogonal projection of `L²` on the latter.

The perturbation `i η` changes the Seiberg-Witten map by a constant, so `F` and `H` do not depend on
it.  At a solution of the Dirac equation `F` and `G` have orthogonal ranges, and at an irreducible
configuration `G` is injective.  It follows that an irreducible monopole, for any perturbation, is
non-degenerate in the sense of `SeibergWitten.IsNondegenerate`, that is `T` is invertible, if and
only if its Hessian is invertible.

## Main definitions

In the namespace `FurtherNotions.MonopoleHessian`:

* `differential`, `gaugeDirection`, `gaugeCodirection`: the operators `F`, `G` and `G^*`.
* `slice`, `weakSlice`: the kernels of `G^*` in `L²_1` and in `L²`.
* `hessian`: the Hessian `H`.

## Main results

* `coeFn_differential`, `coeFn_gaugeCodirection`: formulas for `F` and `G^*`.
* `exists_hasFDerivAt_differential`: for every perturbation `F` is the derivative of the
  Seiberg-Witten map.
* `inner_gaugeCodirection`: `G^*` is adjoint to `G`.
* `topologicalClosure_slice`: the kernel of `G^*` in `L²` is the closure of its kernel in `L²_1`.
* `isNondegenerate_iff_isInvertible_hessian`: the non-degenerate monopoles are the irreducible
  monopoles with invertible Hessian.

## See more

* M. Bohn, *An introduction to Seiberg-Witten theory on closed 3-manifolds*: formulas (I, 8) to
  (I, 12) and (II, 14), Definition (II, 4.2), Lemma (II, 4.4).
-/

open Set Filter Topology MeasureTheory Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherNotions.MonopoleHessian

/-- Pairs of a spinor and a real one-form at a point, with the Euclidean scalar product. -/
abbrev PairSpace : Type := WithLp 2 (ℍ[ℝ] × EuclideanSpace ℝ (Fin 3))

/-- The identification of pairs with their Euclidean space. -/
def pairEquiv : (ℍ[ℝ] × (Fin 3 → ℝ)) ≃L[ℝ] PairSpace :=
  ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ]).prodCongr (EuclideanSpace.equiv (Fin 3) ℝ).symm).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (EuclideanSpace ℝ (Fin 3))).symm

/-- The scalar product of pairs. -/
theorem inner_pairEquiv (v w : ℍ[ℝ] × (Fin 3 → ℝ)) :
    ⟪pairEquiv v, pairEquiv w⟫ = configurationPairing v w := by
  simp [pairEquiv, configurationPairing, Quaternion.inner_def, dotProduct,
    WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The pair of a triple. -/
def triplePair : TripleSpace →L[ℝ] PairSpace :=
  (pairEquiv : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] PairSpace) ∘L tripleToPair ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)

/-- The function of a triple. -/
def tripleFunction : TripleSpace →L[ℝ] ℝ :=
  functionPart ∘L (tripleEquiv.symm : TripleSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)

/-- The pair of a triple given by its components. -/
theorem triplePair_tripleEquiv (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    triplePair (tripleEquiv v) = pairEquiv (v.1, v.2.1) := by
  simp [triplePair]

/-- The function of a triple given by its components. -/
theorem tripleFunction_tripleEquiv (v : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
    tripleFunction (tripleEquiv v) = v.2.2 := by
  simp [tripleFunction, functionPart]

/-- The scalar product of triples is the sum of those of the pairs and of the functions. -/
theorem inner_tripleSpace (p q : TripleSpace) :
    ⟪p, q⟫ = ⟪triplePair p, triplePair q⟫ + ⟪tripleFunction p, tripleFunction q⟫ := by
  obtain ⟨v, rfl⟩ := tripleEquiv.surjective p
  obtain ⟨w, rfl⟩ := tripleEquiv.surjective q
  rw [inner_tripleEquiv 0, triplePair_tripleEquiv, triplePair_tripleEquiv, inner_pairEquiv,
    tripleFunction_tripleEquiv, tripleFunction_tripleEquiv]
  simp [configurationPairing, spinorInner, mul_comm]

/-- The scalar product of square integrable triples is the sum of those of the pairs and of the
functions. -/
theorem inner_tripleLp {X : Type*} [MeasurableSpace X] {μ : Measure X} (p q : Lp TripleSpace 2 μ) :
    ⟪p, q⟫ = ⟪triplePair.compLpL 2 μ p, triplePair.compLpL 2 μ q⟫ +
      ⟪tripleFunction.compLpL 2 μ p, tripleFunction.compLpL 2 μ q⟫ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [triplePair.coeFn_compLp p, triplePair.coeFn_compLp q,
    tripleFunction.coeFn_compLp p, tripleFunction.coeFn_compLp q] with x h1 h2 h3 h4
  refine (inner_tripleSpace _ _).trans ?_
  rw [← h1, ← h2, ← h3, ← h4]
  rfl

/-- Square integrable triples with the same pair and the same function are equal. -/
theorem tripleLp_ext {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : Lp TripleSpace 2 μ}
    (h1 : triplePair.compLpL 2 μ p = triplePair.compLpL 2 μ q)
    (h2 : tripleFunction.compLpL 2 μ p = tripleFunction.compLpL 2 μ q) : p = q := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_tripleLp, map_sub, map_sub, h1, h2,
    sub_self, sub_self, inner_zero_left, inner_zero_left, add_zero]

/-- Every square integrable pair is the pair of a triple without function. -/
theorem exists_triplePair_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (y : Lp PairSpace 2 μ) :
    ∃ p : Lp TripleSpace 2 μ, triplePair.compLpL 2 μ p = y ∧ tripleFunction.compLpL 2 μ p = 0 := by
  let L : PairSpace →L[ℝ] TripleSpace :=
    (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace) ∘L pairToTriple ∘L
      (pairEquiv.symm : PairSpace →L[ℝ] ℍ[ℝ] × (Fin 3 → ℝ))
  refine ⟨L.compLpL 2 μ y, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [triplePair.coeFn_compLp (L.compLpL 2 μ y), L.coeFn_compLp y] with x h1 h2
    refine h1.trans ?_
    rw [show (L.compLpL 2 μ y) x = L (y x) from h2]
    exact (triplePair_tripleEquiv _).trans (pairEquiv.apply_symm_apply (y x))
  · filter_upwards [tripleFunction.coeFn_compLp (L.compLpL 2 μ y), L.coeFn_compLp y,
      Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3
    refine h1.trans ?_
    rw [show (L.compLpL 2 μ y) x = L (y x) from h2, h3]
    exact tripleFunction_tripleEquiv _

/-- Every square integrable function is the function of a triple without pair. -/
theorem exists_tripleFunction_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} (y : Lp ℝ 2 μ) :
    ∃ p : Lp TripleSpace 2 μ, triplePair.compLpL 2 μ p = 0 ∧ tripleFunction.compLpL 2 μ p = y := by
  let L : ℝ →L[ℝ] TripleSpace :=
    (tripleEquiv : ℍ[ℝ] × (Fin 3 → ℝ) × ℝ →L[ℝ] TripleSpace) ∘L functionTriple
  refine ⟨L.compLpL 2 μ y, Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [triplePair.coeFn_compLp (L.compLpL 2 μ y), L.coeFn_compLp y,
      Lp.coeFn_zero PairSpace 2 μ] with x h1 h2 h3
    refine h1.trans ?_
    rw [show (L.compLpL 2 μ y) x = L (y x) from h2, h3]
    exact (triplePair_tripleEquiv _).trans (map_zero pairEquiv)
  · filter_upwards [tripleFunction.coeFn_compLp (L.compLpL 2 μ y), L.coeFn_compLp y] with x h1 h2
    refine h1.trans ?_
    rw [show (L.compLpL 2 μ y) x = L (y x) from h2]
    exact tripleFunction_tripleEquiv _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x}

section Operators

/-- The values of a pair of class `L²_1`, as an element of `L²`. -/
def pairIncl (he : IsLocalFrameOn I E ∞ e univ) :
    Configuration he →L[ℝ] Lp PairSpace 2 (frameVolume e) :=
  (pairEquiv : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] PairSpace).compLpL 2 (frameVolume e) ∘L
    jetValue he (ℍ[ℝ] × (Fin 3 → ℝ))

omit [T2Space M] [CompactSpace M] in
/-- The inclusion of `L²_1` in `L²` at a point. -/
theorem coeFn_pairIncl (he : IsLocalFrameOn I E ∞ e univ) (h : Configuration he) :
    pairIncl he h =ᵐ[frameVolume e] fun x => pairEquiv (h.1 x).1 := by
  filter_upwards [(pairEquiv : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] PairSpace).coeFn_compLp
    (jetValue he (ℍ[ℝ] × (Fin 3 → ℝ)) h), coeFn_jetValue he h] with x h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

variable (hE : finrank ℝ E = 3) (he : IsLocalFrameOn I E ∞ e univ)
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
  (c : Configuration he)

/-- The operator `F` at the configuration `c`: the pair of the value of the operator with gauge
fixing on a pair. -/
def differential : Configuration he →L[ℝ] Lp PairSpace 2 (frameVolume e) :=
  triplePair.compLpL 2 (frameVolume e) ∘L linearizationL hE he hu (configurationFour hE he c) ∘L
    jetCompL he pairToTriple

/-- The operator `G` at the configuration `c`: the pair of the value of the operator with gauge
fixing on a function. -/
def gaugeDirection : ↥(frameSobolevJets ℝ he) →L[ℝ] Lp PairSpace 2 (frameVolume e) :=
  triplePair.compLpL 2 (frameVolume e) ∘L linearizationL hE he hu (configurationFour hE he c) ∘L
    jetCompL he functionTriple

/-- The operator `G^*` at the configuration `c`: the function of the value of the operator with
gauge fixing on a pair. -/
def gaugeCodirection : Configuration he →L[ℝ] Lp ℝ 2 (frameVolume e) :=
  tripleFunction.compLpL 2 (frameVolume e) ∘L
    linearizationL hE he hu (configurationFour hE he c) ∘L jetCompL he pairToTriple

/-- The values of `F` by the symbol of the operator with gauge fixing. -/
theorem coeFn_differential_linearizationSymbol (h : Configuration he) :
    differential hE he hu c h =ᵐ[frameVolume e] fun x => pairEquiv (tripleToPair
      (linearizationSymbol he u x (c.1 x).1.1 (c.1 x).1.2 (pairJetToTriple (h.1 x)))) := by
  filter_upwards [triplePair.coeFn_compLp
      (linearizationL hE he hu (configurationFour hE he c) (jetCompL he pairToTriple h)),
    coeFn_linearizationL hE he hu (configurationFour hE he c) (jetCompL he pairToTriple h),
    coeFn_jetCompL he pairToTriple h, coeFn_jetValueFour hE he c] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, triplePair_tripleEquiv, h3, show configurationFour hE he c x = (c.1 x).1 from h4]
  rfl

/-- Formula (I, 8): at `c = (ψ, A)` the operator `F` sends the pair of the spinor `φ` and of the
real one-form `b` to `(D_A φ + (1/2) c(i b) ψ, q(ψ, φ) / i - ∗ d b)`. -/
theorem coeFn_differential (h : Configuration he) :
    differential hE he hu c h =ᵐ[frameVolume e] fun x => pairEquiv
      (dirac he u x (c.1 x).1.2 (h.1 x).1.1 (fun i => ((h.1 x).2 i).1) +
          (1 / 2 : ℝ) • spinorSMul (direction he u x) Complex.I (clifford (h.1 x).1.2 (c.1 x).1.1),
        fun k => (quadraticPolar (direction he u x) (c.1 x).1.1 (h.1 x).1.1 (Pi.single k 1)).im -
          (((h.1 x).2 (k + 1)).2 (k + 2) - ((h.1 x).2 (k + 2)).2 (k + 1) -
            ∑ m, structureFunction he (k + 1) (k + 2) m x * (h.1 x).1.2 m)) := by
  filter_upwards [coeFn_differential_linearizationSymbol hE he hu c h] with x hx
  refine hx.trans (congrArg pairEquiv (Prod.ext ?_ (funext fun k => ?_)))
  · simp [linearizationSymbol, linearizationSpinor]
  · simp [linearizationSymbol, linearizationForm]

/-- Formula (I, 10): at `c = (ψ, A)` the operator `G` sends the real function `f` to
`(- i f ψ, 2 d f)`. -/
theorem coeFn_gaugeDirection (f : ↥(frameSobolevJets ℝ he)) :
    gaugeDirection hE he hu c f =ᵐ[frameVolume e] fun x => pairEquiv
      (-((f.1 x).1 • spinorSMul (direction he u x) Complex.I (c.1 x).1.1),
        (2 : ℝ) • (f.1 x).2) := by
  filter_upwards [triplePair.coeFn_compLp
      (linearizationL hE he hu (configurationFour hE he c) (jetCompL he functionTriple f)),
    coeFn_linearizationL hE he hu (configurationFour hE he c) (jetCompL he functionTriple f),
    coeFn_jetCompL he functionTriple f, coeFn_jetValueFour hE he c] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, triplePair_tripleEquiv, h3, show configurationFour hE he c x = (c.1 x).1 from h4,
    show ((functionTriple (f.1 x).1, fun i => functionTriple ((f.1 x).2 i)) :
      (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
        ((0, 0, (f.1 x).1), fun i => (0, 0, (f.1 x).2 i)) from rfl,
    linearizationSymbol_function_jet he x (c.1 x).1 (f.1 x).1 (f.1 x).2, spinorSMul_I, smul_neg,
    neg_neg]

/-- Formula (I, 11): at `c = (ψ, A)` the operator `G^*` sends the pair of the spinor `φ` and of the
real one-form `b` to `2 d^* b - Im ⟨φ, ψ⟩`. -/
theorem coeFn_gaugeCodirection (h : Configuration he) :
    gaugeCodirection hE he hu c h =ᵐ[frameVolume e] fun x =>
      -2 * ∑ i, (((h.1 x).2 i).2 i + frameDivergence he i x * (h.1 x).1.2 i) -
        (spinorInner (direction he u x) (h.1 x).1.1 (c.1 x).1.1).im := by
  filter_upwards [tripleFunction.coeFn_compLp
      (linearizationL hE he hu (configurationFour hE he c) (jetCompL he pairToTriple h)),
    coeFn_linearizationL hE he hu (configurationFour hE he c) (jetCompL he pairToTriple h),
    coeFn_jetCompL he pairToTriple h, coeFn_jetValueFour hE he c] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, tripleFunction_tripleEquiv, h3, show configurationFour hE he c x = (c.1 x).1 from h4]
  simp [linearizationSymbol, linearizationFunction]

/-- **The operator `F` is the derivative of the Seiberg-Witten map**, for every perturbation `i η`
with square integrable `η`. -/
theorem exists_hasFDerivAt_differential (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : MemLp (fun x => (fun k => η x ![e (k + 1) x, e (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume e)) :
    ∃ S : Configuration he → Lp PairSpace 2 (frameVolume e),
      (∀ c, S c =ᵐ[frameVolume e] fun x => pairEquiv (seibergWittenAt he u η x (c.1 x))) ∧
      ∀ c, HasFDerivAt S (differential hE he hu c) c := by
  obtain ⟨Q, D, -, hD, hF⟩ := exists_monopoleMap hE he hu.1 hu.2
  obtain ⟨F, hF, hFd, -⟩ := hF η hη
  let L := (pairEquiv : ℍ[ℝ] × (Fin 3 → ℝ) →L[ℝ] PairSpace)
  refine ⟨fun c => L.compLpL 2 (frameVolume e) (F c), fun c => ?_, fun c => ?_⟩
  · filter_upwards [L.coeFn_compLp (F c), (hF c).1] with x h1 h2
    refine h1.trans ?_
    rw [h2]
    rfl
  · refine ((L.compLpL 2 (frameVolume e)).hasFDerivAt.comp c (hFd c).1).congr_fderiv
      (ContinuousLinearMap.ext fun h => Lp.ext ?_)
    filter_upwards [L.coeFn_compLp (D c h), hD c h,
      coeFn_differential_linearizationSymbol hE he hu c h] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, h3]
    rfl

omit [T2Space M] [CompactSpace M] in
/-- The pair of the triple attached to a pair. -/
theorem triplePair_tripleIncl_pairToTriple (h : Configuration he) :
    triplePair.compLpL 2 (frameVolume e) (tripleIncl he (jetCompL he pairToTriple h)) =
      pairIncl he h := by
  refine Lp.ext ?_
  filter_upwards [triplePair.coeFn_compLp (tripleIncl he (jetCompL he pairToTriple h)),
    coeFn_tripleIncl he (jetCompL he pairToTriple h), coeFn_jetCompL he pairToTriple h,
    coeFn_pairIncl he h] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, triplePair_tripleEquiv, h3, h4]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The function of the triple attached to a pair. -/
theorem tripleFunction_tripleIncl_pairToTriple (h : Configuration he) :
    tripleFunction.compLpL 2 (frameVolume e) (tripleIncl he (jetCompL he pairToTriple h)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [tripleFunction.coeFn_compLp (tripleIncl he (jetCompL he pairToTriple h)),
    coeFn_tripleIncl he (jetCompL he pairToTriple h), coeFn_jetCompL he pairToTriple h,
    Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, tripleFunction_tripleEquiv, h3, h4]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- The pair of the triple attached to a function. -/
theorem triplePair_tripleIncl_functionTriple (f : ↥(frameSobolevJets ℝ he)) :
    triplePair.compLpL 2 (frameVolume e) (tripleIncl he (jetCompL he functionTriple f)) = 0 := by
  refine Lp.ext ?_
  filter_upwards [triplePair.coeFn_compLp (tripleIncl he (jetCompL he functionTriple f)),
    coeFn_tripleIncl he (jetCompL he functionTriple f), coeFn_jetCompL he functionTriple f,
    Lp.coeFn_zero PairSpace 2 (frameVolume e)] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, triplePair_tripleEquiv, h3, h4]
  exact map_zero pairEquiv

omit [T2Space M] [CompactSpace M] in
/-- The function of the triple attached to a function. -/
theorem tripleFunction_tripleIncl_functionTriple (f : ↥(frameSobolevJets ℝ he)) :
    tripleFunction.compLpL 2 (frameVolume e) (tripleIncl he (jetCompL he functionTriple f)) =
      jetValue he ℝ f := by
  refine Lp.ext ?_
  filter_upwards [tripleFunction.coeFn_compLp (tripleIncl he (jetCompL he functionTriple f)),
    coeFn_tripleIncl he (jetCompL he functionTriple f), coeFn_jetCompL he functionTriple f,
    coeFn_jetValue he f] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, tripleFunction_tripleEquiv, h3, h4]
  rfl

/-- Two equal scalar products of square integrable triples, in components. -/
theorem inner_blocks {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q p' q' : Lp TripleSpace 2 μ}
    (h : ⟪p, q⟫ = ⟪p', q'⟫) {q₁ p₁ : Lp PairSpace 2 μ} {q₂ p₂ : Lp ℝ 2 μ}
    (hq₁ : triplePair.compLpL 2 μ q = q₁) (hq₂ : tripleFunction.compLpL 2 μ q = q₂)
    (hp₁ : triplePair.compLpL 2 μ p' = p₁) (hp₂ : tripleFunction.compLpL 2 μ p' = p₂) :
    ⟪triplePair.compLpL 2 μ p, q₁⟫ + ⟪tripleFunction.compLpL 2 μ p, q₂⟫ =
      ⟪p₁, triplePair.compLpL 2 μ q'⟫ + ⟪p₂, tripleFunction.compLpL 2 μ q'⟫ := by
  rw [← hq₁, ← hq₂, ← hp₁, ← hp₂, ← inner_tripleLp, ← inner_tripleLp, h]

/-- **The operator `G^*` is adjoint to `G`**. -/
theorem inner_gaugeCodirection (h : Configuration he) (f : ↥(frameSobolevJets ℝ he)) :
    ⟪gaugeCodirection hE he hu c h, jetValue he ℝ f⟫ =
      ⟪pairIncl he h, gaugeDirection hE he hu c f⟫ := by
  have h1 := inner_blocks (inner_linearizationL hE he hu (configurationFour hE he c)
      (jetCompL he pairToTriple h) (jetCompL he functionTriple f))
    (triplePair_tripleIncl_functionTriple he f) (tripleFunction_tripleIncl_functionTriple he f)
    (triplePair_tripleIncl_pairToTriple he h) (tripleFunction_tripleIncl_pairToTriple he h)
  rwa [inner_zero_right, inner_zero_left, zero_add, add_zero] at h1

/-- The operator `F` is symmetric. -/
theorem inner_differential_comm (h k : Configuration he) :
    ⟪differential hE he hu c h, pairIncl he k⟫ = ⟪pairIncl he h, differential hE he hu c k⟫ := by
  have h1 := inner_blocks (inner_linearizationL hE he hu (configurationFour hE he c)
      (jetCompL he pairToTriple h) (jetCompL he pairToTriple k))
    (triplePair_tripleIncl_pairToTriple he k) (tripleFunction_tripleIncl_pairToTriple he k)
    (triplePair_tripleIncl_pairToTriple he h) (tripleFunction_tripleIncl_pairToTriple he h)
  rwa [inner_zero_right, inner_zero_left, add_zero, add_zero] at h1

/-- A polynomial of degree three in a real parameter which vanishes everywhere has no linear
term. -/
theorem linear_term_eq_zero {a₀ a₁ a₂ a₃ : ℝ}
    (h : ∀ s : ℝ, a₀ + s * a₁ + s ^ 2 * a₂ + s ^ 3 * a₃ = 0) : a₁ = 0 := by
  linarith [h 0, h 1, h (-1), h 2]

include hu in
/-- The unperturbed Seiberg-Witten map is orthogonal to the gauge directions of smooth
functions. -/
theorem inner_value_gaugeDirectionField
    {Y D : Configuration he → Lp (ℍ[ℝ] × (Fin 3 → ℝ)) 2 (frameVolume e)}
    (hYc : Continuous Y) (hY : ∀ c, ⇑(Y c) =ᵐ[frameVolume e]
      fun x => seibergWittenAt he u (fun _ => 0) x (c.1 x))
    {w : M → ℝ} (hw : ContMDiff I 𝓘(ℝ) ∞ w) (hDc : Continuous D)
    (hD : ∀ c, ⇑(D c) =ᵐ[frameVolume e] gaugeDirectionField he u (fun x => (c.1 x).1) w)
    (c : Configuration he) :
    ⟪pairEmbedding (frameVolume e) (Y c), pairEmbedding (frameVolume e) (D c)⟫ = 0 := by
  obtain ⟨f, hf, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he c
  refine tendsto_nhds_unique (((continuous_inner_pairEmbedding hYc hDc).tendsto c).comp hlim)
    (tendsto_const_nhds.congr fun m => ?_)
  rw [Function.comp_apply, inner_pairEmbedding]
  refine Eq.symm ((integral_congr_ae ?_).trans
    ((integral_configurationPairing_seibergWittenAt_gaugeDirectionField he (η := fun _ => 0)
      (contMDiff_direction he u hu.1 hu.2)
      (fun x => by simpa [Fin.sum_univ_three] using sum_sq_direction he u (hu.2 x))
      (fun i x => sum_direction_mul_mfderiv he u hu.2
        ((contMDiff_direction he u hu.1 hu.2).mdifferentiableAt (by simp)) (e i x))
      (fun i => integrable_zero _ _ _) ((hf m).of_le (by simp)) hw).trans (by simp)))
  filter_upwards [hY (FrameHodge.smoothJet he (hf m)), hD (FrameHodge.smoothJet he (hf m)),
    FrameHodge.coeFn_smoothJet he (hf m)] with x h1 h2 h3
  rw [h1, h2, h3, inner_tripleEquiv_pairToTriple]
  simp only [gaugeDirectionField, h3]

/-- **At a solution of the Dirac equation the ranges of `F` and `G` are orthogonal**. -/
theorem inner_differential_gaugeDirection
    (hc : ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0)
    (h : Configuration he) (f : ↥(frameSobolevJets ℝ he)) :
    ⟪differential hE he hu c h, gaugeDirection hE he hu c f⟫ = 0 := by
  obtain ⟨w, hw, hlim⟩ := FrameHodge.exists_seq_smoothJet_tendsto he f
  refine tendsto_nhds_unique ((((innerSL ℝ (differential hE he hu c h)).comp
    (gaugeDirection hE he hu c)).continuous.tendsto f).comp hlim)
    (tendsto_const_nhds.congr fun m => ?_)
  obtain ⟨Q, D, -, hD, hF⟩ := exists_monopoleMap hE he hu.1 hu.2
  obtain ⟨F, hF, hFd, hadd⟩ := hF (fun _ => 0) MemLp.zero'
  obtain ⟨G, hGc, hG⟩ := exists_gaugeDirectionLp he hu (hw m)
  have hzero := inner_value_gaugeDirectionField he hu (hFd c).2.continuous (fun c => (hF c).1)
    (hw m) hGc hG
  -- the gauge direction is affine in the configuration
  have hG' : ∀ a : Configuration he, ∀ᵐ x ∂frameVolume e, (G (c + a) - G c) x =
      (w m x • ((a.1 x).1.1 * imQ (direction he u x)), 0) := fun a => by
    filter_upwards [Lp.coeFn_sub (G (c + a)) (G c), hG (c + a), hG c, Lp.coeFn_add c.1 a.1]
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, gaugeDirectionField, gaugeDirectionField,
      show (c + a).1 x = c.1 x + a.1 x from h4]
    simp [add_mul]
  have hGadd : ∀ s : ℝ, G (c + s • h) = G c + s • (G (c + h) - G c) := fun s => by
    rw [← sub_eq_iff_eq_add']
    refine Lp.ext ?_
    filter_upwards [hG' (s • h), hG' h, Lp.coeFn_smul s (G (c + h) - G c), Lp.coeFn_smul s h.1]
      with x h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, show (s • h).1 x = s • h.1 x from h4]
    simp [smul_comm s]
  have h0 : ⟪pairEmbedding (frameVolume e) (F c),
      pairEmbedding (frameVolume e) (G (c + h) - G c)⟫ = 0 := by
    rw [inner_pairEmbedding]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(hF c).1, hG' h, hc] with x h1 h2 h3
    rw [h1, h2, inner_tripleEquiv_pairToTriple]
    simp [configurationPairing, seibergWittenAt, h3]
  have h1 : ⟪pairEmbedding (frameVolume e) (D c h), pairEmbedding (frameVolume e) (G c)⟫ = 0 := by
    refine linear_term_eq_zero
      (a₀ := ⟪pairEmbedding (frameVolume e) (F c), pairEmbedding (frameVolume e) (G c)⟫)
      (a₂ := ⟪pairEmbedding (frameVolume e) (Q h h), pairEmbedding (frameVolume e) (G c)⟫ +
        ⟪pairEmbedding (frameVolume e) (D c h), pairEmbedding (frameVolume e) (G (c + h) - G c)⟫)
      (a₃ := ⟪pairEmbedding (frameVolume e) (Q h h),
        pairEmbedding (frameVolume e) (G (c + h) - G c)⟫) fun s => ?_
    have h2 := hzero (c + s • h)
    rw [hadd, hGadd] at h2
    simp only [map_add, map_smul, _root_.smul_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, h0] at h2
    linear_combination h2
  rw [inner_pairEmbedding] at h1
  refine h1.symm.trans ?_
  show _ = ⟪differential hE he hu c h, gaugeDirection hE he hu c (FrameHodge.smoothJet he (hw m))⟫
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hD c h, hG c, coeFn_differential_linearizationSymbol hE he hu c h,
    coeFn_gaugeDirection hE he hu c (FrameHodge.smoothJet he (hw m)),
    FrameHodge.coeFn_smoothJet he (hw m)] with x h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, inner_tripleEquiv_pairToTriple, inner_pairEquiv, spinorSMul_I, smul_neg,
    neg_neg]
  rfl

omit hu in
/-- A function of class `L²_1` without derivative is almost everywhere equal to a smooth function
without derivative. -/
theorem exists_contMDiff_of_deriv_eq_zero (f : ↥(frameSobolevJets ℝ he))
    (hf : ∀ᵐ x ∂frameVolume e, (f.1 x).2 = 0) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ (∀ k x, frameDeriv e k g x = 0) ∧
      ∀ᵐ x ∂frameVolume e, (f.1 x).1 = g x := by
  obtain ⟨L, hL⟩ := SobolevEmbedding.exists_jetComp he
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))
  have hval : MemLp (fun x => (f.1 x).1 • (1 : ℍ[ℝ])) 2 (frameVolume e) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).comp_memLp'
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp f.1))
  have h1 : ∀ k, FrameHodge.imCoord k (1 : ℍ[ℝ]) = 0 := fun k => by
    fin_cases k <;> simp [FrameHodge.imCoord_apply]
  obtain ⟨q, hq, hfq, hSq⟩ := FrameHodge.exists_contMDiff_ae_eq_of_weak he
    (h := fun x => (f.1 x).1 • (1 : ℍ[ℝ])) (k := fun _ => (0 : ℍ[ℝ])) hval contMDiff_const
    fun φ hφ => by
      refine Eq.trans ?_ ((FrameHodge.integral_inner_signatureAt he (L f) hφ).symm.trans ?_)
      · exact integral_congr_ae ((hL f).mono fun x hx => by simp [hx])
      · refine integral_congr_ae ((hL f).and hf |>.mono fun x hx => ?_)
        have hzero : FrameHodge.signatureAt he x ((L f).1 x) = 0 := by
          rw [hx.1, ← FrameHodge.mk_coord (FrameHodge.signatureAt he x _),
            FrameHodge.reCoord_signatureAt,
            funext fun k => FrameHodge.imCoord_signatureAt he x _ k]
          ext <;> simp [hx.2, h1, FrameHodge.mk, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        simp [hzero]
  refine ⟨fun y => FrameHodge.reCoord (q y), FrameHodge.reCoord.contMDiff.comp hq,
    (FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq).1,
    hfq.mono fun x hx => ?_⟩
  show _ = FrameHodge.reCoord (q x)
  rw [← hx]
  simp [FrameHodge.reCoord_apply]

/-- **At an irreducible configuration the operator `G` is injective**: a function in its kernel is
constant, and the gauge transformations `exp (i t)`, for `t` small and real, move the configuration.
-/
theorem eq_zero_of_gaugeDirection_eq_zero (hc : IsIrreducible he u c)
    {f : ↥(frameSobolevJets ℝ he)} (hf : gaugeDirection hE he hu c f = 0) : f = 0 := by
  have h0 : ∀ᵐ x ∂frameVolume e, ((f.1 x).1 = 0 ∨ (c.1 x).1.1 = 0) ∧ (f.1 x).2 = 0 := by
    filter_upwards [coeFn_gaugeDirection hE he hu c f, Lp.coeFn_zero PairSpace 2 (frameVolume e)]
      with x h1 h2
    rw [hf, h2, Pi.zero_apply, eq_comm, pairEquiv.map_eq_zero_iff, Prod.mk_eq_zero, neg_eq_zero,
      spinorSMul_I, smul_neg, neg_eq_zero, smul_eq_zero, mul_eq_zero,
      smul_eq_zero_iff_right two_ne_zero] at h1
    refine ⟨h1.1.imp_right fun h => h.resolve_right fun h3 => ?_, h1.2⟩
    have h4 := imQ_mul_imQ_of_unit (n := direction he u x)
      (by simpa [Fin.sum_univ_three] using sum_sq_direction he u (hu.2 x))
    rw [h3, zero_mul] at h4
    simp at h4
  obtain ⟨g, hg, hdg, hfg⟩ := exists_contMDiff_of_deriv_eq_zero he f (h0.mono fun x hx => hx.2)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hC0 : 0 < |C| + 1 := by positivity
  -- the gauge transformation `exp (i g / (|C| + 1))`
  set φ : ℝ → ℂ := fun r => Complex.exp ((r / (|C| + 1) : ℝ) * Complex.I)
  have hφ : ContDiff ℝ ∞ φ :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const _)).mul contDiff_const)).cexp
  have hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (φ ∘ g) := hφ.contMDiff.comp hg
  have hdγ : ∀ i x, frameDeriv e i (φ ∘ g) x = 0 := fun i x => by
    rw [frameDeriv, mfderiv_comp x (hφ.contMDiff.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) φ (g x) : ℝ →L[ℝ] ℂ) (hdg i x)).trans
      (ContinuousLinearMap.map_zero _)
  have hn : ∀ x, ‖(φ ∘ g) x‖ = 1 := fun x => Complex.norm_exp_ofReal_mul_I _
  have hfix := hc.2.2 (φ ∘ g) ⟨⟨memFrameL2Sobolev_of_contMDiff he 2 hγ, ae_of_all _ hn⟩, hu,
    fun i => frameDeriv e i (φ ∘ g), fun i => isWeakFrameDeriv_frameDeriv he i (hγ.of_le (by simp)),
    by
      filter_upwards [h0, hfg] with x h1 h2
      refine ⟨?_, fun i => by simp [hdγ]⟩
      rcases h1.1 with h3 | h3
      · rw [h2] at h3
        simp [φ, h3, spinorSMul]
      · rw [h3]
        simp [spinorSMul]⟩
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he f ?_
  filter_upwards [hfix, hfg] with x h1 h2
  rw [h2]
  have h3 : Real.sin (g x / (|C| + 1)) = 0 := by
    rw [← Complex.exp_ofReal_mul_I_im]
    exact (congrArg Complex.im h1).trans Complex.one_im
  have h4 : |g x / (|C| + 1)| ≤ 1 := by
    rw [abs_div, abs_of_pos hC0, div_le_one hC0]
    exact (hC x (mem_univ x)).trans ((le_abs_self C).trans (by linarith))
  have h5 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [neg_le_of_abs_le h4, Real.pi_gt_three])
    (by linarith [le_of_abs_le h4, Real.pi_gt_three])).1 h3
  exact (div_eq_zero_iff.1 h5).resolve_right hC0.ne'

/-- **The operator with gauge fixing is `(F + G, G^*)`**, on the sum of a pair and a function of
class `L²_1`. -/
theorem linearizationL_eq_blocks (h : Configuration he) (f : ↥(frameSobolevJets ℝ he)) :
    triplePair.compLpL 2 (frameVolume e) (linearizationL hE he hu (configurationFour hE he c)
        (jetCompL he pairToTriple h + jetCompL he functionTriple f)) =
      differential hE he hu c h + gaugeDirection hE he hu c f ∧
    tripleFunction.compLpL 2 (frameVolume e) (linearizationL hE he hu (configurationFour hE he c)
        (jetCompL he pairToTriple h + jetCompL he functionTriple f)) =
      gaugeCodirection hE he hu c h := by
  rw [map_add, map_add, map_add]
  refine ⟨rfl, add_eq_left.2 (Lp.ext ?_)⟩
  filter_upwards [tripleFunction.coeFn_compLp
      (linearizationL hE he hu (configurationFour hE he c) (jetCompL he functionTriple f)),
    coeFn_linearizationL hE he hu (configurationFour hE he c) (jetCompL he functionTriple f),
    coeFn_jetCompL he functionTriple f, Lp.coeFn_zero ℝ 2 (frameVolume e)] with x h1 h2 h3 h4
  refine h1.trans ?_
  rw [h2, tripleFunction_tripleEquiv, h3, h4,
    show ((functionTriple (f.1 x).1, fun i => functionTriple ((f.1 x).2 i)) :
      (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) =
        ((0, 0, (f.1 x).1), fun i => (0, 0, (f.1 x).2 i)) from rfl,
    linearizationSymbol_function_jet he x (configurationFour hE he c x) (f.1 x).1 (f.1 x).2]
  rfl

omit [T2Space M] [CompactSpace M] in
/-- Every triple of class `L²_1` is the sum of its pair and its function. -/
theorem exists_eq_pairToTriple_add (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)) :
    ∃ (h : Configuration he) (f : ↥(frameSobolevJets ℝ he)),
      J = jetCompL he pairToTriple h + jetCompL he functionTriple f := by
  refine ⟨jetCompL he tripleToPair J, jetCompL he functionPart J, Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [Lp.coeFn_add (jetCompL he pairToTriple (jetCompL he tripleToPair J)).1
      (jetCompL he functionTriple (jetCompL he functionPart J)).1,
    coeFn_jetCompL he pairToTriple (jetCompL he tripleToPair J),
    coeFn_jetCompL he functionTriple (jetCompL he functionPart J),
    coeFn_jetCompL he tripleToPair J, coeFn_jetCompL he functionPart J] with x h1 h2 h3 h4 h5
  refine Eq.trans ?_ h1.symm
  rw [Pi.add_apply, h2, h3, h4, h5]
  refine Prod.ext ?_ (funext fun i => ?_) <;>
    simp [functionPart]

/-- The kernel of `G^*` in `L²_1`. -/
def slice : Submodule ℝ (Configuration he) := (gaugeCodirection hE he hu c).ker

/-- The kernel of `G^*` in `L²`, that is the square integrable pairs orthogonal to the range of the
operator `G`. -/
def weakSlice : Submodule ℝ (Lp PairSpace 2 (frameVolume e)) :=
  (gaugeDirection hE he hu c).rangeᗮ

/-- The kernel of `G^*` in `L²` is complete. -/
theorem completeSpace_weakSlice : CompleteSpace (weakSlice hE he hu c) :=
  Submodule.instOrthogonalCompleteSpace _

/-- **The Hessian** at the configuration `c`, formula (II, 14): the operator `F` on the kernel of
`G^*` in `L²_1`, followed by the orthogonal projection on the kernel of `G^*` in `L²`. -/
def hessian : slice hE he hu c →L[ℝ] weakSlice hE he hu c :=
  haveI := completeSpace_weakSlice hE he hu c
  (weakSlice hE he hu c).orthogonalProjectionOnto ∘L differential hE he hu c ∘L
    (slice hE he hu c).subtypeL

/-- A pair of class `L²_1` is in the kernel of `G^*` in `L²` if and only if it is in its kernel in
`L²_1`. -/
theorem pairIncl_mem_weakSlice_iff (h : Configuration he) :
    pairIncl he h ∈ weakSlice hE he hu c ↔ h ∈ slice hE he hu c := by
  refine ⟨fun hh => ?_, ?_⟩
  · obtain ⟨p, hp1, hp2⟩ := exists_tripleFunction_eq (gaugeCodirection hE he hu c h)
    have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
    have hp : p = 0 := (compactResolvent_linearizationL hE he hu
      (configurationFour hE he c)).eq_zero_of_forall_inner_incl fun J => by
        obtain ⟨k, f, rfl⟩ := exists_eq_pairToTriple_add he J
        rw [inner_tripleLp, hp1, hp2, inner_zero_left, zero_add, map_add, map_add,
          tripleFunction_tripleIncl_pairToTriple, zero_add,
          tripleFunction_tripleIncl_functionTriple, inner_gaugeCodirection, real_inner_comm]
        exact hh _ ⟨f, rfl⟩
    rw [hp, map_zero] at hp2
    exact hp2.symm
  · rintro hh _ ⟨f, rfl⟩
    rw [real_inner_comm]
    refine (inner_gaugeCodirection hE he hu c h f).symm.trans ?_
    rw [show gaugeCodirection hE he hu c h = 0 from hh, inner_zero_left]

/-- The operator with gauge fixing vanishes on the pairs in the kernels of `F` and of `G^*`. -/
theorem linearizationL_pairToTriple_eq_zero {h : Configuration he} (hh : h ∈ slice hE he hu c)
    (hh0 : differential hE he hu c h = 0) :
    linearizationL hE he hu (configurationFour hE he c) (jetCompL he pairToTriple h) = 0 := by
  refine tripleLp_ext ?_ ?_
  · rw [map_zero]
    exact hh0
  · rw [map_zero]
    exact hh

section DiracSolution

variable (hc : ∀ᵐ x ∂frameVolume e,
  dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0)

include hc

/-- At a solution of the Dirac equation `F` takes values in the kernel of `G^*`. -/
theorem differential_mem_weakSlice (h : Configuration he) :
    differential hE he hu c h ∈ weakSlice hE he hu c := by
  rintro _ ⟨f, rfl⟩
  exact (real_inner_comm _ _).trans (inner_differential_gaugeDirection hE he hu c hc h f)

/-- At a solution of the Dirac equation the Hessian is the restriction of `F`. -/
theorem coe_hessian (h : slice hE he hu c) :
    (hessian hE he hu c h : Lp PairSpace 2 (frameVolume e)) = differential hE he hu c h :=
  haveI := completeSpace_weakSlice hE he hu c
  Submodule.starProjection_eq_self_iff.2 (differential_mem_weakSlice hE he hu c hc h)

/-- At an irreducible solution of the Dirac equation, a triple of class `L²_1` which the operator
with gauge fixing sends to a pair in the kernel of `G^*` is itself a pair in the kernel of `G^*`. -/
theorem exists_mem_slice (hirr : IsIrreducible he u c)
    {J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he)} {y : Lp PairSpace 2 (frameVolume e)}
    (hy : y ∈ weakSlice hE he hu c)
    (h1 : triplePair.compLpL 2 (frameVolume e)
      (linearizationL hE he hu (configurationFour hE he c) J) = y)
    (h2 : tripleFunction.compLpL 2 (frameVolume e)
      (linearizationL hE he hu (configurationFour hE he c) J) = 0) :
    ∃ h ∈ slice hE he hu c, J = jetCompL he pairToTriple h ∧ differential hE he hu c h = y := by
  obtain ⟨h, f, rfl⟩ := exists_eq_pairToTriple_add he J
  obtain ⟨h3, h4⟩ := linearizationL_eq_blocks hE he hu c h f
  rw [h1] at h3
  have hf : gaugeDirection hE he hu c f ∈ weakSlice hE he hu c := by
    rw [← sub_eq_iff_eq_add'.2 h3]
    exact sub_mem hy (differential_mem_weakSlice hE he hu c hc h)
  have hf0 : f = 0 :=
    eq_zero_of_gaugeDirection_eq_zero hE he hu c hirr (inner_self_eq_zero.1 (hf _ ⟨f, rfl⟩))
  rw [hf0, map_zero, add_zero] at h3
  exact ⟨h, h4.symm.trans h2, by rw [hf0, map_zero, add_zero], h3.symm⟩

/-- The range of the Hessian at an irreducible solution of the Dirac equation: a pair in the kernel
of `G^*` in `L²` which is orthogonal to the kernel of the Hessian is a value of the Hessian, at an
element orthogonal to its kernel. -/
theorem exists_differential_eq (hirr : IsIrreducible he u c) {z : Lp PairSpace 2 (frameVolume e)}
    (hz : z ∈ weakSlice hE he hu c)
    (h0 : ∀ h ∈ slice hE he hu c, differential hE he hu c h = 0 → ⟪pairIncl he h, z⟫ = 0) :
    ∃ h ∈ slice hE he hu c, differential hE he hu c h = z ∧
      ∀ k ∈ slice hE he hu c, differential hE he hu c k = 0 →
        ⟪pairIncl he k, pairIncl he h⟫ = 0 := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  obtain ⟨p, hp1, hp2⟩ := exists_triplePair_eq z
  obtain ⟨a, rfl, ha⟩ := (compactResolvent_linearizationL hE he hu
    (configurationFour hE he c)).exists_apply_eq (y := p) fun v hv => by
      obtain ⟨h, hh, rfl, hh0⟩ := exists_mem_slice hE he hu c hc hirr (zero_mem _)
        (by rw [hv, map_zero]) (by rw [hv, map_zero])
      rw [inner_tripleLp, hp1, hp2, inner_zero_right, add_zero, triplePair_tripleIncl_pairToTriple]
      exact h0 h hh hh0
  obtain ⟨h, hh, rfl, hh0⟩ := exists_mem_slice hE he hu c hc hirr hz hp1 hp2
  refine ⟨h, hh, hh0, fun k hk hk0 => ?_⟩
  have h1 := ha _ (linearizationL_pairToTriple_eq_zero hE he hu c hk hk0)
  rwa [inner_tripleLp, triplePair_tripleIncl_pairToTriple, triplePair_tripleIncl_pairToTriple,
    tripleFunction_tripleIncl_pairToTriple, inner_zero_left, add_zero] at h1

/-- **The kernel of `G^*` in `L²` is the closure of its kernel in `L²_1`**, at an irreducible
solution of the Dirac equation. -/
theorem topologicalClosure_slice (hirr : IsIrreducible he u c) :
    ((slice hE he hu c).map (pairIncl he).toLinearMap).topologicalClosure =
      weakSlice hE he hu c := by
  set K := ((slice hE he hu c).map (pairIncl he).toLinearMap).topologicalClosure
  have hK : K ≤ weakSlice hE he hu c := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    rintro _ ⟨h, hh, rfl⟩
    exact (pairIncl_mem_weakSlice_iff hE he hu c h).2 hh
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hK).symm.trans ?_ |>.symm
  rw [sup_eq_left]
  rintro z ⟨hz, hz'⟩
  have hzs : ∀ h ∈ slice hE he hu c, ⟪pairIncl he h, z⟫ = 0 := fun h hh =>
    hz _ (Submodule.le_topologicalClosure _ ⟨h, hh, rfl⟩)
  obtain ⟨h, hh, hhz, hk⟩ := exists_differential_eq hE he hu c hc hirr hz' fun h hh _ => hzs h hh
  obtain ⟨k, hk, hkh, -⟩ := exists_differential_eq hE he hu c hc hirr
    ((pairIncl_mem_weakSlice_iff hE he hu c h).2 hh) hk
  have h0 : pairIncl he h = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    nth_rw 1 [← hkh]
    rw [inner_differential_comm, hhz]
    exact hzs k hk
  have h1 : h = 0 := frameSobolevJets_eq_zero_of_fst_ae_eq_zero he h (by
    filter_upwards [coeFn_pairIncl he h, Lp.coeFn_zero PairSpace 2 (frameVolume e)] with x h1 h2
    rw [h0, h2] at h1
    exact pairEquiv.map_eq_zero_iff.1 h1.symm)
  rw [← hhz, h1, map_zero]
  exact zero_mem K

/-- **Lemma (II, 4.4)**: at an irreducible solution of the Dirac equation the Hessian is invertible
if and only if the operator with gauge fixing is injective. -/
theorem isInvertible_hessian_iff (hirr : IsIrreducible he u c) :
    (hessian hE he hu c).IsInvertible ↔
      Function.Injective (linearizationL hE he hu (configurationFour hE he c)) := by
  have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he
  refine ⟨fun ⟨H, hH⟩ => (injective_iff_map_eq_zero _).2 fun J hJ => ?_, fun hT => ?_⟩
  · obtain ⟨h, hh, rfl, h0⟩ := exists_mem_slice hE he hu c hc hirr (zero_mem _)
      (by rw [hJ, map_zero]) (by rw [hJ, map_zero])
    have h1 : H ⟨h, hh⟩ = 0 := by
      rw [← ContinuousLinearEquiv.coe_coe, hH]
      exact Subtype.ext ((coe_hessian hE he hu c hc _).trans h0)
    rw [show h = 0 from congrArg Subtype.val (H.map_eq_zero_iff.1 h1), map_zero]
  · have hb := (compactResolvent_linearizationL hE he hu
      (configurationFour hE he c)).bijective_of_injective (c := 0) (by rwa [zero_smul, sub_zero])
    rw [zero_smul, sub_zero] at hb
    have := completeSpace_frameSobolevJets (V := ℍ[ℝ] × (Fin 3 → ℝ)) he
    have := completeSpace_weakSlice hE he hu c
    have : CompleteSpace (slice hE he hu c) :=
      (gaugeCodirection hE he hu c).isClosed_ker.completeSpace_coe
    have hker : (hessian hE he hu c).ker = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun h hh => Subtype.ext ?_
      have h1 : jetCompL he pairToTriple (h : Configuration he) = 0 :=
        hT ((linearizationL_pairToTriple_eq_zero hE he hu c h.2
          ((coe_hessian hE he hu c hc h).symm.trans (congrArg Subtype.val hh))).trans
            (map_zero _).symm)
      rw [← jetCompL_jetCompL he (L := pairToTriple) (L' := tripleToPair) (fun v => by simp)
        (h : Configuration he), h1, map_zero]
      rfl
    have hrange : (hessian hE he hu c).range = ⊤ := by
      refine LinearMap.range_eq_top.2 fun y => ?_
      obtain ⟨p, hp1, hp2⟩ := exists_triplePair_eq (y : Lp PairSpace 2 (frameVolume e))
      obtain ⟨J, rfl⟩ := hb.2 p
      obtain ⟨h, hh, -, h0⟩ := exists_mem_slice hE he hu c hc hirr y.2 hp1 hp2
      exact ⟨⟨h, hh⟩, Subtype.ext ((coe_hessian hE he hu c hc _).trans h0)⟩
    exact ⟨.ofBijective (𝕜 := ℝ) (E := slice hE he hu c) (F := weakSlice hE he hu c)
      (hessian hE he hu c) hker hrange, rfl⟩

end DiracSolution

/-- The operator with gauge fixing is injective on classes of functions if and only if it is
injective from `L²_1` to `L²`. -/
theorem injective_linearization_iff :
    Function.Injective (linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2)) ↔
      Function.Injective (linearizationL hE he hu (configurationFour hE he c)) := by
  have h : linearization he u (fun x => (c.1 x).1.1) (fun x => (c.1 x).1.2) =
      tripleGerm (frameVolume e) ∘ₗ
        (linearizationL hE he hu (configurationFour hE he c)).toLinearMap :=
    LinearMap.ext fun J => (tripleGerm_linearizationL hE he hu (configurationFour hE he c)
      (coeFn_jetValueFour hE he c) J).symm
  rw [h, LinearMap.coe_comp, (injective_tripleGerm _).of_comp_iff]
  rfl

omit hu [T2Space M] [CompactSpace M] in
/-- A monopole, for any perturbation, solves the Dirac equation. -/
theorem dirac_eq_zero_of_isMonopole {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hc : IsMonopole he u η c) : ∀ᵐ x ∂frameVolume e,
      dirac he u x (c.1 x).1.2 (c.1 x).1.1 (fun i => ((c.1 x).2 i).1) = 0 :=
  hc.mono fun _ hx => congrArg Prod.fst hx

/-- **Non-degenerate monopoles by the Hessian**, Definition (II, 4.2): for every perturbation `i η`
the non-degenerate monopoles are the irreducible monopoles with invertible Hessian. -/
theorem isNondegenerate_iff_isInvertible_hessian
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    IsNondegenerate he u η c ↔
      IsMonopole he u η c ∧ IsIrreducible he u c ∧ (hessian hE he hu c).IsInvertible := by
  rw [isNondegenerate_iff_injective hE he hu η c, injective_linearization_iff hE he hu c]
  exact and_congr_right fun hm => and_congr_right fun hirr =>
    (isInvertible_hessian_iff hE he hu c (dirac_eq_zero_of_isMonopole he c hm) hirr).symm

end Operators

end FurtherNotions.MonopoleHessian
