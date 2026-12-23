/-
The complex structure of a manifold of complex points of a quotient.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.PointLimits
import Canon.Lemmas.StatementNotions.ChernForm.Pluriharmonic
import Canon.StatementNotions.ChernForm

/-!
# The complex structure of a manifold of points

Let a scheme be glued from quotients of charts modulo a linearly reductive group, and let a manifold
be embedded as an open set of its complex points.  Near a point every regular function is a quotient
of invariants of a chart.  So if the invariants are smooth on the manifold, and their differentials
give a multiplication of tangent vectors by `i`, then this is the complex structure.

## Main results

* `UnitaryBundles.exists_isComplexStructure`: the complex structure.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter QuotientCharts RightComodule StatementNotions Topology
open StatementNotions.SchemePoints
open scoped ContDiff Manifold

namespace UnitaryBundles

variable {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
  [ChartedSpace F M] {L : Type} [CommRing L] [HopfAlgebra ℂ L] {μ : L →ₗ[ℂ] ℂ} {J : Type}
  {Y : Type*} [Category Y] {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {𝒜 : QuotientCharts L π J}
  [∀ i, Algebra.FiniteType ℂ (𝒜.B i)] {Q : 𝒜.Quotient} {j : M → analyticPoints Q.pt} {y : M}

/-- A point over the quotient of a chart is the image of a point of the chart. -/
theorem exists_point_eq (hμ : IsNormalizedIntegral μ) {i : J} {p : analyticPoints Q.pt}
    (hp : p ∈ pointsIn (Q.chartOpen i)) : ∃ x, Q.point i x = p := by
  obtain ⟨t, -, ht⟩ := mem_pointsIn_iff.1 hp
  exact (Q.exists_point_eq_iff hμ).2 ⟨t, ht⟩

omit [TopologicalSpace M] in
/-- The functions on the quotient of a chart are the given ones. -/
theorem evalHom_chartFunctions (hμ : IsNormalizedIntegral μ) {i : J} {f : 𝒜.B i → M → ℂ}
    (hf : ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x, Q.point i x = j y → f b y = x b)
    (hy : j y ∈ pointsIn (Q.chartOpen i)) (b : 𝒜.invariants i) :
    evalHom (j y) hy (Q.chartFunctions i b) = f b y := by
  obtain ⟨x, hx⟩ := exists_point_eq hμ hy
  rw [hf b b.2 y x hx, ← Q.evalHom_point]
  simp only [hx]

/-- Near a point over a chart a regular function is a quotient of invariants. -/
theorem exists_regularFunction_eventuallyEq (hμ : IsNormalizedIntegral μ) (hj : ContinuousAt j y)
    {i : J} {f : 𝒜.B i → M → ℂ}
    (hf : ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x, Q.point i x = j y → f b y = x b)
    (hy : j y ∈ pointsIn (Q.chartOpen i)) {W : Q.pt.left.Opens} (s : Γ(Q.pt.left, W))
    (hW : y ∈ pointsOver j W) :
    ∃ a b : 𝒜.invariants i, f b y ≠ 0 ∧
      regularFunction j s =ᶠ[𝓝 y] fun z => f a z / f b z := by
  obtain ⟨a, b, hb, hab⟩ := exists_eq_div (Q.isAffineOpen_chartOpen i) s hy hW
  obtain ⟨a, rfl⟩ := (Q.chartFunctions i).surjective a
  obtain ⟨b, rfl⟩ := (Q.chartFunctions i).surjective b
  refine ⟨a, b, evalHom_chartFunctions hμ hf hy b ▸ hb, ?_⟩
  have hU := Q.isAffineOpen_chartOpen i
  filter_upwards [hj.eventually_mem ((isOpen_pointsIn _).mem_nhds hy), hj.eventually_mem
    ((isOpen_pointsIn _).mem_nhds ((mem_pointsIn_basicOpen hU _ _ hy).2 hb))] with z hz hbz
  obtain ⟨hW, e⟩ := hab (j z) hz ((mem_pointsIn_basicOpen hU _ _ hz).1 hbz)
  rw [regularFunction, evalOrZero_of_mem s hW, e, evalHom_chartFunctions hμ hf,
    evalHom_chartFunctions hμ hf]

/-- A quotient of smooth functions with complex-linear differentials. -/
theorem mvfderiv_div_apply {a b : M → ℂ} (ha : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ a y)
    (hb : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ b y) (h₀ : b y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun z => a z / b z) y ∧
      ∀ A : TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y,
        (∀ v, mvfderiv 𝓘(ℝ, F) a y (A v) = Complex.I * mvfderiv 𝓘(ℝ, F) a y v) →
        (∀ v, mvfderiv 𝓘(ℝ, F) b y (A v) = Complex.I * mvfderiv 𝓘(ℝ, F) b y v) → ∀ v,
          mvfderiv 𝓘(ℝ, F) (fun z => a z / b z) y (A v) =
            Complex.I * mvfderiv 𝓘(ℝ, F) (fun z => a z / b z) y v := by
  have hab := ha.prodMk_space hb
  have hG : ContDiffAt ℂ ∞ (fun p : ℂ × ℂ => p.1 / p.2) (a y, b y) :=
    contDiffAt_fst.div contDiffAt_snd h₀
  refine ⟨(hG.restrict_scalars ℝ).comp_contMDiffAt (f := fun z => (a z, b z)) hab,
    fun A hA hA' v => ?_⟩
  have hd : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ × ℂ) (fun z => (a z, b z)) y
      ((mvfderiv 𝓘(ℝ, F) a y).prod (mvfderiv 𝓘(ℝ, F) b y)) :=
    have h₁ := (ha.mdifferentiableAt (by simp)).hasMFDerivAt
    have h₂ := (hb.mdifferentiableAt (by simp)).hasMFDerivAt
    ⟨h₁.1.prodMk h₂.1, h₁.2.prodMk h₂.2⟩
  refine mvfderiv_comp_apply_eq_smul (G := fun p : ℂ × ℂ => p.1 / p.2) (F := fun z => (a z, b z))
    (fun v => ?_) (hG.differentiableAt (by simp)) hd.mdifferentiableAt v
  have h₃ : ∀ v, mvfderiv 𝓘(ℝ, F) (fun z => (a z, b z)) y v =
      (mvfderiv 𝓘(ℝ, F) a y v, mvfderiv 𝓘(ℝ, F) b y v) := fun v =>
    congrArg (fun L => L v) hd.mfderiv
  rw [h₃, h₃, hA, hA']
  rfl

/-- Functionals that determine the multiplication of every vector by `i`. -/
theorem exists_clm_of_existsUnique [FiniteDimensional ℝ F] {κ : Type*} {L : κ → F →L[ℝ] ℂ}
    (h : ∀ u, ∃! v, ∀ b, L b v = Complex.I * L b u) :
    ∃ A : F →L[ℝ] F, ∀ u b, L b (A u) = Complex.I * L b u := by
  choose A hA hAu using h
  let A' : F →ₗ[ℝ] F :=
    { toFun := A
      map_add' := fun u v => (hAu (u + v) _ fun b => by simp only [map_add, hA _ b, mul_add]).symm
      map_smul' := fun c u => (hAu (c • u) _ fun b => by
        simp only [map_smul, hA _ b, mul_smul_comm, RingHom.id_apply]).symm }
  exact ⟨A'.toContinuousLinearMap, hA⟩

/-- **The complex structure** of a manifold of points on which the invariants are coordinates. -/
theorem exists_isComplexStructure [FiniteDimensional ℝ F] (hμ : IsNormalizedIntegral μ)
    (hj : IsOpenEmbedding j) {f : ∀ i, 𝒜.B i → M → ℂ}
    (hf : ∀ i, ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x, Q.point i x = j y →
      f i b y = x b ∧ ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (f i b) y)
    (hd : ∀ i y x, Q.point i x = j y → ∀ u : TangentSpace 𝓘(ℝ, F) y,
      ∃! v : TangentSpace 𝓘(ℝ, F) y, ∀ b ∈ (𝒜.coaction i).invariants,
        mvfderiv 𝓘(ℝ, F) (f i b) y v = Complex.I * mvfderiv 𝓘(ℝ, F) (f i b) y u) :
    ∃ I, IsComplexStructure 𝓘(ℝ, F) j I ∧ ∀ i y x, Q.point i x = j y →
      ∀ u, ∀ b ∈ (𝒜.coaction i).invariants,
        mvfderiv 𝓘(ℝ, F) (f i b) y (I y u) = Complex.I * mvfderiv 𝓘(ℝ, F) (f i b) y u := by
  have hx : ∀ y, ∃ i x, Q.point i x = j y := fun y => by
    obtain ⟨i, hi⟩ := Q.exists_mem_range (basePoint (j y))
    exact ⟨i, (Q.exists_point_eq_iff hμ).2 hi⟩
  choose i x hx using hx
  have hf' (i : J) : ∀ b ∈ (𝒜.coaction i).invariants, ∀ y x, Q.point i x = j y → f i b y = x b :=
    fun b hb y x h => (hf i b hb y x h).1
  have hmem (i : J) (y : M) (x : 𝒜.B i →ₐ[ℂ] ℂ) (h : Q.point i x = j y) :
      j y ∈ pointsIn (Q.chartOpen i) := h ▸ Q.point_mem_pointsIn i x
  -- the multiplication by `i` in one chart
  have hI : ∀ y, ∃ A : TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y, ∀ u,
      ∀ b ∈ (𝒜.coaction (i y)).invariants, mvfderiv 𝓘(ℝ, F) (f (i y) b) y (A u) =
        Complex.I * mvfderiv 𝓘(ℝ, F) (f (i y) b) y u := fun y => by
    obtain ⟨A, hA⟩ := exists_clm_of_existsUnique (F := F) (κ := 𝒜.invariants (i y))
      (L := fun b => mvfderiv 𝓘(ℝ, F) (f (i y) b) y) fun u => by
        obtain ⟨v, hv, huv⟩ := hd (i y) y (x y) (hx y) u
        exact ⟨v, fun b => hv b b.2, fun w hw => huv w fun b hb => hw ⟨b, hb⟩⟩
    exact ⟨A, fun u b hb => hA u ⟨b, hb⟩⟩
  choose I hI using hI
  -- it multiplies the differentials of all regular functions
  have hreg {W : Q.pt.left.Opens} (s : Γ(Q.pt.left, W)) (y : M) (hy : y ∈ pointsOver j W) :
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (regularFunction j s) y ∧ ∀ v,
        mvfderiv 𝓘(ℝ, F) (regularFunction j s) y (I y v) =
          Complex.I * mvfderiv 𝓘(ℝ, F) (regularFunction j s) y v := by
    obtain ⟨a, b, h₀, he⟩ := exists_regularFunction_eventuallyEq hμ hj.continuous.continuousAt
      (hf' (i y)) (hmem _ y _ (hx y)) s hy
    obtain ⟨h₁, h₂⟩ := mvfderiv_div_apply (hf _ a a.2 y _ (hx y)).2 (hf _ b b.2 y _ (hx y)).2 h₀
    refine ⟨h₁.congr_of_eventuallyEq he, ?_⟩
    rw [mvfderiv_congr he]
    exact h₂ (I y) (fun v => hI y v a a.2) fun v => hI y v b b.2
  have hinv (i : J) (y : M) (x : 𝒜.B i →ₐ[ℂ] ℂ) (h : Q.point i x = j y) (b : 𝒜.invariants i) :
      regularFunction j (Q.chartFunctions i b) =ᶠ[𝓝 y] f i b := by
    filter_upwards [hj.continuous.continuousAt.eventually_mem
      ((isOpen_pointsIn _).mem_nhds (hmem i y x h))] with z hz
    rw [regularFunction, evalOrZero_of_mem _ hz, evalHom_chartFunctions hμ (hf' i)]
  refine ⟨I, ⟨hj, fun s => ⟨fun y hy => (hreg s y hy).1.contMDiffWithinAt, fun y hy =>
    (hreg s y hy).2⟩, fun y v hv => ?_⟩, fun i y x h u b hb => ?_⟩
  · refine (hd (i y) y (x y) (hx y) 0).unique (fun b hb => ?_) fun b hb => by simp
    rw [map_zero, mul_zero, ← mvfderiv_congr (hinv _ y _ (hx y) ⟨b, hb⟩)]
    exact hv _ (hmem _ y _ (hx y))
  · rw [← mvfderiv_congr (hinv i y x h ⟨b, hb⟩)]
    exact (hreg _ y (hmem i y x h)).2 u

end UnitaryBundles
