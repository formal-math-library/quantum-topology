/-
Rigid triangles continue with their signs when the paths at the vertices move.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.NearTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.RigidTriangle
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.UniformConvergence
import Canon.Lemmas.FloerAnalysis.TRI.PerturbedFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Signs of triangles for moving paths at the vertices

Let families over the triangle depend smoothly on a parameter, also their paths at the vertices.
Near a regular triangle of index zero of one of them there are triangles of its class for all nearby
parameters, and they have its sign.

## Main results

* `FurtherNotions.UnbrokenTriangles.exists_compact_values_moving`: the values of such families.
* `FurtherNotions.UnbrokenTriangles.eventually_exists_triangleSign_eq`: the triangles and their signs.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open HeegaardFloer.PathCoefficients
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal BoundedContinuousFunction

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

/-- Families that in the ends are paths take their values on one compact set, also when the paths
depend on the parameter: the values at all parameters are read as an operator. -/
theorem exists_compact_values_moving {E X P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {U : Set P} {R : ℝ}
    {H : P → EndomorphismFamily 𝓘(ℝ, E) X} {L : P → Fin 3 → EndomorphismPath 𝓘(ℝ, E) X}
    (hH : ∀ c ∈ U, ∀ z ∈ puncturedTriangle,
      (z ∈ incomingEnd R → H c z = L c 0 (stripCoordinate z)) ∧
      (I * z ∈ incomingEnd R → H c z = L c 1 (stripCoordinate (I * z))) ∧
      (z ∈ outgoingEnd R → H c z = L c 2 (stripCoordinate z))) :
    ∃ C ⊆ puncturedTriangle, IsCompact C ∧
      ∀ z ∈ puncturedTriangle, ∃ z' ∈ C, ∀ c ∈ U, H c z = H c z' := by
  classical
  let B := U → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  let A : B → (B →ᵇ ℝ) →L[ℝ] (B →ᵇ ℝ) := fun b =>
    (BoundedContinuousFunction.evalCLM ℝ b).smulRight 1
  have hA : Function.Injective A := fun b b' h => by_contra fun hne => by
    have := DFunLike.congr_fun (DFunLike.congr_fun h
      (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun q => if q = b then 1 else 0) 1
        fun q => by split_ifs <;> simp)) b
    simp [A, Ne.symm hne] at this
  obtain ⟨C, hC, hCc, hCv⟩ := exists_compact_values (E := B →ᵇ ℝ) (X := B →ᵇ ℝ) (T := R)
    (F₀ := fun z _ => A fun c => H c z) (P := fun k s _ => A fun c => L c k s) fun z hz =>
      ⟨fun h => funext fun _ => congrArg A (funext fun c => (hH c c.2 z hz).1 h),
        fun h => funext fun _ => congrArg A (funext fun c => (hH c c.2 z hz).2.1 h),
        fun h => funext fun _ => congrArg A (funext fun c => (hH c c.2 z hz).2.2 h)⟩
  refine ⟨C, hC, hCc, fun z hz => ?_⟩
  obtain ⟨z', hz', h⟩ := hCv z hz
  exact ⟨z', hz', fun c hc => congrFun (hA (congrFun h 0 :)) ⟨c, hc⟩⟩

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {k : D.TriClass x y v}
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {O : Set ℝ} (hO : IsOpen O)
  {L : ℝ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hL : ∀ s m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L s m))
  {R : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ s ∈ O, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (L s 0) (L s 1) (L s 2) R (H s))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (O ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | FarFloer.Signs.IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)

include hij hjl hil hμ hp hp' hO hL hH hHs in
/-- **Triangles continue with their signs.**  In every neighbourhood of a regular triangle of index
zero each family near its own has a triangle of the class with its sign. -/
theorem eventually_exists_triangleSign_eq {t₀ : ℝ} (ht₀ : t₀ ∈ O)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H t₀) k)
    (hreg : IsRegularTriangle p (H t₀) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀) {Q : Set _} (hQ : Q ∈ 𝓝 u₀) :
    ∀ᶠ s in 𝓝 t₀, ∃ w ∈ Q, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) k ∧
      o.triangleSign (H s) k w = o.triangleSign (H t₀) k u₀ := by
  obtain ⟨Φ, Ψ, V, W, ρ, R₁, hΦ, ξ, hξ, hzero, hbij⟩ := exists_chart_bijective Δ hij hjl hil hp hp'
    (hL t₀ 0) (hL t₀ 1) (hL t₀ 2) (hH t₀ ht₀) hμ hu₀ hreg
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  have hsq : ∀ s ∈ O, ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (v : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), H s z q (H s z q v) = -v := fun s hs z hz =>
    ((hH s hs).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨C, hC, hCc, hCv⟩ := exists_compact_values_moving (U := O) (R := R) (H := H) (L := L)
    fun s hs z hz => ⟨(hH s hs).2.2.1 z hz, (hH s hs).2.2.2.1 z hz, (hH s hs).2.2.2.2 z hz⟩
  obtain ⟨R₂, hco⟩ := hΦ.exists_isPuncturedCoeff_of_compact (J := H) hO hHs hsq (L := 0) hCc hC
    (fun q hq _ => hCv _ (trianglePoint_mem hq)) fun Tk hTk s hs z hz q hq =>
      Δ.exists_straightening hij hjl ((hH s hs).2.1 z hz).1.2 hTk hq
  have : CompleteSpace (Punctured.PuncturedSections D.d isSpaced_zero p) :=
    (Punctured.isClosed_puncturedSpace isSpaced_zero (isClosed_stripBoundarySpace hp hp'
      (fun _ => (CR.realSubspace D.d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace D.d).closed_of_finiteDimensional)).completeSpace_coe
  -- zeros for nearby parameters
  have hdom := (Punctured.isOpen_puncturedDomain hp hp' hO ρ).mem_nhds
    (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos ht₀ hξ)
  have hF := ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt hdom).hasStrictFDerivAt
    (by simp)
  have hinv : (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (t₀, ξ) ∘L
      .inr ℝ ℝ (Punctured.PuncturedSections D.d isSpaced_zero p)).IsInvertible := by
    rw [fderiv_comp_inr_eq_slice hF.hasFDerivAt.differentiableAt]
    exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  have hlim : Tendsto (fun s => (s, hF.implicitFunctionOfProdDomain hinv s)) (𝓝 t₀)
      (𝓝 (t₀, ξ)) :=
    tendsto_id.prodMk_nhds (hF.tendsto_implicitFunctionOfProdDomain hinv)
  -- their triangles
  obtain ⟨hW₀, hcls, -⟩ := id hu₀
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhds_iff.1
    (inter_mem hQ (eventually_triangleClass_eq hNc hNo hNd hW₀))
  have hco' : ∀ s ∈ O, ∃ R', Punctured.IsPuncturedCoeff {0} univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => H s)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => H s) := fun s hs =>
    (Δ.hasTriangleCoefficients hij hjl _ _ _ R).exists_const hΦ ⟨H s, hH s hs⟩ 0
  have hang : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
    fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  have hsign := FarFloer.Signs.eventually_triangleSign_eq o hp hp' hΦ hξ hco
    (continuousOn_familyTopology hO hHs) (fun s hs =>
      ⟨FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hang i) (hang j) (hang l) (hH s hs),
        L s 0, L s 1, L s 2,
        FarFloer.Signs.isTriangleSetting_of_ends x.2 y.2 v.2 (hL s 0).1 (hL s 1).1 (hL s 2).1
          (hH s hs).1 (hsq s hs) (hH s hs).2.2.1 (hH s hs).2.2.2.1 (hH s hs).2.2.2.2
          fun _ _ _ _ _ _ hc => (Δ.hasTriangleCoefficients hij hjl _ _ _ R).exists_const hc
            ⟨H s, hH s hs⟩ 0⟩) ht₀ hu₀
    ⟨FarFloer.Signs.rep_mem_triangleSections_of_moduli Δ hij hjl hil (hL t₀ 0) (hL t₀ 1) (hL t₀ 2)
      (hH t₀ ht₀) hu₀ hΦ hξ, hzero⟩ hbij
  filter_upwards [hlim.eventually hsign, hlim.eventually hdom,
    (hF.tendsto_implicitFunctionOfProdDomain hinv).eventually
      (eventually_forall_triangle_dist_le hΦ hp hp' hW₀ hξ (half_pos hε)),
    hF.eventually_apply_implicitFunctionOfProdDomain hinv] with s ⟨_, hs⟩ ⟨hsO, r, hrρ, hle⟩ hsε hs0
  obtain ⟨R', hs'⟩ := hco' s hsO
  obtain ⟨w, hw, hsm, heq, hwξ⟩ := exists_triangle_of_zero hp hp' hΦ hs'
    (fun z hz => hsq s hsO z (mem_puncturedTriangle_of_mem_ball hz)) x.2 y.2 v.2 ⟨r, hrρ, hle⟩
    (hs0.trans hzero)
  obtain ⟨hwQ, hwc⟩ := hεQ ((hsε w hw hwξ).trans_lt (half_lt_self hε))
  have hwM : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) k :=
    ⟨hw, (hwc hw).symm.trans hcls, hsm, heq⟩
  exact ⟨w, hwQ, hwM, hs w hwM hwξ (FarFloer.Signs.rep_mem_triangleSections_of_moduli Δ hij hjl hil
    (hL s 0) (hL s 1) (hL s 2) (hH s hsO) hwM hΦ hwξ) (hs0.trans hzero)⟩

end FurtherNotions.UnbrokenTriangles

end
