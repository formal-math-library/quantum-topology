/-
Maps which are isometries of Riemannian bifolds near a point.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# Local isometries of bifolds

Near a point a map of manifolds is an isometry of two Riemannian bifolds if it lifts to an isometry
from a chart of the first one to a chart of the second one.  Then it lifts to isometries of any two
charts.

## Main definition

* `InstantonWeb.BifoldMetric.IsIsometryAt`: maps that are isometries of bifolds near a point.

## Main results

* `InstantonWeb.BifoldMetric.IsIsometryAt.exists_lift`: lifts to given charts.
* `InstantonWeb.BifoldMetric.IsIsometryAt.trans`, `InstantonWeb.BifoldMetric.IsIsometryAt.symm`,
  `InstantonWeb.BifoldMetric.IsIsometryAt.eventually`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter

noncomputable section

namespace InstantonWeb

/-- Changes from a chart to itself are orthogonal. -/
theorem BifoldAtlas.transpose_jacobian_mul_self {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {i : A.Index}
    {U : Set (Coord n)} {ψ : Coord n → Coord n} {x : Coord n} (h : A.IsLift i i U ψ) (hx : x ∈ U) :
    (jacobian ψ x)ᵀ * jacobian ψ x = 1 := by
  obtain ⟨s, hs⟩ := GaugeAnalysis.exists_fderiv_eq_signMap h.1 h.2.1 h.2.2.2.1 h.2.2.1 h.2.2.2.2 hx
  have h1 : jacobian ψ x = jacobian (signAct s) x := by
    simp only [jacobian, hs, ← GaugeAnalysis.BifoldCone.coe_signMap,
      ContinuousLinearMap.fderiv]
  rw [h1, GaugeAnalysis.jacobian_signAct, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext k
  rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

namespace BifoldMetric

variable {n : ℕ} {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M'] [TopologicalSpace M''] [ChartedSpace H'' M''] {S : Set M} {S' : Set M'}
  {S'' : Set M''} {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'}
  {A'' : BifoldAtlas n I'' M'' S''}

/-- Near the point `p` the map `h` is an isometry of the Riemannian bifolds: it lifts to an isometry
from a chart of `A` to one of `A'`. -/
def IsIsometryAt (g : BifoldMetric A) (g' : BifoldMetric A') (h : M → M') (p : M) : Prop :=
  ∃ (i : A.Index) (j : A'.Index) (ψ : Coord n → Coord n), ∃ x ∈ A.domain i, A.chart i x = p ∧
    ψ x ∈ A'.domain j ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
      ∀ᶠ y in 𝓝 x, A'.chart j (ψ y) = h (A.chart i y) ∧
        (jacobian ψ y)ᵀ * g'.gram j (ψ y) * jacobian ψ y = g.gram i y

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {g'' : BifoldMetric A''} {h h' : M → M'}
  {p : M}

namespace IsIsometryAt

theorem isIsoAt (hp : g.IsIsometryAt g' h p) : A.IsIsoAt A' h p :=
  let ⟨i, j, ψ, x, h1, h2, h3, h4, h5⟩ := hp
  ⟨i, j, ψ, x, h1, h2, h3, h4, h5.mono fun _ h => h.1⟩

/-- Gram matrices after two changes of coordinates. -/
private theorem pull_comp {φ ψ : Coord n → Coord n} {x : Coord n}
    (hφ : DifferentiableAt ℝ φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x)
    {X Y Z : Matrix (Fin n) (Fin n) ℝ} (h : (jacobian φ (ψ x))ᵀ * X * jacobian φ (ψ x) = Y)
    (h' : (jacobian ψ x)ᵀ * Y * jacobian ψ x = Z) :
    (jacobian (φ ∘ ψ) x)ᵀ * X * jacobian (φ ∘ ψ) x = Z := by
  rw [← h', ← h, GaugeAnalysis.jacobian_comp hφ hψ, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem eventually_contDiffAt {ψ : Coord n → Coord n} {x : Coord n}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hx] with y hy
  exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hy, hΦ⟩).contDiffAt

private theorem eventually_differentiableAt {ψ : Coord n → Coord n} {x : Coord n}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ ψ y :=
  (eventually_contDiffAt h).mono fun _ h => h.differentiableAt (by simp)

/-- Changes of charts lift to isometries. -/
private theorem exists_change (g : BifoldMetric A) {i j : A.Index} {x y : Coord n}
    (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) :
    ∃ ψ : Coord n → Coord n, ψ x = y ∧ IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
      ∀ᶠ r in 𝓝 x, A.chart j (ψ r) = A.chart i r ∧
        (jacobian ψ r)ᵀ * g.gram j (ψ r) * jacobian ψ r = g.gram i r := by
  obtain ⟨ψ, hψx, hψ, hc⟩ := BifoldAtlas.exists_isLocalDiffeomorphAt hx hy e
  refine ⟨ψ, hψx, hψ, hc.and ?_⟩
  have h1 : ∀ᶠ r in 𝓝 x, (r ∈ A.domain i ∧ ψ r ∈ A.domain j) ∧ ContDiffAt ℝ ∞ ψ r ∧
      A.chart j (ψ r) = A.chart i r :=
    (((A.isOpen_domain i).eventually_mem hx).and (hψ.contMDiffAt.continuousAt.eventually
      ((A.isOpen_domain j).mem_nhds (hψx ▸ hy)))).and ((eventually_contDiffAt hψ).and hc)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h1
  filter_upwards [hUo.mem_nhds hxU] with r hr
  exact g.gram_lift i j U ψ ⟨hUo, fun q hq => (hU q hq).1.1, fun q hq => (hU q hq).1.2,
    fun q hq => (hU q hq).2.1.contDiffWithinAt, fun q hq => (hU q hq).2.2⟩ r hr

/-- Isometries lift to any two charts. -/
theorem exists_lift (hp : g.IsIsometryAt g' h p) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hxp : A.chart i x = p) {j : A'.Index} {y : Coord n} (hy : y ∈ A'.domain j)
    (hyp : A'.chart j y = h p) : ∃ ψ : Coord n → Coord n, ψ x = y ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ x ∧
        ∀ᶠ r in 𝓝 x, A'.chart j (ψ r) = h (A.chart i r) ∧
          (jacobian ψ r)ᵀ * g'.gram j (ψ r) * jacobian ψ r = g.gram i r := by
  obtain ⟨k, l, θ, z, hz, hzp, hθz, hθ, he⟩ := hp
  obtain ⟨α, hαx, hα, hαc⟩ := exists_change g hx hz (hxp.trans hzp.symm)
  obtain ⟨β, hβθ, hβ, hβc⟩ := exists_change g' hθz hy
    (he.self_of_nhds.1.trans ((congrArg h hzp).trans hyp.symm))
  subst hαx
  have h1 := hα.comp (g := θ) _ _ hθ
  refine ⟨β ∘ θ ∘ α, hβθ, h1.comp (g := β) _ _ hβ, ?_⟩
  filter_upwards [hαc, hα.contMDiffAt.continuousAt.eventually he,
    h1.contMDiffAt.continuousAt.eventually hβc, eventually_differentiableAt hα,
    hα.contMDiffAt.continuousAt.eventually (eventually_differentiableAt hθ),
    h1.contMDiffAt.continuousAt.eventually (eventually_differentiableAt hβ)]
    with r h2 h3 h4 h5 h6 h7
  exact ⟨h4.1.trans (h3.1.trans (congrArg h h2.1)),
    pull_comp h7 (h6.comp r h5) h4.2 (pull_comp h6 h5 h3.2 h2.2)⟩

variable (g) in
protected theorem refl (p : M) : g.IsIsometryAt g id p := by
  obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
  obtain ⟨ψ, hψx, hψ, hc⟩ := exists_change g hx hx rfl
  exact ⟨i, i, ψ, x, hx, hxp, by rwa [hψx], hψ, hc⟩

theorem congr (hp : g.IsIsometryAt g' h p) (e : h' =ᶠ[𝓝 p] h) : g.IsIsometryAt g' h' p := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  refine ⟨i, j, ψ, x, hx, rfl, hψx, hψ, ?_⟩
  filter_upwards [hc, (BifoldAtlas.continuousAt_chart hx).eventually e] with r h1 h2
  exact ⟨h1.1.trans h2.symm, h1.2⟩

protected theorem trans {k : M' → M''} (hp : g.IsIsometryAt g' h p)
    (hk : g'.IsIsometryAt g'' k (h p)) : g.IsIsometryAt g'' (k ∘ h) p := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  obtain ⟨l, z, hz, hzg⟩ := A''.exists_chart (k (h (A.chart i x)))
  obtain ⟨θ, rfl, hθ, hθc⟩ := hk.exists_lift hψx hc.self_of_nhds.1 hz hzg
  refine ⟨i, l, θ ∘ ψ, x, hx, rfl, hz, hψ.comp (g := θ) _ _ hθ, ?_⟩
  filter_upwards [hc, hψ.contMDiffAt.continuousAt.eventually hθc, eventually_differentiableAt hψ,
    hψ.contMDiffAt.continuousAt.eventually (eventually_differentiableAt hθ)] with r h1 h2 h3 h4
  exact ⟨h2.1.trans (congrArg k h1.1), pull_comp h4 h3 h2.2 h1.2⟩

/-- A left inverse of an isometry is one. -/
protected theorem symm {k : M' → M} (hp : g.IsIsometryAt g' h p) (e : ∀ᶠ q in 𝓝 p, k (h q) = q) :
    g'.IsIsometryAt g k (h p) := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  have hl : hψ.localInverse (ψ x) = x := hψ.localInverse_left_inv hψ.localInverse_mem_target
  have hi := hψ.localInverse_isLocalDiffeomorphAt
  refine ⟨j, i, hψ.localInverse, ψ x, hψx, hc.self_of_nhds.1, by rwa [hl], hi, ?_⟩
  have h1 : Tendsto hψ.localInverse (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, hl] using hψ.localInverse_contMDiffAt.continuousAt
  have h2 : ∀ᶠ r in 𝓝 (ψ x), ψ (hψ.localInverse r) = r := hψ.localInverse_eventuallyEq_right
  filter_upwards [h1.eventually hc, h2.eventually_nhds,
    h1.eventually ((BifoldAtlas.continuousAt_chart hx).eventually e),
    h1.eventually (eventually_differentiableAt hψ), eventually_differentiableAt hi]
    with r h3 h4 h5 h6 h7
  have h8 := h4.self_of_nhds
  refine ⟨by rw [← h5, ← h3.1, h8], ?_⟩
  have h9 : jacobian (ψ ∘ hψ.localInverse) r = 1 := by
    have h10 : ψ ∘ hψ.localInverse =ᶠ[𝓝 r] id := h4
    ext a b
    simp [jacobian, h10.fderiv_eq, Matrix.one_apply]
  rw [← pull_comp h6 h7 h3.2 rfl, h9, h8, Matrix.transpose_one, one_mul, mul_one]

/-- An isometry near a point is one near all points close to it. -/
theorem eventually (hp : g.IsIsometryAt g' h p) : ∀ᶠ q in 𝓝 p, g.IsIsometryAt g' h q := by
  obtain ⟨i, j, ψ, x, hx, rfl, hψx, hψ, hc⟩ := hp
  have h1 : ∀ᶠ r in 𝓝 x, IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ ψ r := by
    obtain ⟨Φ, hΦ, e⟩ := hψ
    filter_upwards [Φ.open_source.mem_nhds hΦ] with r hr using ⟨Φ, hr, e⟩
  refine BifoldAtlas.nhds_le_map hx (mem_map.2 ?_)
  filter_upwards [(A.isOpen_domain i).mem_nhds hx, h1, hc.eventually_nhds,
    hψ.contMDiffAt.continuousAt.eventually ((A'.isOpen_domain j).mem_nhds hψx)] with r h2 h3 h4 h5
  exact ⟨i, j, ψ, r, h2, rfl, h5, h3, h4⟩

end IsIsometryAt

end BifoldMetric

end InstantonWeb
