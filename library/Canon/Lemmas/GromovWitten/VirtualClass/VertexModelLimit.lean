/-
The polar maps of a chart depend continuously on its vectors.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GraphCharts
import Canon.Lemmas.GromovWitten.VirtualClass.SphereVertexLimit
import Canon.Lemmas.GromovWitten.VirtualClass.VertexLimit

/-!
# Limits of the polar maps of a chart

When the vectors of the chart at a vertex converge, the polar maps that belong to them converge,
with their roots.

## Main definitions

* `GromovWitten.VertexModel.IsContinuous`

## Main results

* `GromovWitten.FixedMaps.isContinuous_vertexModel`: this holds at every vertex of a graph.
-/

open Set Filter Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

universe u

namespace GromovWitten

/-- Limits do not depend on the labels of the poles. -/
theorem PolarMap.IsLimit.of_relabel {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ}
    {σ : Fin n ≃ Fin n'} (hμ : ∀ i, μ' (σ i) = μ i) {α : Type*} {l : Filter α} {R : ℝ}
    {P₀ : PolarMap μ} {D₀ : Fin n → ℂ → P₀.curve.carrier} {P : α → PolarMap μ}
    {D : ∀ a, Fin n → ℂ → (P a).curve.carrier}
    (h : (P₀.relabel hμ).IsLimit l R (fun i => D₀ (σ.symm i)) (fun a => (P a).relabel hμ)
      fun a i => D a (σ.symm i)) : P₀.IsLimit l R D₀ P D := by
  obtain ⟨z, hz, hr⟩ := h
  refine ⟨z, hz, hr.mono fun r hr ε hε => (hr ε hε).mono fun a ⟨h, h1, h2⟩ => ⟨h, h1, ?_⟩⟩
  intro i u hu
  have := h2 (σ i) u (by rwa [hμ])
  simp only [σ.symm_apply_apply] at this
  exact this

namespace VertexModel

variable {g n m r N k : ℕ}

/-- The polar maps, with their roots, **depend continuously** on the vectors of the chart. -/
def IsContinuous {μ : Fin k → ℕ} (X : VertexModel g n m r μ) : Prop :=
  ∀ ⦃α : Type u⦄ ⦃l : Filter α⦄ ⦃x₀ : X.bundle.Total⦄ ⦃x : α → X.bundle.Total⦄, Tendsto x l (𝓝 x₀) →
    ∀ ⦃P₀ : PolarMap μ⦄ ⦃D₀ : Fin k → ℂ → P₀.curve.carrier⦄ ⦃P : α → PolarMap μ⦄
      ⦃D : ∀ a, Fin k → ℂ → (P a).curve.carrier⦄ ⦃R' R : ℝ⦄, 1 ≤ R' → R' < R → P₀.IsRoots R D₀ →
        (∀ a, (P a).IsRoots R (D a)) → X.IsMap x₀ P₀ (fun i => curveDeriv (D₀ i) 0 1) →
          (∀ a, X.IsMap (x a) (P a) fun i => curveDeriv (D a i) 0 1) → P₀.IsLimit l R' D₀ P D

theorem IsContinuous.reindex {k' : ℕ} {μ : Fin k → ℕ} {μ' : Fin k' → ℕ} {X : VertexModel g n m r μ}
    (h : IsContinuous.{u} X) (σ : Fin k' ≃ Fin k) (hμ : ∀ i, μ (σ i) = μ' i) :
    IsContinuous.{u} (X.reindex σ hμ) := by
  intro α l x₀ x hx P₀ D₀ P D R' R h1 h2 hD₀ hD h₀ ha
  exact .of_relabel hμ (h hx h1 h2 (hD₀.relabel hμ) (fun a => (hD a).relabel hμ) h₀ ha)

theorem isContinuous_stable {μ κ : Fin n → ℕ}
    {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} (hg : 2 < 2 * g + n)
    (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hm : 0 < m)
    (hk : ∀ i, κ i * μ i = m) (hr : r + 2 = 2 * g + n + ∑ i, μ i) :
    (stable hg hz hN hμ hm hk hr).IsContinuous := by
  intro α l x₀ x hx P₀ D₀ P D R' R h1 h2 hD₀ hD h₀ ha
  obtain ⟨C₀, y₀, f₀, i₀, j₀, rfl, hf₀, hP₀⟩ := h₀
  choose C y f i j hxy hf hP using ha
  obtain rfl := funext hxy
  exact hP₀.isLimit hg hμ hN hz hf₀ hf hP (CurveBundle.Total.continuous_fst.tendsto _ |>.comp hx)
    (((vertexConstant g μ κ m).continuous.tendsto _).comp hx) (one_pos.trans_le h1) h2 hD₀
    (fun _ => rfl) hD fun _ _ => rfl

theorem isContinuous_cover {μ : Fin 1 → ℕ} {κ : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : κ * μ 0 = m) (hr : r = μ 0 - 1) : (cover hg hn hm hk hr).IsContinuous := by
  intro α l x₀ x hx P₀ D₀ P D R' R h1 h2 hD₀ hD ⟨j₀, h₀⟩ ha
  choose j ha using ha
  have hc : ∀ k, Continuous fun y => (centredPolynomial (μ 0) y).coeff k := fun k => by
    simp only [coeff_centredPolynomial]
    split_ifs <;> fun_prop
  exact h₀.isLimit h1 h2 hD₀ hD ha (natDegree_centredPolynomial _)
    (fun _ => natDegree_centredPolynomial _) fun k => ((hc k).tendsto _).comp
      (((VertexChart.trivialCoord (w := fun j : Fin (μ 0 - 1) => κ * (μ 0 - j))).continuous.tendsto
        x₀).comp hx)

theorem isContinuous_node {μ : Fin 2 → ℕ} {κ κ' : ℕ} (hg : g = 0) (hn : n = 3) (hm : 0 < m)
    (hk : κ * μ 0 = m) (hk' : κ' * μ 1 = m) (hr : r = μ 0 + μ 1) :
    (node hg hn hm hk hk' hr).IsContinuous := by
  intro α l x₀ x hx P₀ D₀ P D R' R h1 h2 hD₀ hD ⟨j₀, h₀⟩ ha
  choose j ha using ha
  have hx' := ((VertexChart.trivialCoord
    (w := VertexChart.nodeWeight m (μ 0) (μ 1) κ κ')).continuous.tendsto x₀).comp hx
  have hc : ∀ d k, Continuous fun y => (polarPolynomial d y).coeff k := fun d k => by
    simp only [coeff_polarPolynomial]
    split_ifs <;> fun_prop
  exact h₀.isLimit h1 h2 hD₀ hD ha (natDegree_polarPolynomial _)
    (fun _ => natDegree_polarPolynomial _) (natDegree_polarPolynomial _)
    (fun _ => natDegree_polarPolynomial _)
    (fun k => ((hc _ k).tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hx' _))
    (fun k => ((hc _ k).tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.1 hx' _))
    (tendsto_pi_nhds.1 hx' _) (tendsto_pi_nhds.1 hx' _)

end VertexModel

namespace FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {v : Fin a ⊕ Fin b} {m : ℕ}

/-- **The polar maps at the vertices of a graph** depend continuously on the vectors. -/
theorem isContinuous_vertexModel (hd : 0 < d) (hm : 0 < m) (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)
    {z : ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v), Fin _ → C.carrier → ℂ}
    (hz : IsMarkCoordinates (m + 1) z) :
    VertexModel.IsContinuous.{u} (vertexModel hd hm hΓ hz) := by
  by_cases h : IsPoint Γ ![] v
  · by_cases h1 : (slots Γ ![] v).length = 1
    · obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_one hd hm hΓ hz h h1
      rw [h]
      exact (VertexModel.isContinuous_cover hg hn hm _ hr).reindex _ _
    · have h2 : (slots Γ ![] v).length = 2 := by
        have := length_slots_pos (Γ := Γ) (v := v) hd
        rw [IsPoint] at h
        omega
      obtain ⟨hg, hn, hr, h⟩ := vertexModel_of_length_eq_two hd hm hΓ hz h h2
      rw [h]
      exact (VertexModel.isContinuous_node hg hn hm _ _ hr).reindex _ _
  · obtain ⟨hg, hN, hr, hn, h⟩ := vertexModel_of_not_isPoint hd hm hΓ hz h
    rw [h]
    exact (VertexModel.isContinuous_stable hg hz hN _ hm _ hr).reindex _ _

end FixedMaps

end GromovWitten
