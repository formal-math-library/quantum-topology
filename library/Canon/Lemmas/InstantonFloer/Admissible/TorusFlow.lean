/-
Spectral flows of extended Hessians on the flat three-torus.
-/
import Canon.Lemmas.GaugeAnalysis.TorusParity
import Canon.Lemmas.SpectralFlow.Parity

/-!
# Spectral flows on the three-torus

On the flat three-torus the extended Hessian of each connection on each bundle is complex linear,
for the complex structure of a constant field.  So all combinations of two of them have even
spectral flow.

## Main result

* `InstantonFloer.Admissible.TorusModel.even_of_isSpectralFlow_span`: the spectral flows.
-/

open Set InstantonWeb
open GaugeAnalysis.TorusParity (axisField pairI_add pairI_smul pairI_pairI isForm_pairI
  extendedHessian_pairI restrictPair_pairI)
open SpectralFlow (IsSpectralFlow eigenspace)

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] V}

/-- An operator whose graph is invariant has invariant eigenspaces. -/
private theorem map_eigenspace_le {G : Submodule ℝ (V × V)} (hG : G ≤ G.comap (J.prodMap J))
    (μ : ℝ) :
    (eigenspace G.toLinearPMap μ).map J ≤ eigenspace G.toLinearPMap μ := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hx, h⟩ := SpectralFlow.mem_eigenspace.1 hv
  have hJ : J v ∈ G.toLinearPMap.domain :=
    let ⟨_, hp, e⟩ := hx
    ⟨_, hG hp, congrArg J e⟩
  refine SpectralFlow.mem_eigenspace.2 ⟨hJ, ?_⟩
  by_cases hg : ∀ p ∈ G, p.1 = 0 → p.2 = 0
  · have h1 := hg _ (G.sub_mem (G.mem_graph_toLinearPMap hg ⟨J v, hJ⟩)
      (hG (G.mem_graph_toLinearPMap hg ⟨v, hx⟩))) (sub_self _)
    rw [← map_smul, ← h]
    exact sub_eq_zero.1 h1
  · have h0 (x : G.toLinearPMap.domain) : G.toLinearPMap x = 0 :=
      LinearMap.congr_fun (dif_neg hg) x
    rw [h0, ← map_smul, ← h, h0, map_zero]

/-- Operators which commute with a complex structure have even spectral flow. -/
private theorem even_of_commute (hJ : ∀ v, J (J v) = -v) {G : ℝ → Submodule ℝ (V × V)}
    (hG : ∀ t, G t ≤ (G t).comap (J.prodMap J)) {s t : ℝ} {n : ℤ}
    (h : IsSpectralFlow (fun t => (G t).toLinearPMap) s t n) : Even n := by
  refine SpectralFlow.IsPartitionCount.even_of_map_le J (fun v => by rw [hJ, hJ, neg_neg])
    (fun t => map_eigenspace_le (hG t)) (fun t t' μ v hv => ?_) h
  have h1 : J (J v) - v = 0 := hv.2
  have h2 : (2 : ℝ) • v = 0 := by rw [← neg_eq_zero, ← h1, hJ, two_smul, neg_add, sub_eq_add_neg]
  exact ((smul_eq_zero.1 h2).resolve_left two_ne_zero) ▸ zero_mem _

end

/-- The complex structure on pairs of a section and a 1-form. -/
def turnPair : FramePair atlas →ₗ[ℝ] FramePair atlas where
  toFun := axisField.pairI
  map_add' := pairI_add
  map_smul' := pairI_smul

variable {w : Set Torus} {P : BifoldBundle atlas} (L : SpinLift P (univ \ (∅ ∪ w)))

/-- **Spectral flows between connections** of the flat torus are even, for the operators with the
values `r t • (K u - δ • u) + q t • K' u` at `u`. -/
theorem even_of_isSpectralFlow_span {θ α : FrameOneForm atlas} {δ s t : ℝ} {r q : ℝ → ℝ} {n : ℤ}
    (h : IsSpectralFlow (fun t => (Submodule.span ℝ {p : FramePair atlas × FramePair atlas |
      P.IsZeroForm p.1.1 ∧ P.IsOneForm p.1.2 ∧ p.2 = restrictPair
        (r t • (extendedHessian metric ([] : Perturbation atlas univ w) L θ p.1 - δ • p.1) +
          q t • extendedHessian metric ([] : Perturbation atlas univ w) L α p.1)}).toLinearPMap)
      s t n) : Even n := by
  refine even_of_commute (J := turnPair) pairI_pairI (fun t => Submodule.span_le.2 ?_) h
  rintro ⟨u, v⟩ ⟨h0, h1, h2⟩
  obtain ⟨h3, h4⟩ := isForm_pairI (P := P) (u := u) ⟨h0, h1⟩
  refine Submodule.subset_span ⟨h3, h4, (congrArg turnPair h2).trans
    ((restrictPair_pairI _).symm.trans (congrArg restrictPair ?_))⟩
  show turnPair _ = _
  rw [map_add, map_smul, map_smul, map_sub, map_smul]
  exact congrArg₂ (fun a b => r t • (a - δ • turnPair u) + q t • b)
    (extendedHessian_pairI L θ u).symm (extendedHessian_pairI L α u).symm

end InstantonFloer.Admissible.TorusModel
