/-
Rigid triangles of bounded multiplicities are as many for nearby surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.Compactness
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.TriangleCount

/-!
# The count of rigid triangles of bounded multiplicities

Let families over the triangle for nearby surfaces have a limit.  With one basepoint, where discs of
the limit paths have positive index and the triangles of the limit with multiplicities at most `M`
at the marked points have non-negative index and are regular when it is zero, the families have
eventually as many rigid triangles as the limit, in every class of multiplicities at most `M`.

## Main results

* `FurtherTheory.FloerNaturality.IsTriangleFamilyLimit.eventually_ncard_eq_of_le`: the count.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}
  {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The count of rigid triangles of bounded multiplicities.**  Let non-constant discs of the limit
paths have positive index on the sets `A`, `B`, `C` of generators, and let triangles of the limit
with corners in these sets and multiplicities at most `M` have non-negative index and be regular
when it is zero.  Then eventually each class of index zero with such corners and multiplicities has
finitely many triangles, as many as at the limit. -/
theorem IsTriangleFamilyLimit.eventually_ncard_eq_of_le [𝔩.IsCountablyGenerated]
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
    (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hσ : ∀ x, h a₀ x = σ x)
    (hWV : W ⊆ Δ.nearDiagonal) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
    (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ}
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)) :
    ∀ᶠ n in 𝔩, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).ncard := by
  have key : ∀ (x : A) (y : B) (v : C), ∀ᶠ n in 𝔩, ∀ ψ ∈ {ψ : D.TriClass x.1 y.1 v.1 |
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0},
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ).Finite ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ).ncard =
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).ncard := fun x y v => by
    refine hlim.eventually_ncard_eq hF hσ hWV hij hjl hil hp hp' (fun ψ hψ => hψ.2)
      (fun ψ hψ u hu => (h0 x x.2 y y.2 v v.2 ψ hψ.1 u hu 0 hψ.2).2 rfl) fun o c u ho hc => ?_
    obtain ⟨φ, hφ, c₀, hev, w, hw, ht⟩ := hlim.exists_subseq_tendsto_triangle hF hσ hWV hij hjl hil
      m₀ hA hB hC (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => (h0 x hx y hy v hv ψ hle u hu μ hμ).1)
      x.2 y.2 v.2 (fun n => (hc n).1.1) ho (fun n => (hc n).2) fun n => ⟨0, le_rfl, (hc n).1.2⟩
    obtain ⟨n, rfl⟩ := hev.exists
    exact ⟨φ, hφ, _, (hc (φ n)).1, w, hw, ht⟩
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 (key x y)]
    with n hn x hx y hy v hv ψ hψ hψ0
  exact hn ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ψ ⟨hψ, hψ0⟩

end FurtherTheory.FloerNaturality
