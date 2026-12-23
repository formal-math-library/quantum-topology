/-
Finitely many rigid triangles of a regular family have bounded multiplicities.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BaseFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelLimit
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant

/-!
# Finitely many rigid triangles

On a diagram with one basepoint let non-constant discs of three paths have positive index, and let a
family over the triangle with these paths at its vertices have no triangles of negative index and
only regular ones of index zero, among those with multiplicities at most `M` at the marked points.
Then finitely many of these triangles have index zero: a sequence of them has a subsequence in one
class, and each class has finitely many.

## Main results

* `FurtherProofs.FloerNaturality.finite_rigidTriangles_of_le`: the finiteness.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}

/-- **Finitely many rigid triangles** of a regular family have multiplicities at most `M` at the
marked points. -/
theorem finite_rigidTriangles_of_le [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
    {R : ℝ} {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
    (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ}
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
    {x : D.Generator i j} (hx : x ∈ A) {y : D.Generator j l} (hy : y ∈ B) {v : D.Generator i l}
    (hv : v ∈ C) :
    {u | ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ}.Finite := by
  have hF := (Δ.pairData i l hil).isTrivialisedFamily_refl
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  have hpath := fun k => (isNearlySymmetricThrough_base_iff hF hσ).2 (hJ₀ k)
  have hfam := isTriangleFamilyThrough_base hF hσ hK₀
  have H : IsTriangleFamilyLimit (T := fun _ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.nearDiagonal Δ.metric R atTop (fun _ : ℕ => (0 : ℝ)) (fun _ => J₀) (fun _ => K₀) 0 J₀ K₀ := {
    base_path := hpath
    base_family := hfam
    path := Eventually.of_forall fun _ => hpath
    family := Eventually.of_forall fun _ => hfam
    tendsto_param := tendsto_const_nhds
    tendsto_path := fun _ => tendsto_const_nhds
    tendsto_family := tendsto_const_nhds }
  -- finitely many classes
  let Ψ : Set (D.TriClass x y v) := {ψ |
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Nonempty}
  have hΨ : Ψ.Finite := by
    by_contra hinf
    let ψ := Set.Infinite.natEmbedding Ψ hinf
    choose u hu using fun n => (ψ n).2.2.2
    obtain ⟨φ, hφ, c, hc, -⟩ := H.exists_subseq_tendsto_triangle hF hσ (empty_subset _) hij hjl hil
      m₀ hA hB hC (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => (h0 x hx y hy v hv ψ hle u hu μ hμ).1)
      hx hy hv (fun n => (ψ n).2.2.1) (o := id) tendsto_id hu fun n => ⟨0, le_rfl, (ψ n).2.1⟩
    obtain ⟨n, hn⟩ := eventually_atTop.1 hc
    exact (Nat.lt_succ_self n).ne (hφ.injective (ψ.injective (Subtype.ext
      ((hn n le_rfl).trans (hn (n + 1) n.le_succ).symm))))
  obtain ⟨-, hn⟩ := (H.eventually_ncard_eq_of_le hF hσ (empty_subset _) hij hjl hil hp hp' m₀ hA hB
    hC h0).exists
  refine (hΨ.biUnion fun ψ hψ => (hn x hx y hy v hv ψ hψ.2.1 hψ.1).1).subset ?_
  rintro u ⟨ψ, hψ, hM, hu⟩
  exact mem_biUnion (show ψ ∈ Ψ from ⟨hψ, hM, u, hu⟩) hu

end FurtherProofs.FloerNaturality
