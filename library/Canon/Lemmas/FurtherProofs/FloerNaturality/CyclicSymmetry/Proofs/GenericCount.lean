/-
Near a family over the triangle there are generic ones with as many rigid triangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.GenericNear
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelLimit
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant

/-!
# Generic families with the rigid triangles of a given one

On a diagram with one basepoint let a family over the triangle have no triangles of negative index,
and only regular ones of index zero, among those of multiplicities at most `M`.  Then these are
finitely many in each class, and every generic property holds for a family with the same paths that
has as many rigid triangles of each multiplicity, when `M` bounds the classes that count.

## Main results

* `FurtherProofs.FloerNaturality.finite_triangleModuli_of_le`: finitely many triangles.
* `FurtherProofs.FloerNaturality.exists_generic_triangleLevelCount_eq`: the generic families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- A nearly symmetric path is so through the identity. -/
theorem isNearlySymmetricThrough_refl
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J) :
    IsNearlySymmetricThrough (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric J where
  isAlmostComplexPath := hJ.1
  eq_pullback s hs x hx := by
    rw [pullbackPath_refl]
    exact ContinuousLinearMap.ext (hJ.2.1 s hs x hx)
  tames := hJ.2.2

/-- A family over the triangle is one through the identity. -/
theorem isTriangleFamilyThrough_refl
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTriangleFamilyThrough (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K where
  contMDiffOn := hK.1
  isNearlySymmetricThrough z hz := isNearlySymmetricThrough_refl Δ (hK.2.1 z hz).1.2
  incoming := hK.2.2.1
  corner := hK.2.2.2.1
  outgoing := hK.2.2.2.2

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
  (hC : HasPositiveIndexOn D (J₀ 2) C) {R : ℝ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀) {M : ℕ}
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
include hij hjl hil hJ₀ m₀ hp hp' hA hB hC hK₀ h0

/-- **Finitely many triangles** in each class of index zero. -/
theorem finite_triangleModuli_of_le {x : D.Generator i j} (hx : x ∈ A) {y : D.Generator j l}
    (hy : y ∈ B) {v : D.Generator i l} (hv : v ∈ C) {ψ : D.TriClass x y v}
    (hψ : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0) :
    (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Finite := by
  have hlim : IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric R (pure ()) (fun _ => 0)
      (fun _ => J₀) (fun _ => K₀) 0 J₀ K₀ :=
    { base_path := fun k => isNearlySymmetricThrough_refl Δ (hJ₀ k)
      base_family := isTriangleFamilyThrough_refl Δ hK₀
      path := Eventually.of_forall fun _ k => isNearlySymmetricThrough_refl Δ (hJ₀ k)
      family := Eventually.of_forall fun _ => isTriangleFamilyThrough_refl Δ hK₀
      tendsto_param := tendsto_const_nhds
      tendsto_path := fun _ => tendsto_const_nhds
      tendsto_family := tendsto_const_nhds }
  exact (eventually_pure.1 (hlim.eventually_ncard_eq_of_le (T := fun _ : ℝ => D.Surface)
    (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
    ((Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl)
    (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil hp hp' m₀
    hA hB hC h0) x hx y hy v hv ψ hψ hμ).1

/-- **Generic families with the rigid triangles of a given one.** -/
theorem exists_generic_triangleLevelCount_eq (hR : 1 ≤ R) {q : D.Surface} {Λ : Set ℤ}
    (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {Q : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) Q) :
    ∃ K, Q K ∧ ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ n ∈ Λ,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          x.1 y.1 v.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          x.1 y.1 v.1 n := by
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  obtain ⟨O, hO, O', hO', h⟩ := exists_nhds_forall_generic hF (empty_subset _) i j l hR
    (fun k => isNearlySymmetricThrough_refl Δ (hJ₀ k)) (isTriangleFamilyThrough_refl Δ hK₀)
    (Z := fun K => ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ n ∈ Λ,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          x.1 y.1 v.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          x.1 y.1 v.1 n)
    fun hlim => hlim.eventually_triangleLevelCount_eq (T := fun _ : ℝ => D.Surface)
      (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil hp hp' m₀
      hA hB hC h0 hM
  have hmem : ∀ k, pullbackPath (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) (J₀ k) ∈ O' k := fun k => by
    rw [pullbackPath_refl]
    exact mem_of_mem_nhds (hO' k)
  have hV : (dataAt hF (mem_univ 0) (empty_subset _)).nearDiagonal = Δ.nearDiagonal := image_id _
  have hB' : (dataAt hF (mem_univ 0) (empty_subset _)).marked = Δ.marked := image_id _
  obtain ⟨K, hK, hcount⟩ := h 0 (mem_of_mem_nhds hO) (mem_univ _) J₀
    (fun k => by rw [hV]; exact hJ₀ k) hmem Q (by rw [hV, hB']; exact hQ)
  have hpull : pullbackFamily (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) K = K :=
    funext fun z => congrFun (pullbackPath_refl fun _ => K z) 0
  rw [hpull] at hcount
  exact ⟨K, hK, hcount⟩

end FurtherProofs.FloerNaturality
