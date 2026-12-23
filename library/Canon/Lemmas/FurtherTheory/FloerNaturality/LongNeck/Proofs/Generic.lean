/-
Generic families over the triangle with the counts of a given one.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BaseFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelLimit
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable

/-!
# Generic families with the counts of a given one

A family over the triangle that is regular for triangles of index zero is the limit of generic
families with the same paths at the vertices.  They have as many rigid triangles of each
multiplicity up to a bound.

## Main results

* `FloerAnalysis.HoldsForGenericTriangleFamily.exists_seq_tendsto`: the families.
* `FloerAnalysis.HoldsForGenericTriangleFamily.exists_isTriangleFamilyLimit`: they have a limit.
* `FloerAnalysis.MultiAnalyticData.exists_generic_triangleLevelCount_eq`: the counts.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open FurtherTheory.FloerNaturality

/-- **Generic families tend to every family** with the same paths at the vertices. -/
theorem HoldsForGenericTriangleFamily.exists_seq_tendsto {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    [CompactSpace (SymmetricProductSpace S d)] {a b c : Fin d → Set S} {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {Q : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    (hQ : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q) {R : ℝ} (hR : 1 ≤ R)
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK₀ : IsTriangleFamily a b c B V g Jab Jbc Jac R K₀) :
    ∃ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ n, IsTriangleFamily a b c B V g Jab Jbc Jac R (K n) ∧ Q (K n)) ∧
        Tendsto K atTop (𝓝 K₀) := by
  obtain ⟨-, G, -, hG, hGQ⟩ := hQ R hR
  have := FamilySpace.firstCountableTopology_smoothFamilies (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d) (A := fun _ _ => univ)
  let f : {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac R K} →
      FamilySpace.smoothFamilies (X := SymmetricProductSpace S d) (Fin d → ℂ) fun _ _ => univ :=
    fun K => ⟨K.1, contDiffOn_coefficients_family K.2.1, fun _ _ _ => mem_univ _⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have := (Topology.IsInducing.of_comp hf continuous_subtype_val
    Topology.IsInducing.subtypeVal).firstCountableTopology
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hG ⟨K₀, hK₀⟩)
  exact ⟨fun n => (u n).1, fun n => ⟨(u n).2, hGQ _ (hu n)⟩,
    (continuous_subtype_val.tendsto _).comp hlim⟩

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Generic families with the paths `J₀` have every family with these paths as a limit. -/
theorem HoldsForGenericTriangleFamily.exists_isTriangleFamilyLimit (hil : i ≠ l)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {Q : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) Q)
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
    {R : ℝ} (hR : 1 ≤ R)
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀) :
    ∃ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
      (∀ n, Q (K n)) ∧ IsTriangleFamilyLimit (T := fun _ => D.Surface)
        (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
        Δ.nearDiagonal Δ.metric R atTop (fun _ => (0 : ℝ)) (fun _ => J₀) K 0 J₀ K₀ := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hF := (Δ.pairData i l hil).isTrivialisedFamily_refl
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  obtain ⟨K, hK, hlim⟩ := hQ.exists_seq_tendsto hR hK₀
  have hpath := fun k => (isNearlySymmetricThrough_base_iff hF hσ).2 (hJ₀ k)
  exact ⟨K, fun n => (hK n).2, {
    base_path := hpath
    base_family := isTriangleFamilyThrough_base hF hσ hK₀
    path := Eventually.of_forall fun _ => hpath
    family := Eventually.of_forall fun n => isTriangleFamilyThrough_base hF hσ (hK n).1
    tendsto_param := tendsto_const_nhds
    tendsto_path := fun _ => tendsto_const_nhds
    tendsto_family := hlim }⟩

/-- **Generic families with the counts of a given one.**  On a diagram with one basepoint let
non-constant discs of the paths `J₀` have positive index on the sets `A`, `B`, `C` of generators,
let the triangles of the family `K₀` with corners in these sets and multiplicities at most `M` have
non-negative index and be regular when it is zero, and let `M` bound the classes of index zero that
are nowhere negative and have a multiplicity in `Λ` at `q`.  Then generic families with the paths
`J₀` near `K₀` have as many rigid triangles of each multiplicity in `Λ`. -/
theorem MultiAnalyticData.exists_generic_triangleLevelCount_eq [Subsingleton (Fin D.k)]
    (m₀ : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
    {R : ℝ} (hR : 1 ≤ R)
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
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
    {q : D.Surface} {Λ : Set ℤ}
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
  obtain ⟨K, hK, H⟩ := hQ.exists_isTriangleFamilyLimit hil hJ₀ hR hK₀
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  obtain ⟨n, hn⟩ := (H.eventually_triangleLevelCount_eq
    (Δ.pairData i l hil).isTrivialisedFamily_refl hσ (empty_subset _) hij hjl hil hp hp' m₀
    hA hB hC h0 hM).exists
  exact ⟨K n, hK n, hn⟩

end FloerAnalysis
