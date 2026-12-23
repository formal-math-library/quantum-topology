/-
Generic families over the triangle with a property that holds near a given family.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Generic

/-!
# Generic families with a property that holds near a given one

Let a property of families over the triangle hold eventually along every sequence that tends to a
given family, with the parameters and the paths at the vertices.  Then for all parameters and paths
near those of the family, there are generic families with the property.

## Main results

* `exists_nhds_forall_generic`: the neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport
open SymmetricProductSpace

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
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)

/-- **Generic families near a given one.**  A property that holds eventually along every sequence
of families that tends to `K₀`, with parameters and paths, holds for generic families at all
parameters and paths of some neighbourhoods. -/
theorem exists_nhds_forall_generic (hWV : W ⊆ Δ.nearDiagonal) (i j l : Fin N) {R : ℝ}
    (hR : 1 ≤ R)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : ∀ k, IsNearlySymmetricThrough (Φ a₀) Δ.nearDiagonal Δ.metric (J₀ k))
    (hK₀ : IsTriangleFamilyThrough (Φ a₀) Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
    {Z : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hZ : ∀ {τ : ℕ → P} {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)}
      {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R atTop τ J K a₀ J₀ K₀ →
        ∀ᶠ n in atTop, Z (K n)) :
    ∃ O ∈ 𝓝 a₀, ∃ O' : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)), (∀ k, O' k ∈ 𝓝 (J₀ k)) ∧
      ∀ a ∈ O, ∀ (ha : a ∈ U) (J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace (T a) D.d)),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF ha hWV).nearDiagonal
          (dataAt hF ha hWV).metric (J k)) →
        (∀ k, pullbackPath (Φ a) (J k) ∈ O' k) →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (diagramAt hF ha).curve i)
            (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
            (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric
            (J 0) (J 1) (J 2) Q →
          ∃ K, Q K ∧ Z (pullbackFamily (Φ a) K) := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set A := PathSpace.smoothPaths (X := SymmetricProductSpace D.Surface D.d) (Fin D.d → ℂ)
    fun _ _ => univ
  have := PathSpace.firstCountableTopology_smoothPaths (E := Fin D.d → ℂ)
    (X := SymmetricProductSpace D.Surface D.d) (A := fun _ _ => univ)
  have hA : ∀ {a : P} {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)},
      IsNearlySymmetricThrough (Φ a) Δ.nearDiagonal Δ.metric J → J ∈ A := fun h =>
    ⟨PathCoefficients.contDiffOn_coefficients h.isAlmostComplexPath.2, fun _ _ _ => mem_univ _⟩
  let E : Set (P × (Fin 3 → A)) := {q | ∀ ha : q.1 ∈ U,
    (∀ k, IsNearlySymmetricThrough (Φ q.1) Δ.nearDiagonal Δ.metric (q.2 k).1) →
    ∀ Q, HoldsForGenericTriangleFamily (range ∘ (diagramAt hF ha).curve i)
        (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
        (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric
        (pullbackPath (Φ q.1).symm (q.2 0).1) (pullbackPath (Φ q.1).symm (q.2 1).1)
        (pullbackPath (Φ q.1).symm (q.2 2).1) Q →
      ∃ K, Q K ∧ Z (pullbackFamily (Φ q.1) K)}
  have hE : E ∈ 𝓝 ((a₀, fun k => ⟨J₀ k, hA (hJ₀ k)⟩) : P × (Fin 3 → A)) := by
    by_contra hno
    have hcl : ((a₀, fun k => ⟨J₀ k, hA (hJ₀ k)⟩) : P × (Fin 3 → A)) ∈ closure Eᶜ := by
      rwa [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
    obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_forall, exists_prop, not_exists, not_and] at hq
    choose hU hsym Q hQ hbad using hq
    obtain ⟨hτ, hJ⟩ := Prod.tendsto_iff _ _ |>.1 hlim
    obtain ⟨K, hK, hev⟩ := exists_generic_isTriangleFamilyLimit hF hWV i j l hR hJ₀ hK₀ hU hτ hsym
      (fun k => (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.1 hJ k)) hQ
    obtain ⟨n, hn, hZn⟩ := (hev.and (hZ hK)).exists
    exact hbad n _ hn ((congrArg Z
      (pullbackFamily_symm_pullbackFamily (Φ (q n).1).symm (K n))).mpr hZn)
  obtain ⟨O, hO, V, hV, hOV⟩ := mem_nhds_prod_iff.1 hE
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, htV⟩ := hV
  choose O' hO' hOt using fun k => mem_nhds_induced _ _ _ |>.1 (ht k)
  refine ⟨O, hO, O', hO', fun a haO ha J hJ hJO Q hQ => ?_⟩
  have hthrough := fun k => (isNearlySymmetricThrough_iff hF ha hWV
    (intertwines_pullbackPath (Φ a) (J k))).2 (hJ k)
  have hmem : ((a, fun k => ⟨pullbackPath (Φ a) (J k), hA (hthrough k)⟩) : P × (Fin 3 → A)) ∈ E :=
    hOV ⟨haO, htV fun k _ => hOt k (hJO k)⟩
  refine hmem ha hthrough Q ?_
  simpa only [pullbackPath_symm_pullbackPath] using hQ

end FurtherTheory.FloerNaturality
