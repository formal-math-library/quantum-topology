/-
The numbers of rigid triangles of each multiplicity are those of nearby complex structures.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BaseFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.GenericNear
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelCount
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelLimit
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.GenericAssembly

/-!
# Triangle counts for nearby complex structures

On a diagram with one basepoint let a family over the triangle be given whose rigid triangles are
regular.  For complex structures of the surface and paths at the vertices near those of the family
there are generic families with as many rigid triangles of each multiplicity at the basepoint.

## Main results

* `exists_nhds_forall_triangleLevelCount_eq`: the counts.
* `exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily`: for a regular family.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function Metric FloerAnalysis HeegaardFloer HeegaardFloer.ModuliTransport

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
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W)
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} (hσ : ∀ x, h a₀ x = σ x)
  (hWV : W ⊆ Δ.nearDiagonal) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) {R : ℝ} (hR : 1 ≤ R)
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include hσ hij hjl hil hp hp' hk hR in
/-- **Triangle counts for nearby complex structures.**  Let non-constant discs of the paths `J₀`
have positive index on the sets `A`, `B`, `C` of generators, and let the triangles of the family
`K₀` with corners in these sets and multiplicities at most `M` have non-negative index and be
regular when it is zero.  Let `M` bound the classes of index zero through the corners in `B'` that
are nowhere negative and have a multiplicity in `Λ` at the point `q`.  Then for all parameters and
paths near those of `K₀` there are generic families with as many rigid triangles of each
multiplicity in `Λ` through these corners. -/
theorem exists_nhds_forall_triangleLevelCount_eq
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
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
    {q : D.Surface} (hq : q ∉ ⋃ c, familySet D.curve c) {Λ : Set ℤ}
    {B' : Set (D.Generator j l)} (hM : ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    (hB' : B' ⊆ B := by exact subset_rfl) :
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
          ∃ K, Q K ∧ ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ n ∈ Λ,
            triangleLevelCount (range ∘ (diagramAt hF ha).curve i)
                (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l) (h a q) K
                (Φ a x.1) (Φ a y.1) (Φ a v.1) n =
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
                x.1 y.1 v.1 n := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨O, hO, O', hO', h⟩ := exists_nhds_forall_generic hF hWV i j l hR
    (fun k => (isNearlySymmetricThrough_base_iff hF hσ).2 (hJ₀ k))
    (isTriangleFamilyThrough_base hF hσ hK₀)
    (Z := fun K => ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ n ∈ Λ,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          x.1 y.1 v.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          x.1 y.1 v.1 n) fun hlim => hlim.eventually_triangleLevelCount_eq hF hσ hWV hij hjl hil
      hp hp' ⟨0, by omega⟩ hA hB hC h0 hM hB'
  refine ⟨O ∩ ball a₀ r, inter_mem hO (ball_mem_nhds a₀ hr), O', hO',
    fun a haO ha J hJ hJO Q hQ => ?_⟩
  obtain ⟨K, hQK, hK⟩ := h a haO.1 ha J hJ hJO Q hQ
  refine ⟨K, hQK, fun x hx y hy v hv n hn => Eq.trans ?_ (hK x hx y hy v hv n hn)⟩
  exact (congrArg (fun L => triangleLevelCount _ _ _ _ L _ _ _ n)
    (pullbackFamily_symm_pullbackFamily (Φ a) K).symm).trans (triangleLevelCount_comp hF hWV hrU
      haO.2 (K := pullbackFamily (Φ a) K) hk hij hjl hil hq n)

include hσ hij hjl hil hp hp' hk in
/-- **Triangle counts near a regular family.** -/
theorem exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily
    {L : Fin N → Fin N → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    (hL₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L i j))
    (hL₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L j l))
    (hL₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L i l))
    (hK₀ : Δ.IsRegularFamily p L i j l K₀)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (L i j) A) (hB : HasPositiveIndexOn D (L j l) B)
    (hC : HasPositiveIndexOn D (L i l) C) {M : ℕ} {q : D.Surface}
    (hq : q ∉ ⋃ c, familySet D.curve c) {Λ : Set ℤ}
    {B' : Set (D.Generator j l)} (hM : ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    (hB' : B' ⊆ B := by exact subset_rfl) :
    ∃ O ∈ 𝓝 a₀, ∃ O₀ ∈ 𝓝 (L i j), ∃ O₁ ∈ 𝓝 (L j l), ∃ O₂ ∈ 𝓝 (L i l),
      ∀ a ∈ O, ∀ (ha : a ∈ U) (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace (T a) D.d)),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF ha hWV).nearDiagonal
          (dataAt hF ha hWV).metric Jab →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF ha hWV).nearDiagonal
          (dataAt hF ha hWV).metric Jbc →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk (dataAt hF ha hWV).nearDiagonal
          (dataAt hF ha hWV).metric Jac →
        pullbackPath (Φ a) Jab ∈ O₀ → pullbackPath (Φ a) Jbc ∈ O₁ → pullbackPath (Φ a) Jac ∈ O₂ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (diagramAt hF ha).curve i)
            (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l)
            (dataAt hF ha hWV).marked (dataAt hF ha hWV).nearDiagonal (dataAt hF ha hWV).metric
            Jab Jbc Jac Q →
          ∃ K, Q K ∧ ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ n ∈ Λ,
            triangleLevelCount (range ∘ (diagramAt hF ha).curve i)
                (range ∘ (diagramAt hF ha).curve j) (range ∘ (diagramAt hF ha).curve l) (h a q) K
                (Φ a x.1) (Φ a y.1) (Φ a v.1) n =
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
                x.1 y.1 v.1 n := by
  obtain ⟨hreg, R, hR, hfam⟩ := hK₀
  obtain ⟨O, hO, O', hO', h⟩ := exists_nhds_forall_triangleLevelCount_eq hF hσ hWV hij hjl hil hp
    hp' hk hR (J₀ := ![L i j, L j l, L i l]) (by simp [Fin.forall_fin_succ, hL₀, hL₁, hL₂]) hfam hA
    hB hC (fun x _ y _ v _ ψ _ u hu μ hμ => ⟨Δ.index_nonneg_of_mem (J := ⟨K₀, hfam⟩) hij hjl hil hL₀
      hL₁ hL₂ (Δ.hasTriangleFredholmIndex hij hjl hil hL₀ hL₁ hL₂ hp hp' R) hμ hreg hu,
      fun _ => hreg _ _ _ ψ u hu⟩) hq hM hB'
  exact ⟨O, hO, O' 0, hO' 0, O' 1, hO' 1, O' 2, hO' 2, fun a haO ha Jab Jbc Jac h₀ h₁ h₂ h₀' h₁' h₂'
    Q hQ => h a haO ha ![Jab, Jbc, Jac] (by simp [Fin.forall_fin_succ, h₀, h₁, h₂])
      (Fin.forall_fin_succ.2 ⟨h₀', Fin.forall_fin_two.2 ⟨h₁', h₂'⟩⟩) Q hQ⟩

end FurtherTheory.FloerNaturality
