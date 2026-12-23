/-
The weight operator on the complex of a resolution.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateComplex
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints

/-!
# Weights

Two systems of orientations give two complexes of a resolution.  A weight is a map between them
whose commutators with the dots are multiples of the dots, on the cohomology over the vertices.  If
there is one, the complex over the states of a diagram has Khovanov homology.

## Main definitions

* `SymplecticKhovanov.IsWeight e deg d d' X X' φ b w`: the map `b` is a weight.
* `SymplecticKhovanov.HasWeight F ι J T L V r deg`: the resolution `V` has a weight.

## Main results

* `SymplecticKhovanov.IsWeight.nonempty_gradedCohomology_equiv`: Khovanov homology.
-/

open Function KhovanovB MeasureTheory FurtherProofs.SymplecticKhovanov EmbeddedKahler SeidelSmith
open HeegaardFloer Set
open scoped DirectSum ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

section Parts

variable {K S κ : Type*} [Field K] [PartialOrder S] {I : S → Type*} {G : Type*}

/-- The maps `φ` and `b` from the complex `d` to the complex `d'` have parts over the choices `S`.
On the cohomology of the parts `φ` is injective and respects the operators `X p`, and the
commutators of `b` with them are `w` times the products with `φ`. -/
structure IsWeight (e : (Σ s, I s) ≃ G) (deg : G → ℤ) (d d' : Module.End K (G →₀ K))
    (X X' : κ → Module.End K (G →₀ K)) (φ b : Module.End K (G →₀ K)) (w : K) : Prop where
  map_fst : d' ∘ₗ φ + φ ∘ₗ d = 0
  map_snd : d' ∘ₗ b + b ∘ₗ d = 0
  exists_parts : ∃ φ₀ b₀ : ∀ s, Module.End K (I s →₀ K),
    IsTriangular e e deg deg 0 φ φ₀ ∧ IsTriangular e e deg deg 0 b b₀ ∧
    ∀ d₀ d₀', IsTriangular e e deg deg 1 d d₀ → IsTriangular e e deg deg 1 d' d₀' →
      (∀ s, EmbedsCohomology (d₀ s) (fun k => Finsupp.supported K K {x | deg (e ⟨s, x⟩) = k})
        (d₀' s) (fun k => Finsupp.supported K K {x | deg (e ⟨s, x⟩) = k}) (φ₀ s)) ∧
      ∀ p X₀ X₀', IsTriangular e e deg deg 2 (X p) X₀ → IsTriangular e e deg deg 2 (X' p) X₀' →
        ∀ s v, d₀ s v = 0 → φ₀ s (X₀ s v) - X₀' s (φ₀ s v) ∈ LinearMap.range (d₀' s) ∧
          b₀ s (X₀ s v) - X₀' s (b₀ s v) - w • φ₀ s (X₀ s v) ∈ LinearMap.range (d₀' s)

end Parts

section States

variable {K κ : Type*} [Field K] [CharZero K] {P : Diagram.PD} {I : P.State → Type*} {G : Type*}
  [Finite (Σ s, I s)] {o : P.Orientation} {e : (Σ s, I s) ≃ G} {deg : G → ℤ} {n : ℤ}
  {d d' : Module.End K (G →₀ K)} {d₀ d₀' : ∀ s, Module.End K (I s →₀ K)}
  {z z' : ∀ s, (P.Circle s → Bool) → I s →₀ K} {X X' : κ → Module.End K (G →₀ K)}
  {φ b : Module.End K (G →₀ K)} {w : K}

/-- **The complex over the states has Khovanov homology** if there is a weight. -/
theorem IsWeight.nonempty_gradedCohomology_equiv (hb : IsWeight e deg d d' X X' φ b w) (hw : w ≠ 0)
    (h : IsStateComplex o e deg n d d₀ z) (h' : IsStateComplex o e deg n d' d₀' z')
    {a : κ → P.Edge} (ha : Surjective a) {ε : κ → K} {X₀ X₀' : κ → ∀ s, Module.End K (I s →₀ K)}
    (hX : ∀ p, IsCircleDot e deg d d₀ z (a p) (ε p) (X p) (X₀ p))
    (hX' : ∀ p, IsCircleDot e deg d' d₀' z' (a p) (ε p) (X' p) (X₀' p)) (k : ℤ) :
    Nonempty (gradedCohomology d (fun i => Finsupp.supported K K {x | deg x = i}) (k + n) ≃ₗ[K]
      ⨁ i : ℤ, homology K P o i (i - k)) := by
  obtain ⟨φ₀, b₀, hφ, hb₀, H⟩ := hb.exists_parts
  obtain ⟨hE, H⟩ := H d₀ d₀' h.isTriangular h'.isTriangular
  have key p s v hv := H p _ _ (hX p).isTriangular (hX' p).isTriangular s v hv
  exact h.nonempty_gradedCohomology_equiv h' hφ hb.map_fst hE hb₀ hb.map_snd ha hX hX'
    (fun p s v hv => (key p s v hv).1) hw (fun p s v hv => (key p s v hv).2) k

end States

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {m N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * m) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M]

/-- The resolution `V` with the parts `L S` has a weight with respect to `T`: some regular structure
on the product with the planes, which is a sheared product with `J`, has two systems of orientations
whose complexes have a weight for the dots of the values at the roots.  The slopes `c p` of the dots
may be taken from any sets `S p` of full measure. -/
def HasWeight (F : Type) [Field F] (ι : M → Slice m) (J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) M)
    (T : Set (Slice m)) (L : (Fin N → Bool) → Set (Slice m)) (V : Set (PlaneSpace (Slice m) N))
    (r : ℝ) (deg : M × (Fin N → ℂ) → ℤ) : Prop :=
  ∃ (C : Set M) (R : ℝ) (A : EndomorphismPath 𝓘(ℝ, Fin (2 * m + N) → ℂ) (M × (Fin N → ℂ))),
    IsCompact C ∧ IsTamedStructure ι C J ∧ (∀ x ∈ C, ‖ι x‖ ≤ R) ∧
    IsSheared (fun _ => J) (planeShears N ι R) A ∧
    IsTamedStructure (planesEmbedding (2 * r) N ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) A ∧
    IsRegularFor A ((ι ⁻¹' T) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ p k z, 1 / 2 ≤ ‖p.2 k‖ →
      A t p (joinEquiv (2 * m) N (0, Pi.single k z)) =
        joinEquiv (2 * m) N (0, Pi.single k (Complex.I * z))) ∧
    ∃ (hV : IsResolved (d := 2 * m) (fun S => ι ⁻¹' L S) (planesEmbedding (2 * r) N ι ⁻¹' V))
      (hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin (2 * m) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
        rootValue (fun k => (symmetricPoints m k : ℂ)) (ι x) k i j),
      ∀ S : Fin (2 * m) → Set ℂ, (∀ p, ∀ᵐ c, c ∈ S p) → ∃ c : Fin (2 * m) → ℂ, (∀ p, c p ∈ S p) ∧
        ∃ (o o' : CoherentOrientation ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * m + N) → ℂ)
            (M × (Fin N → ℂ)))) ((ι ⁻¹' T) ×ˢ antidiagonal N)
              (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V))) (φ b : _) (w : F),
          w ≠ 0 ∧ IsWeight (hV.vertexEquiv (ι ⁻¹' T)) (fun p => deg p) (signedDifferential F o A)
            (signedDifferential F o' A)
            (fun p => ((lineCondition _ (hv p)).overPlanes N).dot F o A (c p))
            (fun p => ((lineCondition _ (hv p)).overPlanes N).dot F o' A (c p)) φ b w

end SymplecticKhovanov
