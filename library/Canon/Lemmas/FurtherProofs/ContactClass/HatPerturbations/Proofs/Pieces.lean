/-
The discs into which a disc of the hat complex can break.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels

/-!
# Pieces of the discs of the hat complex

A class of discs is a hat piece when its multiplicities are nowhere greater than those of a class of
index zero or one that misses the basepoint: a disc of such a class can break into discs of hat
pieces.  On a weakly admissible diagram the hat pieces that are not negative have finitely many
domains.

## Main definitions

* `FurtherProofs.ContactClass.IsHatPiece a b z G φ`: the class `φ` is a hat piece.
* `FurtherProofs.ContactClass.HasRegularHatSolutions p a b z G J`: the non-constant discs of index
  at most one in hat pieces are regular.

## Main result

* `FurtherProofs.ContactClass.finite_exponent_isHatPiece`: finitely many domains.
-/

open scoped Manifold ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.ContactClass

section Pieces

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  (a b : Fin d → Set S) (z : S) (G : Set (SymmetricProductSpace S d))

/-- The multiplicities of the class `φ` are nowhere greater than those of a class of index zero or
one between tuples of `G` that misses the basepoint `z`. -/
def IsHatPiece {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    Prop :=
  ∃ x' ∈ G, ∃ y' ∈ G, ∃ ψ : WhitneyClass (torus a) (torus b) x' y',
    (IsMaslovIndex a b ψ 0 ∨ IsMaslovIndex a b ψ 1) ∧ IsClassMultiplicity a b z ψ 0 ∧
      ∀ p ∉ ⋃ i, a i ∪ b i, ∀ m n, IsClassMultiplicity a b p φ m → IsClassMultiplicity a b p ψ n →
        m ≤ n

/-- The non-constant discs of index at most one in hat pieces between tuples of `G` are regular for
the path `J`. -/
def HasRegularHatSolutions (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus a) (torus b) x y), ∀ μ ≤ (1 : ℤ),
    IsMaslovIndex a b φ μ → IsHatPiece a b z G φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ, (∃ c c', u c ≠ u c') →
        TR.IsRegularDisc p J (torus a) (torus b) x y u

end Pieces

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}

/-- **Finitely many domains.**  On a diagram with one basepoint let the generators of `S` have a
domain antichain, as on a weakly admissible diagram.  The hat pieces between two generators that are
not negative at the marked points have finitely many exponents there. -/
theorem finite_exponent_isHatPiece (hk : D.k = 1) (m : Fin D.k)
    (hS : FlavourLevels.HasDomainAntichain D S) {l : ℕ} {w : Fin l → D.Surface}
    (hw : range w = A.marked) (x y : D.Generator) :
    {k | ∃ φ : Cls D.lower D.upper x y,
      IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) φ ∧
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r) ∧
      exponent D.lower D.upper w φ = k}.Finite := by
  have := D.finite_generator
  have hoff := A.mem_offCurves_of_range_eq hw
  let P : D.Generator → D.Generator → ℤ → Set (Fin l →₀ ℕ) := fun x' y' μ =>
    {k | ∃ ψ : Cls D.lower D.upper x' y', IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ ∧
      (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ r → 0 ≤ r) ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) ψ 0 ∧
      exponent D.lower D.upper w ψ = k}
  have hP : ∀ x' ∈ S, ∀ y' ∈ S, ∀ μ, (P x' y' μ).Finite := fun x' hx' y' hy' μ => by
    have := DiscLevels.finite_of_exponent_antichain (T := Fin l →₀ ℕ) id
      (fun k => inferInstanceAs (Finite {t // t = k})) (· ∈ P x' y' μ) ?_
    · exact this
    · rintro _ _ ⟨ψ, h1, h2, h3, rfl⟩ ⟨ψ', h1', h2', h3', rfl⟩ hle
      exact A.exponent_eq_of_le hk m hw hS hx' hy' h1 h1' h2 h2' h3 h3' hle
  refine ((Set.toFinite (univ : Set (D.Generator × D.Generator))).biUnion
    (t := fun q => {k | q.1 ∈ S ∧ q.2 ∈ S ∧ ∃ k' ∈ P q.1 q.2 0 ∪ P q.1 q.2 1, k ≤ k'})
      fun q _ => ?_).subset ?_
  · by_cases hq : q.1 ∈ S ∧ q.2 ∈ S
    · refine (((hP _ hq.1 _ hq.2 0).union (hP _ hq.1 _ hq.2 1)).biUnion
        (t := fun k' => Iic k') fun k' _ => finite_Iic k').subset ?_
      rintro k ⟨-, -, k', hk', hle⟩
      exact mem_biUnion hk' hle
    · exact finite_empty.subset fun k hk => hq ⟨hk.1, hk.2.1⟩
  · rintro _ ⟨φ, ⟨_, ⟨x', hx', rfl⟩, _, ⟨y', hy', rfl⟩, ψ, hμ, hz, hle⟩, hpos, rfl⟩
    have hle' : ∀ i r r', IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ r' → r ≤ r' :=
      fun i => hle (w i) fun h => hoff i (by rwa [iUnion_union_distrib] at h)
    have hpos' : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) ψ r → 0 ≤ r :=
      fun i r hr => (hpos i _ (existsUnique_mult φ (hoff i)).exists.choose_spec).trans
        (hle' i _ r (existsUnique_mult φ (hoff i)).exists.choose_spec hr)
    refine mem_biUnion (mem_univ (⟨x', y'⟩ : D.Generator × D.Generator))
      ⟨hx', hy', exponent D.lower D.upper w ψ, ?_, fun i => ?_⟩
    · exact hμ.imp (fun h => ⟨ψ, h, hpos', hz, rfl⟩) fun h => ⟨ψ, h, hpos', hz, rfl⟩
    · obtain ⟨r, hr, -⟩ := existsUnique_mult φ (hoff i)
      obtain ⟨r', hr', -⟩ := existsUnique_mult ψ (hoff i)
      rw [exponent_apply hoff hr, exponent_apply hoff hr']
      exact Int.toNat_le_toNat (hle' i r r' hr hr')

/-- Regularity in low index is regularity in hat pieces. -/
theorem HasRegularHatSolutions.of_isLowRegular {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : IsLowRegular p S J) (z : D.Surface) :
    HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ1 hμ -
  exact h x hx y hy φ μ hμ hμ1

end FurtherProofs.ContactClass
