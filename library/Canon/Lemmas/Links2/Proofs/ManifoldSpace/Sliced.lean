/-
Families of submanifolds confined along a subspace, in the proofs and officially.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Flat
import Canon.Lemmas.Links2.ManifoldSpace.Proper
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Family

/-!
# Families of submanifolds that are proper over a subspace

In the proofs a family of closed submanifolds of a euclidean space `E` is sliced along a subspace
`Y` when the parts of its members over a bounded set of `Y` are bounded, locally uniformly in the
parameter.  Officially the orthogonal projection of the total space of the family to `Y` is a proper
map.  The two notions agree, for every subspace `Y` and all parameters.

## Main results

* `Published2.Links.ManifoldSpace.isProperFamily_orthogonalProjectionOnto_iff`: families that are
  proper over a subspace.
* `Published2.Links.ManifoldSpace.isSliced_iff`: families confined along a subspace.
-/

open Canon.Bordism CobordismProgram.Emptying CobordismProgram.Submanifolds Filter HigherBord Set
open Published2.ManifoldSpace
open scoped Topology

namespace Published2.Links.ManifoldSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] {d : ℕ} {Y : Submodule ℝ E}

/-- A family is proper over the subspace `Y` exactly when its members are bounded over the bounded
sets of `Y`, locally uniformly in the parameter. -/
theorem isProperFamily_orthogonalProjectionOnto_iff {n : ℕ∞} {M : P → Set E} :
    IsProperFamily n d Y.orthogonalProjectionOnto M ↔ IsContinuousFamily n d univ M ∧
      ∀ p₀ R, ∃ C, ∀ᶠ p in 𝓝 p₀, ∀ x ∈ M p, ‖Y.starProjection x‖ ≤ R → ‖x‖ ≤ C :=
  isProperFamily_iff

variable {D : FieldKind E} {v : P → Member D}

/-- **Families confined along a subspace.**  For a field of any kind, a family of the proofs is
sliced along the subspace `Y` exactly when its members are officially a continuous family of closed
submanifolds that is proper over `Y`, by the orthogonal projection, and its field is continuous and
has admissible values. -/
theorem isSliced_iff :
    IsSliced D d Y v ↔ IsProperFamily ⊤ d Y.orthogonalProjectionOnto (fun s => carrier (v s)) ∧
      Continuous (fieldValue v) ∧ ∀ p : familyGraph v,
        D.IsAdmissible (tangentSpace (carrier (v p.1.2)) p.1.1) (fieldValue v p) := by
  rw [isProperFamily_orthogonalProjectionOnto_iff]
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨h1, h2⟩ := isFamily_iff.1 h
    exact ⟨⟨h1, hb⟩, h2⟩
  · rintro ⟨⟨h1, hb⟩, h2⟩
    exact ⟨isFamily_iff.2 ⟨h1, h2⟩, hb⟩

end Published2.Links.ManifoldSpace
