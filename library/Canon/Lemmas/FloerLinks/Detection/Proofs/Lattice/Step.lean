/-
The step of lattice completions along one sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Position

/-!
# The step along a sheet

Completions pass to parents by four facts.  A model of a piece can be collared; a sheet of a
modelled piece can be placed; a placed sheet can be inserted as a doubled sampled sheet, splitting
the region into regions modelling the children and product slabs; completions of the new regions
combine to a completion of the old one.

## Main definitions

* `FloerLinks.Lattice.CanBeCollared`, `FloerLinks.Lattice.CanBePlaced`
* `FloerLinks.Lattice.CanBeSplit`, `FloerLinks.Lattice.CompletionsCombine`
-/

noncomputable section

open Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A modelled piece can be collared: products are split off the faces of its region, the rest is
one region modelling a twin, and if the layout is sampled it stays so, with the rest collared. -/
def CanBeCollared : Prop :=
  ∀ (P : Piece SphereThree) (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), 0 < N → P.IsTaut → P.HasEdgeSutures →
      P.filled = ∅ → L.IsRegular → IsModel N κ L c₀ P e →
        ∃ M L' c₁, L.IsExtension L' M c₀ ∧ L'.IsRegular ∧ (L.IsBalanced → L'.IsBalanced) ∧
          SameRegion L.sheets c₀ (coarseCube M c₁) ∧
          (∃ P₁ κ' e', IsTwin P P₁ ∧ IsModel (N * M) κ' L' c₁ P₁ e') ∧
          (∀ c, SameRegion L.sheets c₀ (coarseCube M c) → ¬SameRegion L'.sheets c₁ c →
            IsProductRegion (N * M) L' c) ∧
          ∀ K, c₀ ∉ K → L.IsSampled K → ∃ S next, L'.IsCollaredAt S next c₁ ∧
            L'.IsSampledAt ({c | coarseCube M c ∈ K} ∪
              {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L'.sheets c₁ c}) S next

/-- Every sheet of a modelled piece can be placed, in a refined lattice and after a change of the
model. -/
def CanBePlaced : Prop :=
  ∀ (P : Piece SphereThree) (φ : SphereThree → ℂ) (ε : ℝ) (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree), 0 < N → P.filled = ∅ → P.IsSheet φ →
      P.MeetsEdge φ → P.IsAdmissibleWidth φ ε → L.IsRegular → IsModel N κ L c₀ P e →
        ∃ M c₁ κ' e' g, 0 < M ∧ SameRegion L.sheets c₀ (coarseCube M c₁) ∧
          IsPlacedSheet (N * M) κ' (L.refined M) c₁ P φ e' g

/-- A placed sheet can be inserted as a doubled sampled sheet: the new regions model children or,
on the cubes `F` to be closed, are products relative to their signs; a layout sampled with the
region collared stays sampled with `F` closed. -/
def CanBeSplit : Prop :=
  ∀ (P : Piece SphereThree) (φ : SphereThree → ℂ) (ε : ℝ) (N : ℕ) (κ : ℝ) (L : Layout) (c₀ : Vertex)
    (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (g : Space → ℂ), 0 < N → P.IsTaut →
      P.HasEdgeSutures → P.filled = ∅ → P.IsSheet φ → P.MeetsEdge φ → P.HasReachingRim φ →
      P.IsAdmissibleWidth φ ε → L.IsRegular → IsPlacedSheet N κ L c₀ P φ e g →
        ∃ M L', ∃ F ⊆ {c | SameRegion L.sheets c₀ (coarseCube M c)}, L.IsExtension L' M c₀ ∧
          L'.IsRegular ∧ (L.IsBalanced → L'.IsBalanced) ∧
          (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ →
            L'.IsSampled ({c | coarseCube M c ∈ K} ∪ F)) ∧
          ∀ c, SameRegion L.sheets c₀ (coarseCube M c) →
            (c ∉ F ∧ ∃ P' κ' e', P.IsChildOfWidth φ ε P' ∧ IsModel (N * M) κ' L' c P' e') ∨
              c ∈ F ∧ IsProductRegion (N * M) L' c

/-- Completions of the regions of an extension combine to a collared completion of the old
region. -/
def CompletionsCombine : Prop :=
  ∀ (N : ℕ) (L L' : Layout) (M : ℕ) (c₀ : Vertex) (F : Set Vertex), 0 < N → L.IsRegular →
    L.IsExtension L' M c₀ → L'.IsRegular → (L.IsBalanced → L'.IsBalanced) →
      F ⊆ {c | SameRegion L.sheets c₀ (coarseCube M c)} →
      (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ →
        L'.IsSampled ({c | coarseCube M c ∈ K} ∪ F)) →
      (∀ c, SameRegion L.sheets c₀ (coarseCube M c) →
        (c ∉ F ∧ ∃ P κ e, HasCompletion P ∧ IsModel (N * M) κ L' c P e) ∨
          c ∈ F ∧ IsFinishedRegion (N * M) L' c) →
      ∃ M'' L'', L.IsExtension L'' M'' c₀ ∧ L''.IsRegular ∧ (L.IsBalanced → L''.IsBalanced) ∧
        (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ → L''.IsSampled
          ({c | coarseCube M'' c ∈ K} ∪ {c | SameRegion L.sheets c₀ (coarseCube M'' c)})) ∧
        ∀ c, SameRegion L.sheets c₀ (coarseCube M'' c) → IsFinishedRegion (N * M'') L'' c

end FloerLinks.Lattice

end
