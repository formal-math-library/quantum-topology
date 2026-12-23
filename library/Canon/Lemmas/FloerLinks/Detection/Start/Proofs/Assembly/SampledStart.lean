/-
Lemmas only: the signed layout of a layered interface as a sampled start.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Assembly.ClassGlue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutSampled

/-!
# The sampled start of a signed interface

A layered two-sided interface whose squares are each chained to one of the other sign, with one
region outside that models the piece and product regions inside, is a sampled start of the piece.
The boundary of its first level is a curve, so the piece has a sampled start as soon as this curve
is one of the link.

## Main definitions

* `FloerLinks.Lattice.IsSignedStart`: the data of such an interface.

## Main results

* `FloerLinks.Lattice.IsTwoSided.exists_isSampledStart_signedLayout`
* `FloerLinks.Lattice.IsTwoSided.hasSampledStart_signedLayout`
* `FloerLinks.Lattice.IsSignedStart.hasSampledStart`
-/

noncomputable section

open Set Metric Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold
open FloerLinks.Detection (outerFaces)

namespace FloerLinks.Lattice

variable {N : ℕ} {P : Finset Vertex} {σ : Square → Bool} {c₀ : Vertex}
  {W : Piece SphereThree}

/-- **The signed layout as a sampled start**, with the curve of its first level. -/
theorem IsTwoSided.exists_isSampledStart_signedLayout (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    (hN : 0 < N) (hne : (outerFaces P).Nonempty)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    (hc₀ : c₀ ∉ P) (hout : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c)
    (hmodel : ∃ κ e, IsModel N κ (signedLayout P σ) c₀ W e)
    (hprod : ∀ c ∈ P, IsProductRegion N (signedLayout P σ) c) :
    IsSampledStart N (signedLayout P σ) c₀ W ∧
      ∃ (S : Finset Vertex) (next : Equiv.Perm Vertex), IsCurve S next ∧ S.Nonempty ∧
        ∀ u v, ∑ s ∈ (signedLayout P σ).squares.filter
            (fun s => (signedLayout P σ).level s = 0),
          ((signedLayout P σ).orientation s : ℤ) * s.boundary u v = curveChain S next u v := by
  obtain ⟨S, next, hS, hchain, hsampled⟩ :=
    h.exists_isSampledAt_signedLayout hσ hne hmixed hc₀
  refine ⟨⟨hN, h.isRegular_signedLayout hσ, h.isBalanced_signedLayout, hne, hmodel,
    ⟨S, next, hsampled⟩, fun c hc => .inr (hprod c ?_)⟩, S, next, hsampled.curve, hS,
    fun u v => (sum_level_zero_signedLayout P σ u v).trans (hchain u v)⟩
  by_contra hcP
  exact hc (by simpa using hout c hcP)

variable {l : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)

/-- **A signed interface gives a sampled start** if every curve that is the boundary of its
positive squares is one of the link. -/
theorem IsTwoSided.hasSampledStart_signedLayout (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    (hN : 0 < N) (hne : (outerFaces P).Nonempty)
    (hmixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t)
    (hc₀ : c₀ ∉ P) (hout : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c)
    (hmodel : ∃ κ e, IsModel N κ (signedLayout P σ) c₀ W e)
    (hprod : ∀ c ∈ P, IsProductRegion N (signedLayout P σ) c)
    (hclass : ∀ S next, IsCurve S next →
      (∀ u v, interfaceChain P σ u v = curveChain S next u v) → IsCurveOf K S next) :
    HasSampledStart K W := by
  obtain ⟨hstart, S, next, hcurve, -, hb⟩ :=
    h.exists_isSampledStart_signedLayout hσ hN hne hmixed hc₀ hout hmodel hprod
  exact ⟨N, _, c₀, S, next, hstart, hcurve, hb, hclass S next hcurve fun u v =>
    (sum_level_zero_signedLayout P σ u v).symm.trans (hb u v)⟩

/-- A signed interface with all that a sampled start of the piece needs, the curve of every
boundary of its positive squares being one of the link. -/
structure IsSignedStart (N : ℕ) (P : Finset Vertex) (σ : Square → Bool) (c₀ : Vertex)
    (W : Piece SphereThree) : Prop where
  /-- The mesh. -/
  pos : 0 < N
  /-- The cubes have two-sided boundary. -/
  twoSided : IsTwoSided P
  /-- The signs are layered. -/
  layered : IsLayeredSign P σ
  /-- The boundary is not empty. -/
  nonempty : (outerFaces P).Nonempty
  /-- Every square is chained to one of the other sign. -/
  mixed : ∀ s ∈ outerFaces P, ∃ t ∈ outerFaces P, σ t ≠ σ s ∧ EdgeChained P s t
  /-- The open region is outside. -/
  notMem : c₀ ∉ P
  /-- The outside is one region. -/
  outside : ∀ c ∉ P, SameRegion (↑(outerFaces P) : Set Square) c₀ c
  /-- The piece is modelled outside. -/
  model : ∃ κ e, IsModel N κ (signedLayout P σ) c₀ W e
  /-- The regions inside are products. -/
  product : ∀ c ∈ P, IsProductRegion N (signedLayout P σ) c
  /-- The boundary of the positive squares is a curve of the link. -/
  isCurveOf : ∀ S next, IsCurve S next →
    (∀ u v, interfaceChain P σ u v = curveChain S next u v) → IsCurveOf K S next

/-- A signed start gives a sampled start. -/
theorem IsSignedStart.hasSampledStart (h : IsSignedStart K N P σ c₀ W) : HasSampledStart K W :=
  h.twoSided.hasSampledStart_signedLayout K h.layered h.pos h.nonempty h.mixed h.notMem h.outside
    h.model h.product h.isCurveOf

end FloerLinks.Lattice

end
