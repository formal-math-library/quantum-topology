/-
Maps on the union of two halves of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# Maps on the union of two halves

Embeddings of the two halves of a twisted space, up to some point of the neck, which have the same
values at the same points and only there, are one embedding of the space.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isPart_glue`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **Maps on the two halves** of a twisted space which agree on the neck are one map. -/
theorem TwistedHalf.IsUnion.exists_isPart_glue [Nonempty N] {L : TwistedHalf f A c}
    {R : TwistedHalf f' A' c} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
    {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ} (h : L.IsUnion R X i k T)
    {Y : Piece (Fin 2 → ℤˣ) pairTwist} {p : L.toPiece → Y} {ψ : R.toPiece → Y} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 2 * T)
    (hp : Piece.IsPartOn p {x | L.neckTime x < 2 * T - a})
    (hψ : Piece.IsPartOn ψ {x | R.neckTime x < b})
    (hpψ : ∀ x z, L.neckTime x < 2 * T - a → R.neckTime z < b → (i x = k z ↔ p x = ψ z)) :
    ∃ F : X.toPiece → Y, Piece.IsPart F ∧ (∀ x, L.neckTime x < 2 * T - a → F (i x) = p x) ∧
      ∀ x, R.neckTime x < b → F (k x) = ψ x := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have : Nonempty L.toPiece := ⟨L.neck (1, Classical.arbitrary N)⟩
  have : Nonempty R.toPiece := ⟨R.neck (1, Classical.arbitrary N)⟩
  have hi : Piece.IsPartOn (X := L.toPiece) (Y := X.toPiece) i {x | L.neckTime x < 2 * T - a} :=
    IsLongNeck.isPartOn (L := L.toPiece) (R := R.toPiece) (X := X.toPiece) hσ ha
  have hk : Piece.IsPartOn (X := R.toPiece) (Y := X.toPiece) k
      {x | R.neckTime x < 2 * T - (2 * T - b)} :=
    IsLongNeck.isPartOn (L := R.toPiece) (R := L.toPiece) (X := X.toPiece) hσ.symm (by linarith)
  rw [sub_sub_cancel] at hk
  obtain ⟨r, hr, hr'⟩ := hi.exists_inverse
  obtain ⟨s, hs, hs'⟩ := hk.exists_inverse
  have hU := IsLongNeck.image_left (L := L.toPiece) (R := R.toPiece) (X := X.toPiece) hσ ha
    (hab.trans hb)
  have hcov : ∀ z : X, (∃ x, L.neckTime x < 2 * T - a ∧ i x = z) ∨
      ∃ x, R.neckTime x < b ∧ k x = z := fun z => by
    by_cases hz : z ∈ k '' {x | R.neckTime x ≤ a}
    · obtain ⟨x, hx, rfl⟩ := hz
      exact .inr ⟨x, hab.trans_le' hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hU.superset hz
      exact .inl ⟨x, hx, rfl⟩
  let F (z : X.toPiece) : Y := if z ∈ i '' {x | L.neckTime x < 2 * T - a} then p (r z) else ψ (s z)
  have h1 : ∀ x, L.neckTime x < 2 * T - a → F (i x) = p x := fun x hx =>
    (if_pos ⟨x, hx, rfl⟩).trans (congrArg p (hr' x hx))
  have h2 : ∀ x, R.neckTime x < b → F (k x) = ψ x := fun x hx => by
    by_cases hx' : k x ∈ i '' {x | L.neckTime x < 2 * T - a}
    · obtain ⟨y, hy, hyx⟩ := hx'
      rw [← hyx, h1 y hy]
      exact (hpψ y x hy hx).1 hyx
    · exact (if_neg hx').trans (congrArg ψ (hs' x hx))
  have h3 : Piece.IsPartOn F (i '' {x | L.neckTime x < 2 * T - a}) := by
    refine (hp.comp hr ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hr' x hx]
    · rintro _ ⟨x, hx, rfl⟩
      exact (h1 x hx).trans (congrArg p (hr' x hx)).symm
  have h4 : Piece.IsPartOn F (k '' {x | R.neckTime x < b}) := by
    refine (hψ.comp hs ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      rwa [hs' x hx]
    · rintro _ ⟨x, hx, rfl⟩
      exact (h2 x hx).trans (congrArg ψ (hs' x hx)).symm
  have h5 := h3.union h4 fun z _ z' _ hzz => by
    rcases hcov z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases hcov z' with ⟨x', hx', rfl⟩ | ⟨x', hx', rfl⟩
    · rw [h1 x hx, h1 x' hx'] at hzz
      rw [hp.injOn hx hx' hzz]
    · rw [h1 x hx, h2 x' hx'] at hzz
      exact (hpψ x x' hx hx').2 hzz
    · rw [h2 x hx, h1 x' hx'] at hzz
      exact ((hpψ x' x hx' hx).2 hzz.symm).symm
    · rw [h2 x hx, h2 x' hx'] at hzz
      rw [hψ.injOn hx hx' hzz]
  have h6 : i '' {x | L.neckTime x < 2 * T - a} ∪ k '' {x | R.neckTime x < b} = univ :=
    eq_univ_of_forall hcov
  exact ⟨F, Piece.isPartOn_univ.1 (h6 ▸ h5), h1, h2⟩

end FurtherProofs.PropertyP
