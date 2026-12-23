import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Published2.SuturedManifold.Parts

/-!
# Sutured pieces and the official sutured manifolds

A piece `Canon.Sutured.Piece N` is a compact connected side `0 ≤ height` in a three-manifold without
boundary, with a function `sign` whose zeros on the edge are the sutures. Every piece in an oriented
manifold is a copy of an official sutured manifold without tori, and every connected one of these is
a copy of a piece. Such a copy takes the official sutures and the official closed parts of the
boundary to `Piece.sutures`, `Piece.rPlus` and `Piece.rMinus`.

## Main results

* `Published2.Links.Sutured.exists_suturedManifold`, `Published2.Links.Sutured.exists_piece`
* `Published2.Links.Sutured.image_sutures`, `Published2.Links.Sutured.image_positivePart`,
  `Published2.Links.Sutured.image_negativePart`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Published2.Links.Sutured

open _root_.Sutured Published2.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N}

/-- A set that lies in the boundary and meets it in the points with a given property of the sign
goes to the points of the edge with that property. -/
theorem image_eq (hc : γ.IsSideCopy o₀ h s e) {S : Set M} {p : ℝ → Prop}
    (hS : S ⊆ (𝓡∂ 3).boundary M) (hp : ∀ x ∈ (𝓡∂ 3).boundary M, x ∈ S ↔ p (s (e x))) :
    e '' S = {y | h y = 0 ∧ p (s y)} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hc.image_boundary.subset (mem_image_of_mem e (hS hx)), (hp x (hS hx)).1 hx⟩
  · rintro ⟨h0, hy⟩
    obtain ⟨x, hx, rfl⟩ := hc.image_boundary.superset h0
    exact ⟨x, (hp x hx).2 hy, rfl⟩

/-- The official sutures of a copy of a side are the zeros of the sign on the edge. -/
theorem image_sutures (hc : γ.IsSideCopy o₀ h s e) :
    e '' sutures γ = {y | h y = 0 ∧ s y = 0} := by
  have hS : sutures γ ⊆ (𝓡∂ 3).boundary M :=
    iUnion_subset fun i => range_subset_iff.2 fun z => γ.collar_subset i (mem_range_self _)
  refine image_eq hc (p := fun t => t = 0) hS fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
    have := hc.sign_collar_iff i z 0
    exact le_antisymm (this.2.2 le_rfl) (this.1.2 le_rfl)
  · obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 (hc.mem_annuli_of_sign_eq_zero hx h)
    have := hc.sign_collar_iff i z t
    obtain rfl : t = 0 := le_antisymm (this.2.1 h.le) (this.1.1 h.ge)
    exact mem_iUnion.2 ⟨i, z, rfl⟩

/-- The official positive part of a copy of a side is the part of the edge where the sign is not
negative. -/
theorem image_positivePart (hc : γ.IsSideCopy o₀ h s e) :
    e '' positivePart γ = {y | h y = 0 ∧ 0 ≤ s y} := by
  obtain ⟨δ, hδ, -, hP, hm⟩ := hc.exists_width
  have hS : positivePart γ ⊆ (𝓡∂ 3).boundary M := by
    rintro x (hx | hx)
    · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      exact γ.collar_subset i (mem_range_self _)
  refine image_eq hc (p := fun t => 0 ≤ t) hS fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact hδ.1.le.trans (hP x h)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      exact (hc.sign_collar_iff i z t).1.2 ht.1
  · have hb := γ.boundary_eq.subset hx
    rw [hc.tori_eq, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inl hb
    · linarith [hm x hb, hδ.1]
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hb
      exact Or.inr (mem_iUnion.2 ⟨i, (z, t), ⟨(hc.sign_collar_iff i z t).1.1 h, ht.2.le⟩, rfl⟩)

/-- The official negative part of a copy of a side is the part of the edge where the sign is not
positive. -/
theorem image_negativePart (hc : γ.IsSideCopy o₀ h s e) :
    e '' negativePart γ = {y | h y = 0 ∧ s y ≤ 0} := by
  obtain ⟨δ, hδ, -, hP, hm⟩ := hc.exists_width
  have hS : negativePart γ ⊆ (𝓡∂ 3).boundary M := by
    rintro x (hx | hx)
    · exact γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      exact γ.collar_subset i (mem_range_self _)
  refine image_eq hc (p := fun t => t ≤ 0) hS fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · linarith [hm x h, hδ.1]
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
      exact (hc.sign_collar_iff i z t).2.2 ht.2
  · have hb := γ.boundary_eq.subset hx
    rw [hc.tori_eq, union_empty] at hb
    rcases hb with (hb | hb) | hb
    · linarith [hP x hb, hδ.1]
    · exact Or.inl hb
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hb
      exact Or.inr (mem_iUnion.2 ⟨i, (z, t), ⟨ht.1.le, (hc.sign_collar_iff i z t).2.1 h⟩, rfl⟩)

/-- **A piece is a sutured manifold.** Every piece in an oriented manifold is the copy of an
official connected sutured manifold without tori; the official sutures and the closed parts of the
boundary are those of the piece. -/
theorem exists_suturedManifold [T2Space N] [SigmaCompactSpace N] (o₀ : Manifold.Orientation (𝓡 3) N)
    (P : Canon.Sutured.Piece N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : _root_.Sutured.SuturedManifold o) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧ ConnectedSpace M ∧ e '' sutures γ = P.sutures ∧
        e '' positivePart γ = P.rPlus ∧ e '' negativePart γ = P.rMinus := by
  obtain ⟨M, i₁, i₂, i₃, i₄, i₅, o, γ, e, hc⟩ :=
    exists_sideCopy o₀ P.isCompactSide P.contMDiff_sign P.transverse
  refine ⟨M, i₁, i₂, i₃, i₄, i₅, o, γ, e, hc, ?_, image_sutures hc, image_positivePart hc,
    image_negativePart hc⟩
  have hside : IsConnected (e '' univ) := by
    rw [image_univ, hc.range_eq]
    exact P.isConnected
  exact connectedSpace_iff_univ.2 ⟨hside.nonempty.of_image,
    hc.isEmbedding.isInducing.isPreconnected_image.1 hside.isPreconnected⟩

/-- **A sutured manifold is a piece.** Every official connected sutured manifold without tori is the
copy of a piece with nothing to fill, in an oriented manifold; the sutures and the closed parts of
the edge are the official ones. -/
theorem exists_piece [ConnectedSpace M] (γ : _root_.Sutured.SuturedManifold o) (hT : γ.tori = ∅) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o₀ : Manifold.Orientation (𝓡 3) N) (P : Canon.Sutured.Piece N) (e : M → N),
      γ.IsSideCopy o₀ P.height P.sign e ∧ P.filled = ∅ ∧ e '' sutures γ = P.sutures ∧
        e '' positivePart γ = P.rPlus ∧ e '' negativePart γ = P.rMinus := by
  obtain ⟨N, i₁, i₂, i₃, -, i₅, i₆, o₀, P, e, hm, -, ho⟩ := γ.exists_pieceModel hT
  have hc : γ.IsSideCopy o₀ P.height P.sign e :=
    { contMDiff := hm.contMDiff
      injective_mfderiv := hm.injective_mfderiv
      isEmbedding := hm.isEmbedding
      range_eq := hm.range_eq
      image_boundary := hm.image_boundary
      preservesAt := ho
      tori_eq := hT
      exists_width := ⟨1, ⟨one_pos, le_rfl⟩, fun i z t ht => by
        rw [hm.sign_collar, one_mul, Profile.saturate_of_abs_le (abs_le.2
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)], hm.one_le_sign, hm.sign_le_neg_one⟩ }
  exact ⟨N, i₁, i₂, i₃, i₅, i₆, o₀, P, e, hc, hm.filled_eq, image_sutures hc, image_positivePart hc,
    image_negativePart hc⟩

end Published2.Links.Sutured

end
