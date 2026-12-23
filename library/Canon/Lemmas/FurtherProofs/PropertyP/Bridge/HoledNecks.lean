/-
Connected parts of a space with holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Holes
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Outlets

/-!
# Outlets at holes

If an odd torus is removed in a neck, a connected part which contains the neck has an end.

## Main results

* `FurtherProofs.PropertyP.IsHoled.isOutlet`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Counting} {X Y : TwistedSpace} {L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)}
  {e : Y.toPiece → X.toPiece}

/-- **A connected part with a hole has an end.** -/
theorem IsHoled.isOutlet (he : IsHoled n L e) {P : Piece (Fin 2 → ℤˣ) pairTwist}
    (hP : P.IsConnected) {m : P → X.toPiece} (hm : Piece.IsPart m) {t : P → ℍ[ℝ]}
    (hmt : Piece.CarriesField m t X.complexField) {k : Σ K : SurfaceNeck, K.piece → X.toPiece}
    (hk : k ∈ L) {c : k.1.piece → P} (hc : Piece.IsPart c) (hmc : ∀ x, m (c x) = k.2 x)
    (hL : ∀ k' ∈ L, k' ≠ k → Disjoint (range m) (range k'.2)) {M : Set Y.toPiece}
    (hM : ∀ y, e y ∈ range m → y ∈ M) : Piece.IsOutlet Y.time M (e ⁻¹' range m) := by
  let U : Opens P := ⟨m ⁻¹' range e,
    he.isPart.isOpenEmbedding.isOpen_range.preimage hm.contMDiff.continuous⟩
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := by
    rintro g x ⟨y, hy⟩
    exact ⟨g • y, by rw [he.isPart.map_smul, hy, hm.map_smul]⟩
  have h1 : (P.restrict U hU).IsConnected := by
    refine hP.restrict hc hU (fun x => (he.mem_or (m x)).imp_right ?_) ?_
    · rintro ⟨k', hk', y, hy, hyx⟩
      by_cases h : k' = k
      · subst h
        exact ⟨y, hy, hm.injective ((hmc y).trans hyx)⟩
      · exact absurd hyx.symm (disjoint_range_iff.1 (hL k' hk' h) x y)
    · obtain ⟨y, hy, z, hz⟩ := he.exists_mem k hk
      exact ⟨y, hy, z, hz.trans (hmc y).symm⟩
  have hv := Piece.isEmbedding_val U hU
  obtain ⟨f, hf, hfp, -⟩ := he.isPart.exists_lift he.carriesField (hm.comp hv.isPart)
    (hmt.comp (hv.carriesField (s := fun x : U => t x) fun _ => rfl) hm hv.isPart)
    (range_subset_iff.2 fun x : U => x.2)
  have h2 : range f = e ⁻¹' range m := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Subtype.val (p := (· ∈ U)) x, (hf x).symm⟩
    · rintro ⟨x, hx⟩
      exact ⟨(⟨x, y, hx.symm⟩ : U), he.isPart.injective ((hf _).trans hx)⟩
  rw [← h2]
  refine h1.isOutlet hfp (fun x => hM _ ⟨Subtype.val (p := (· ∈ U)) x, (hf x).symm⟩) fun t => ?_
  obtain ⟨y, ⟨x, hx⟩, hy⟩ := he.exists_late k hk t
  obtain ⟨z, rfl⟩ := h2.superset ⟨c x, (hmc x).trans hx⟩
  exact ⟨z, hy⟩

end FurtherProofs.PropertyP
