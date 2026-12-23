import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.HeegaardFloer.LensTorusSquares
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.Witnesses.UnknotLensSpace

/-!
# Positive integral surgeries on the unknot are L-spaces

For `p ≥ 1` the surgery with slope `p` on the unknot is the lens space `L(p, 1)`, which has a
diagram of genus one with `p` squares and vanishing differential, so its hat Heegaard Floer
homology has dimension `p = |H₁|`.

## Main results

* `FurtherProofs.DInvariant.Knot.isLSpace_lensSpace_of_homeomorph`: a space homeomorphic to a lens
  space is an L-space. -/

universe u

noncomputable section

open Metric

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Knot

/-- The hat Floer homology is carried along homeomorphisms, in any universes. -/
theorem isHatHomology_of_homeomorph {Y Z V : Type*} [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] [T2Space Z] [AddCommGroup V] [Module (ZMod 2) V]
    (h : HeegaardFloer.IsHatHomology Y V) (e : Y ≃ₜ Z) : HeegaardFloer.IsHatHomology Z V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨g, e '' H₁, e '' H₂, fun i => e ∘ a i, fun i => e ∘ b i, e w, m, edge, circ, P,
    h1.image e, ?_, h3, h4, h5⟩
  have h2' := h2.image e.isEmbedding
  rw [Set.image_inter e.injective] at h2'
  exact h2'

/-- A Hausdorff space homeomorphic to a lens space `L(p, q)`, `p ≥ 1` and `q` coprime, is an
L-space. -/
theorem isLSpace_lensSpace_of_homeomorph {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hq : IsCoprime (p : ℤ) q) {M : Type u} [TopologicalSpace M] [T2Space M]
    (e : Manifold3.LensSpace p q ≃ₜ M) : HeegaardFloer.IsLSpace M := by
  have : NeZero p := ⟨hp.ne'⟩
  have := HeegaardFloer.LensTorus.t2Space_lensSpace (p := p) (q := q)
  have hd : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q) M :=
    (Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff p hp q hq).2 ⟨e⟩
  obtain ⟨f⟩ := Surgery.Unknot.nonempty_homologyOne_linearEquiv_of_isDehnSurgery hd
    (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv
  have hord : Manifold3.firstHomologyOrder M = p := by
    rw [Manifold3.firstHomologyOrder, Nat.card_congr f.toEquiv, Nat.card_zmod, Int.natAbs_natCast]
  obtain ⟨V, _, _, hV, hV'⟩ := HeegaardFloer.exists_isHatHomology_lensSpace p q hq
  exact ⟨hord.symm ▸ hp, V, inferInstance, inferInstance, isHatHomology_of_homeomorph hV e,
    hV'.trans hord.symm⟩

end FurtherProofs.DInvariant.Knot

end
