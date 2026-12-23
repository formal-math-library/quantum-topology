/-
Monopole homology of three-manifolds glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Duals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DualGenus
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.SurfaceTheory

/-!
# Monopole homology of three-manifolds glued crosswise

By excision the first Chern classes of the structures with non-zero monopole homology obey the laws
for manifolds that are glued crosswise.

## Main results

* `FurtherProofs.MonopoleKnot.Laws.isCrossingTheory`
-/

open scoped Manifold ContDiff TensorProduct
open Set Topology MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (IsCrossingTheory exists_isDual mfderiv_ne_zero)

/-- **Monopole homology obeys the laws for manifolds glued crosswise.** -/
theorem Laws.isCrossingTheory (L : Laws) :
    IsCrossingTheory IsChernFunction fun _ _ _ _ _ => True where
  exists_odd _ := ⟨∅, fun _ _ _ => trivial⟩
  exists_curve := by
    intro S N N' Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o o' oZ u u' v v' Ψ w w' E E' X
      hE hEu _ hE' hEu' _
    refine ⟨∅, fun _ _ _ => trivial, fun {K θ} hK hθ hθv => ?_⟩
    obtain ⟨i₁, i₂, i₃⟩ := X.injective
    have hu := X.isLocalDiffeomorph_left.isLocalHomeomorph.isOpenEmbedding_of_injective i₁
    have hv := X.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenEmbedding_of_injective
      (i₃.comp Sum.inl_injective)
    obtain ⟨g, hg, hg2, hEg⟩ := hE.exists_genus_of_isDual o hu hEu
    obtain ⟨ζ, hζv, hζ, hζ0, -⟩ := exists_isDual hv X.isLocalDiffeomorph_fst one_pos
    obtain ⟨n, hn, hle⟩ := L.exists_int_abs_le hK hζ
      (hg.of_homeomorph (hζv.nonempty_homeomorph hv).some) (by omega)
      fun y hy => mfderiv_ne_zero hy (hζ0 y hy)
    refine ⟨n, (hK.isAdditive.eq_of_sameClassOn hζ hθ (hζv.sameClassOn hv hθv)).trans hn,
      hEg ▸ (le_abs_self n).trans hle, fun hnE => ?_⟩
    have hk : (2 * g - 2 : ℤ) ≠ 0 := by omega
    obtain ⟨U, hU, hU0⟩ := L.exists_nontrivial hK hζ hk (by rw [hn, hnE, hEg])
    obtain ⟨V, hV⟩ := L.exists_isHomologySum o hk
      (A := {s | HasChernValue o s E (2 * g - 2)}) fun _ => id
    obtain ⟨W, hW⟩ := L.exists_isHomologySum o' hk
      (A := {s | HasChernValue o' s E' (2 * g - 2)}) fun _ => id
    rw [hEg]
    exact exists_isChernFunction w hE.toIsCircleMap hV
      ((L.excision_top hg hg2 X hE.toIsCircleMap hEu hE' hEu' hζ hζv hV hW hU).2.2 hU0)

end FurtherProofs.MonopoleKnot
