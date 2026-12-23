/-
Instanton homology detects fibrations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.SurfaceTheory

/-!
# Instanton homology and lines

The weights of instanton homology obey the laws of a theory that detects fibrations: by duality and
excision a line passes from a three-manifold to the double of the complement of a fibre.

## Main results

* `FurtherProofs.InstantonKnot.Laws.isLineTheory`
-/

namespace FurtherProofs.InstantonKnot

/-- **Instanton homology detects fibrations** by lines. -/
theorem Laws.isLineTheory (L : Laws) (D : DualityLaw) :
    IsLineTheory IsWeight (fun _ _ _ => IsOdd) IsLine where
  toIsSurfaceTheory := L.isSurfaceTheory
  eq_of_line hE h _ _ hK hK' hn hn' _ hF := h.eq_of_isWeight L hE hK hK' hn hn' hF
  line_of_imp hE hE' himp h := h.of_imp L hE hE' himp
  line_double := by
    intro N _ _ _ _ _ _ o w E hE hw hl S _ _ _ _ _ _ J ρ hJ r H hr _ γ b hγ hb hb1 G k hG hGJ
    obtain ⟨o', w', h1, h2, h3⟩ := L.exists_curve_double o hE hw hJ H hr hγ hb hb1 k hG hGJ
    refine ⟨o', w', h1, fun K hK => ?_, h3 D hl⟩
    obtain ⟨n, hn, hle, -⟩ := h2 K hK
    exact ⟨n, hn, hle⟩

end FurtherProofs.InstantonKnot
