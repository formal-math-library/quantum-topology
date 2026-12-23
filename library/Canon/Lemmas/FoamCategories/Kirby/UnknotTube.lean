/-
A tube of the round unknot, and closedness of link cobordisms.
-/
import Canon.Knot.Cobordism
import Canon.Knot.Standard
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Knot.ExpTube

/-!
# A tube of the round unknot

## Main results

* `FoamCat.KirbyColour.HandledUnknot.unknotTube`: the exponential tube of the round unknot.
* `FoamCat.KirbyColour.isClosed_cobordism_carrier`: the prolonged surface of a link cobordism is
  closed.
-/

open scoped Manifold ContDiff
open Knot

noncomputable section

namespace FoamCat.KirbyColour

/-- The carrier of a link cobordism is closed. -/
theorem isClosed_cobordism_carrier {n₀ n₁ : ℕ}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁} (S : Knot.LinkCobordism L₀ L₁) :
    IsClosed S.carrier := by
  obtain ⟨ε₀, hε₀, h0⟩ := S.bottom'
  obtain ⟨ε₁, hε₁, h1⟩ := S.top'
  have h : S.carrier = S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} ∪
      L₀.carrier ×ˢ Set.Iic (0 : ℝ) ∪ L₁.carrier ×ˢ Set.Ici (1 : ℝ) := by
    ext ⟨x, t⟩
    constructor
    · intro hp
      rcases le_or_gt t 0 with ht | ht
      · exact Or.inl (Or.inr ⟨((h0 t (ht.trans_lt hε₀)).1 x).1 hp, ht⟩)
      rcases le_or_gt 1 t with ht' | ht'
      · exact Or.inr ⟨((h1 t (sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos ht' hε₁))).1 x).1 hp, ht'⟩
      · exact Or.inl (Or.inl ⟨hp, ht.le, ht'.le⟩)
    · rintro ((⟨hp, -⟩ | ⟨hp, ht⟩) | ⟨hp, ht⟩)
      · exact hp
      · exact ((h0 t (by simp at ht; exact ht.trans_lt hε₀)).1 x).2 hp
      · exact ((h1 t (by simp at ht; exact sub_lt_iff_lt_add.2 (lt_add_of_le_of_pos ht hε₁))).1 x).2
          hp
  rw [h]
  exact (S.isCompact'.isClosed.union (L₀.isClosed_carrier.prod isClosed_Iic)).union
    (L₁.isClosed_carrier.prod isClosed_Ici)

namespace HandledUnknot

/-- The tube `(t, w) ↦ (e^(Re w) cos t, e^(Re w) sin t, Im w)` of the round unknot. -/
def unknotTube : Knot.Tube Knot.unknot where
  toFun _ := ExpTube.tubeFun
  contMDiff' _ := ExpTube.contMDiff_tubeFun
  periodic' _ t w := ExpTube.tubeFun_add_two_pi t w
  mfderiv_injective' _ p := ExpTube.mfderiv_tubeFun_injective p
  injective' _ _ _ _ _ _ h := ⟨Subsingleton.elim _ _, ExpTube.tubeFun_injective h⟩
  core' _ t := ExpTube.tubeFun_zero t

theorem unknotTube_apply (t : ℝ) (w : ℂ) :
    unknotTube 0 (t, w) = !₂[Real.exp w.re * Real.cos t, Real.exp w.re * Real.sin t, w.im] :=
  rfl

end HandledUnknot

end FoamCat.KirbyColour

end
