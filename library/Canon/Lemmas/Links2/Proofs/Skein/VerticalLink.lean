/-
The vertically framed link of a link with immersed shadow.
-/
import Canon.Lemmas.Links2.Proofs.Knot.BlackboardFraming
import Canon.Lemmas.Links2.Proofs.Skein.VerticalField
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Vertical

/-!
# The vertically framed link of a link with immersed shadow

The proofs frame a link of `ℝ³` with immersed shadow by a constant vertical vector `(0, 0, c)` with
`c ≠ 0`.  For `c = 1` this is the framed link over the given link whose framing is the official
blackboard framing, and for every `c` it is isotopic to it.

## Main results

* `Published2.Links.Skein.spaceLinkEquiv_verticalLink_eq_iff`
* `Published2.Links.Skein.isotopicB_verticalLink`
-/

open Canon.Skein.SpaceBracket (isIsotopicVia_verticalLink verticalLink)

namespace Published2.Links.Skein

variable {L : Canon.Link} {h : ∀ i t, deriv (L.shadow i) t ≠ 0}
  {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) L.numComponents}

/-- **The vertically framed link has the blackboard framing.**  For every link `L` with immersed
shadow, an official framed link is the link `L` framed by the vertical unit vector exactly when its
underlying link is `L`, read in period `2π`, and its framing is the blackboard framing. -/
theorem spaceLinkEquiv_verticalLink_eq_iff :
    spaceLinkEquiv (verticalLink L h one_ne_zero) = ⟨L.numComponents, K⟩ ↔
      K.toLink = Knot.Link.ofPeriodOne L (Equiv.refl _) ∧ K.IsBlackboard := by
  have hv : (1 : ℝ) • Canon.Skein.vertical = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [Canon.Skein.vertical]
  constructor
  · intro e
    obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    exact ⟨rfl, fun i t => hv⟩
  · rintro ⟨hK, hb⟩
    refine congrArg (Sigma.mk _) (Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_)
    · rw [hK]
      rfl
    · exact hv.trans (hb i t).symm

/-- For every `c ≠ 0` the link `L` framed by the vector `(0, 0, c)` is isotopic, as a framed link,
to the official framed link over `L` with the blackboard framing. -/
theorem isotopicB_verticalLink {c : ℝ} (hc : c ≠ 0)
    (hK : K.toLink = Knot.Link.ofPeriodOne L (Equiv.refl _)) (hb : K.IsBlackboard) :
    K.IsotopicB (spaceLinkEquiv (verticalLink L h hc)).2 :=
  (BlackboardFraming.isotopicB_blackboard h (Equiv.refl _) hK hb).trans
    (Knot.FramedLink.isotopicB_ofPeriodOneFramed isIsotopicVia_verticalLink (Equiv.refl _))

end Published2.Links.Skein
