/-
The value of an algebra of foam homology on the empty link.
-/
import Canon.Lemmas.KhovanovStudies.EmptyLink.Basic
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam

/-!
# The homology of the empty link

An algebra of foam homology over a field has one line on the empty link, in the bidegree `(0, 0)`.
For `N ≥ 2` it has a class of bidegree `(0, N - 1)` on the round unknot, where the empty link has
none, so the two values differ.

## Main results

* `KhovanovStudies.EmptyLink.finrank_space`, `KhovanovStudies.EmptyLink.subsingleton_space`.
* `KhovanovStudies.EmptyLink.nontrivial_space_roundUnknot`.
* `KhovanovStudies.EmptyLink.not_linearEquiv_roundUnknot`.
-/

open scoped Manifold ContDiff
open Metric Lasagna FoamCat Knot Module

noncomputable section

namespace KhovanovStudies.EmptyLink

set_option maxSynthPendingDepth 3

variable {k : Type} [Field k] {N : ℕ} {A : Theory.{0} k N}

/-- The homology of the empty link is one line, in the bidegree `(0, 0)`. -/
theorem finrank_space (hA : IsFoamKhRAlgebra A) (p : ℤ × ℤ) :
    finrank k (A.space
      (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p) =
      if p = (0, 0) then 1 else 0 := by
  have hK : IsVerticalLink emptySphereLink RoundCircle.source.link :=
    isVerticalLink_empty RoundCircle.source.link rfl
  obtain ⟨eY, -, -⟩ := Theory.exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.source)
    (Y := RoundCircle.source) rfl rfl hK hK
  obtain ⟨w, hw, hw0, hwle, hwz⟩ := RoundCircle.exists_source_generator N k
  rw [(eY p).finrank_eq]
  split_ifs with hp
  · subst hp
    rw [show KhR.part N k RoundCircle.source.diagram (0, 0) = k ∙ w from
      le_antisymm hwle ((Submodule.span_singleton_le_iff_mem _ _).2 hw)]
    exact finrank_span_singleton hw0
  · rw [show KhR.part N k RoundCircle.source.diagram p = ⊥ from
      (Submodule.eq_bot_iff _).2 (hwz p hp)]
    exact finrank_bot k _

/-- The empty link has no class outside the bidegree `(0, 0)`. -/
theorem subsingleton_space (hA : IsFoamKhRAlgebra A) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    Subsingleton (A.space
      (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p) := by
  have hK : IsVerticalLink emptySphereLink RoundCircle.source.link :=
    isVerticalLink_empty RoundCircle.source.link rfl
  obtain ⟨eY, -, -⟩ := Theory.exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.source)
    (Y := RoundCircle.source) rfl rfl hK hK
  obtain ⟨w, -, -, -, hwz⟩ := RoundCircle.exists_source_generator N k
  have h : ∀ y, eY p y = 0 := fun y => Subtype.ext (hwz p hp _ (eY p y).2)
  exact ⟨fun x y => (eY p).injective ((h x).trans (h y).symm)⟩

/-- The round unknot has a class in the bidegree `(0, N - 1)`. -/
theorem nontrivial_space_roundUnknot (hA : IsFoamKhRAlgebra A) (hN : 0 < N) :
    Nontrivial (A.space roundUnknot (0, (N : ℤ) - 1)) := by
  obtain ⟨F, -, hsurj⟩ := RoundCircle.exists_death_map hN k
  obtain ⟨g, hg, hFg, -, -⟩ := RoundCircle.exists_target_generator F hsurj
  obtain ⟨eX, -, -⟩ := Theory.exists_equivs_of_isFoamKhRAlgebra hA (X := RoundCircle.target)
    (Y := RoundCircle.target) rfl rfl isVerticalLink_roundUnknot isVerticalLink_roundUnknot
  have hg0 : (⟨g, hg⟩ : KhR.part N k RoundCircle.target.diagram (0, (N : ℤ) - 1)) ≠ 0 :=
    fun h => hFg (by rw [show g = 0 from congrArg Subtype.val h, map_zero])
  exact ⟨⟨(eX _).symm ⟨g, hg⟩, 0, fun h => hg0 ((eX _).symm.map_eq_zero_iff.1 h)⟩⟩

/-- For `N ≥ 2` the empty link does not have the values of the round unknot. -/
theorem not_linearEquiv_roundUnknot (hA : IsFoamKhRAlgebra A) (hN : 2 ≤ N) :
    ¬ ∀ p : ℤ × ℤ, Nonempty (A.space
        (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) p ≃ₗ[k]
      A.space roundUnknot p) := by
  intro h
  obtain ⟨e⟩ := h (0, (N : ℤ) - 1)
  have := subsingleton_space hA (p := ((0 : ℤ), (N : ℤ) - 1))
    (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega)
  have := nontrivial_space_roundUnknot hA (by omega)
  exact not_subsingleton _ e.symm.toEquiv.subsingleton

end KhovanovStudies.EmptyLink

end
