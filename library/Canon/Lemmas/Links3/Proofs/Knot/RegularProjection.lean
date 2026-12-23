import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Links3.LinkProjection.PlaneDiagrams

/-!
# Regular projections of links: period one and period `2π`

Some proofs project links `Canon.Link` of period one to the plane `ℝ × ℝ`; the official projections
are those of links of period `2π` to the plane `EuclideanSpace ℝ (Fin 2)`. The two kinds of links
are the same by the change of parameter `t ↦ 2πt` (`Knot.Link.toPeriodOne`, which by
`Knot.Link.toPeriodOne_ofPeriodOne` reaches every link of period one), and under it the projected
curves, their double points and general position correspond.

## Main results

* `Published3.Links.RegularProjection.shadow_toPeriodOne`: the projected curves agree.
* `Published3.Links.RegularProjection.isDoublePoint_toPeriodOne_iff`: the double points agree.
* `Published3.Links.RegularProjection.isGeneric_toPeriodOne_iff`: a link is in general position
  exactly when its projection is regular.
-/

open scoped Manifold
open Real

namespace Published3.Links.RegularProjection

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- **Projected curves.** The shadow of a component of period one at the parameter `t` is the pair
of coordinates of the official shadow at the parameter `2πt`. -/
theorem shadow_toPeriodOne (i : Fin n) (t : ℝ) :
    L.toPeriodOne.shadow i t =
      (LinkProjection.shadow L i (2 * π * t) 0, LinkProjection.shadow L i (2 * π * t) 1) := by
  simp [Canon.Link.shadow, LinkProjection.shadow, Diagram.vertProj]

/-- **Double points.** A parameter of a link of period one is a double point exactly when the point
of the plane below it is an official multiple point of the projection. -/
theorem isDoublePoint_toPeriodOne_iff (i : Fin n) (t : ℝ) :
    L.toPeriodOne.IsDoublePoint (i, t) ↔
      LinkProjection.shadow L i (2 * π * t) ∈ LinkProjection.multiplePoints L := by
  have hsh : ∀ (j : Fin n) (s : ℝ), L.toPeriodOne.shadow j s = L.toPeriodOne.shadow i t ↔
      LinkProjection.shadow L j (2 * π * s) = LinkProjection.shadow L i (2 * π * t) := fun j s => by
    rw [shadow_toPeriodOne, shadow_toPeriodOne, ← Diagram.coordPairL_apply,
      ← Diagram.coordPairL_apply, Diagram.coordPairL_injective.eq_iff]
  rw [PlaneProjection.mem_multiplePoints_iff]
  constructor
  · rintro ⟨(q : Fin n × ℝ), -, hne, h⟩
    refine ⟨q.1, i, 2 * π * q.2, 2 * π * t, (hsh q.1 q.2).1 h, rfl,
      PlaneProjection.apply_ne_iff.2 fun h' => hne ?_⟩
    obtain ⟨hi, k, hk⟩ := Diagram.sameParam_two_pi_mul_iff_add.1 h'
    exact ⟨hi, -k, by push_cast; linarith⟩
  · rintro ⟨j₁, j₂, s₁, s₂, h₁, h₂, hne⟩
    obtain ⟨j, s, hs, hsne⟩ : ∃ (j : Fin n) (s : ℝ),
        LinkProjection.shadow L j s = LinkProjection.shadow L i (2 * π * t) ∧
          L j s ≠ L i (2 * π * t) := by
      by_cases h : L j₁ s₁ = L i (2 * π * t)
      · exact ⟨j₂, s₂, h₂, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨j₁, s₁, h₁, h⟩
    have hfr := Diagram.PlaneDiagram.link_apply_eq_of_sameParam L (Diagram.sameParam_fract j s)
    refine ⟨(j, Int.fract (s / (2 * π))), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_,
      (hsh j _).2 ((congrArg Diagram.vertProj hfr).trans hs)⟩
    rintro ⟨hji, k, hk⟩
    refine PlaneProjection.apply_ne_iff.1 (hfr.symm ▸ hsne)
      (Diagram.sameParam_two_pi_mul_iff_add.2 ⟨hji, -k, ?_⟩)
    change t = Int.fract (s / (2 * π)) + k at hk
    push_cast
    linarith

/-- **General position.** A link of period one is in general position exactly when its projection is
officially regular. -/
theorem isGeneric_toPeriodOne_iff :
    L.toPeriodOne.IsGeneric ↔ LinkProjection.IsRegular L :=
  Diagram.exists_isProjectionOf_iff_isGeneric.symm.trans
    PlaneProjection.isRegular_iff.symm

end Published3.Links.RegularProjection
