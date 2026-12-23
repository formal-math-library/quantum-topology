/-
The Weil–Petersson form is unique, natural, and changes its sign with the orientation.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Reflection
import Canon.Lemmas.FurtherNotions.WeilPetersson.Unique
import Canon.FurtherNotions.WeilPetersson.Form

/-!
# Properties of the Weil–Petersson form

On a punctured surface at most one form at a point is the pullback of the Weil–Petersson form: the
choices of the covering and of the dual quadratic differentials in its definition do not matter.
The form of the opposite orientation is the negative, and pullbacks compose.

## Main results

* `FurtherNotions.WeilPetersson.IsForm.unique`: uniqueness.
* `FurtherNotions.WeilPetersson.IsForm.neg`: the opposite orientation.
* `FurtherNotions.WeilPetersson.IsForm.comp`: the pullback by a composite.
-/

open UpperHalfPlane Teichmuller
open scoped ComplexConjugate

namespace FurtherNotions.WeilPetersson

/-- **The Weil–Petersson form is unique.** -/
theorem IsForm.unique {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
    {g n : ℕ} (hι : Surface.IsPuncturedSurface ι g n) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {o : Set (OpenPartialHomeomorph S ℂ)} {X : V → FiniteAreaSpace S} {y : V}
    {ω ω' : V → V → ℝ} (h : IsForm o X y ω) (h' : IsForm o X y ω') : ω = ω' := by
  obtain ⟨ho, p, hp, ψ, hpX, hop, hψ, hω⟩ := h
  obtain ⟨-, q, hq, ψ', hqX, hoq, hψ', hω'⟩ := h'
  funext v w
  rw [hω, hω', coMetric_eq_of_isDual ho.1 hι (hpX.trans hqX.symm) hop hoq (hψ w) (hψ v) (hψ' w)
    (hψ' v)]

variable {S : Type*} [TopologicalSpace S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {o : Set (OpenPartialHomeomorph S ℂ)} {X : V → FiniteAreaSpace S} {ω : V → V → ℝ}

/-- **The form of the opposite orientation** is the negative of the Weil–Petersson form. -/
theorem IsForm.neg {y : V} (h : IsForm o X y ω) :
    IsForm ((·.transHomeomorph Complex.conjCLE.toHomeomorph) '' o) X y fun v w => -ω v w := by
  obtain ⟨⟨hcov, hori⟩, p, hp, ψ, hpX, hop, hψ, hω⟩ := h
  choose ψ' hψ' using fun v => exists_quadraticDifferential_mirror (p := p) rfl (ψ v)
  refine ⟨⟨fun x => ?_, ?_⟩, p ∘ mirror, hp.comp_mirror, fun v => -ψ' v,
    (FiniteAreaSpace.mk_comp_mirror hp).trans hpX, ?_, fun v => (hψ v).reflect hp (hψ' v),
    fun v w => ?_⟩
  · obtain ⟨e, he, hx⟩ := hcov x
    exact ⟨_, ⟨e, he, rfl⟩, hx⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx
    exact (hori e he e' he' x hx).conj Complex.conjCLE
  · rintro _ ⟨e, he, rfl⟩ z hz
    have h1 := (hop e he (mirror z) hz).conj (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))
    have hz' : (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)) (mirror z : ℂ) = z := by
      simp [coe_mirror]
    rw [hz'] at h1
    have h2 := (Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_neg _) (by simp)
      (.of_forall fun w => continuous_neg.continuousAt)).comp h1
    refine h2.congr ?_
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    change - -conj (e (p (ofComplex (-conj w)))) = conj (e (p (mirror (ofComplex w))))
    rw [neg_neg, mirror_ofComplex hw]
  · beta_reduce
    have h : coMetric (p ∘ mirror) (-ψ' w) (-ψ' v) = coMetric (p ∘ mirror) (ψ' w) (ψ' v) := by
      simp [coMetric]
    rw [h, hω, coMetric_mirror hp (hψ' w) (hψ' v), Complex.conj_im]

/-- **Pullbacks compose**: along a differentiable map `f` the form is pulled back by its derivative,
where the lengths of closed curves are differentiable. -/
theorem IsForm.comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {f : U → V}
    {f' : U →L[ℝ] V} {y : U} (hf : HasFDerivAt f f' y)
    (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) (f y))
    (h : IsForm o X (f y) ω) : IsForm o (X ∘ f) y fun v w => ω (f' v) (f' w) := by
  obtain ⟨ho, p, hp, ψ, hpX, hop, hψ, hω⟩ := h
  refine ⟨ho, p, hp, fun v => ψ (f' v), hpX, hop, fun v => ?_, fun v w => hω _ _⟩
  obtain ⟨W, ⟨hX', hd, hb, hi, hl⟩, hpair⟩ := hψ (f' v)
  refine ⟨W, ⟨hX', hd, hb, hi, fun c g L hL hc => ?_⟩, hpair⟩
  rw [(hl c g L hL hc).unique ((hX c).hasFDerivAt.hasLineDerivAt (f' v))]
  exact ((hX c).hasFDerivAt.comp y hf).hasLineDerivAt v

end FurtherNotions.WeilPetersson
