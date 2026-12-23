/-
The hyperbolic structure of the Gaussian integers on the product of a torus and a line.
-/
import Canon.Lemmas.Hyperbolic.PuncturedPlaneTorus
import Canon.Published3.Hyperbolic.RankTwoCusp

/-!
# The quotient of hyperbolic 3-space by the Gaussian integers

The translations of the upper half-space by the Gaussian integers form the parabolic group of the
basis `1, i` of the complex numbers.  The proofs write its orbit space as the mapping torus of the
identity of the punctured plane.  Their homeomorphism carries the complete structure of the orbit
space to theirs, and on the rank-2 cusp it is the homeomorphism with the torus times a ray, followed
by an explicit map.

## Main results

* `Published3.Links.Hyperbolic.gaussianTranslations_eq_parabolicGroup`: the groups are equal.
* `Published3.Links.Hyperbolic.existsUnique_homeomorph`: the structures agree.
* `Published3.Links.Hyperbolic.cuspTorusHomeomorph_eq_of_rankTwoCuspHomeomorph_eq`: the
  homeomorphisms agree on the rank-2 cusp.
-/

namespace Published3.Links.Hyperbolic

open _root_.Hyperbolic Published3.Hyperbolic Real

/-- The group of the translations by the Gaussian integers is the parabolic group of the basis
`1, i` of the complex numbers. -/
theorem gaussianTranslations_eq_parabolicGroup :
    gaussianTranslations = parabolicGroup Complex.basisOneI := by
  simp [gaussianTranslations, parabolicGroup]

/-- A complete structure with the group `Γ` is given by a homeomorphism from the orbit space of `Γ`,
which sends the orbit of every point to its image. -/
private theorem exists_homeomorph_eq {M : Type*} [TopologicalSpace M] (S : CompleteStructure M)
    {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : S.Γ = Γ) (h₁) (h₂) :
    ∃ e : MulAction.orbitRel.Quotient Γ UpperHalfSpace ≃ₜ M,
      (∀ q : UpperHalfSpace, e (Quotient.mk _ q) = S.proj q) ∧ S = ⟨Γ, h₁, h₂, e.symm⟩ := by
  subst h
  exact ⟨S.homeomorph.symm, fun _ => rfl, rfl⟩

/-- The homeomorphism of the proofs, on the orbit space of the parabolic group of the basis `1, i`,
carries the complete structure of this orbit space to the one of the proofs. -/
theorem existsUnique_homeomorph :
    ∃! e : MulAction.orbitRel.Quotient (parabolicGroup Complex.basisOneI) UpperHalfSpace ≃ₜ
      MappingTorusB (Homeomorph.refl punctured),
      (∀ q : UpperHalfSpace, e (Quotient.mk _ q) = cuspTorusHomeomorph (Quotient.mk _ q)) ∧
        puncturedTorusStructure =
          { cuspStructure Complex.basisOneI with homeomorph := e.symm } := by
  obtain ⟨e, he, hS⟩ := exists_homeomorph_eq puncturedTorusStructure
    gaussianTranslations_eq_parabolicGroup (cuspStructure Complex.basisOneI).free
    (cuspStructure Complex.basisOneI).properlyDiscontinuous
  exact ⟨e, ⟨he, hS⟩, fun e' h => Homeomorph.ext fun x =>
    Quotient.inductionOn x fun q => (h.1 q).trans (he q).symm⟩

/-- The homeomorphism of the proofs on the rank-2 cusp: a point whose orbit is the pair of the class
of `z` and the height `t` is sent to the class of `(t exp (2πi Re z), Im z)`. -/
theorem cuspTorusHomeomorph_eq_of_rankTwoCuspHomeomorph_eq
    {p : unitHoroball Complex.basisOneI} {z : ℂ} {t : Set.Ici (1 : ℝ)}
    (h : rankTwoCuspHomeomorph Complex.basisOneI (Quotient.mk _ p) = (QuotientAddGroup.mk z, t)) :
    cuspTorusHomeomorph (Quotient.mk _ p.1) =
      MappingTorusB.mk _ (⟨t * Complex.exp (2 * π * z.re * Complex.I), mul_ne_zero
        (Complex.ofReal_ne_zero.2 (one_pos.trans_le t.2).ne') (Complex.exp_ne_zero _)⟩, z.im) := by
  let q : unitHoroball Complex.basisOneI :=
    ⟨UpperHalfSpace.mk z t (one_pos.trans_le t.2), t.2⟩
  have hq : (Quotient.mk _ p : RankTwoCusp Complex.basisOneI) = Quotient.mk _ q :=
    (rankTwoCuspHomeomorph Complex.basisOneI).injective h
  obtain ⟨g, hg⟩ := Quotient.exact hq
  refine (congrArg cuspTorusHomeomorph (Quotient.sound ⟨⟨g.1, ?_⟩, congrArg Subtype.val hg⟩)).trans
    (rfl : cuspTorusHomeomorph (Quotient.mk _ q.1) = _)
  rw [gaussianTranslations_eq_parabolicGroup]
  exact g.2

end Published3.Links.Hyperbolic
