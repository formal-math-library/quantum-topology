/-
The cusp of the Gaussian integers: the model used in the proofs and the official cusps.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.LatticeCusp
import Canon.Published2.Cusp.Translations

/-!
# The lattice cusp

The proofs use one model of a cusp of a hyperbolic manifold, the quotient of a horoball by the
translations by the Gaussian integers, written as the product of a torus and the interval `[0, 1)`
(`Canon.LatticeCusp`).  Officially every additive group `L` of complex numbers gives a group of
translations and a cusp.  The model is the case of the Gaussian integers.

## Main results

* `Published2.Links.Cusp.lattice_eq`: the groups of translations agree.
* `Published2.Links.Cusp.exists_homeomorph_cuspModel`: the cusps are homeomorphic.
-/

noncomputable section

namespace Published2.Links.Cusp

open Canon.LatticeCusp Hyperbolic

/-- The additive group of the Gaussian integers in the complex numbers. -/
abbrev gaussian : AddSubgroup ℂ := GaussianInt.toComplex.toAddMonoidHom.range

/-- **The group.**  The group of lattice translations in the sense of the proofs is the official
group of the translations by the Gaussian integers; points of hyperbolic space in the two models are
identified by their coordinates. -/
theorem lattice_eq : lattice = otherGroup (Published2.Cusp.translations gaussian) := by
  have key : ∀ (m n : ℤ) (p : UpperHalfSpace), latticeMap (.ofAdd (m, n)) p.toOther =
      (UpperHalfSpace.shift (GaussianInt.toComplex ⟨m, n⟩) p).toOther := fun m n p => by
    have : GaussianInt.toComplex ⟨m, n⟩ = ⟨m, n⟩ := Complex.ext (by simp) (by simp)
    rw [UpperHalfSpace.toOther_shift, this]
    rfl
  ext γ
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨isometryGroupEquiv.symm (latticeMap v),
      ⟨_, ⟨⟨v.toAdd.1, v.toAdd.2⟩, rfl⟩, fun p => UpperHalfSpace.toOther.injective ?_⟩,
      isometryGroupEquiv.apply_symm_apply _⟩
    rw [← isometryGroupEquiv_apply, MulEquiv.apply_symm_apply]
    exact key _ _ p
  · rintro ⟨δ, ⟨_, ⟨w, rfl⟩, h⟩, rfl⟩
    refine ⟨.ofAdd (w.re, w.im), IsometryEquiv.ext fun q => ?_⟩
    obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
    refine (key w.re w.im p).trans ?_
    show _ = isometryGroupEquiv δ p.toOther
    rw [isometryGroupEquiv_apply, h]
    rfl

/-- The orbit space of the translations by the Gaussian integers is the interior of the model. -/
theorem exists_homeomorph_inner :
    ∃ Ψ : MulAction.orbitRel.Quotient (Published2.Cusp.translations gaussian) UpperHalfSpace ≃ₜ
      inner, ∀ p : UpperHalfSpace, Ψ (Quotient.mk _ p) = project p.toOther := by
  have h : ∃ Φ : MulAction.orbitRel.Quotient (otherGroup (Published2.Cusp.translations gaussian))
      Canon.UpperHalfSpace3 ≃ₜ inner, ∀ p, Φ (Quotient.mk _ p) = project p := by
    rw [← lattice_eq]
    exact ⟨structureMap.symm, structureMap_symm_mk⟩
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨(otherQuotientHomeomorph _).trans Φ, fun p => hΦ _⟩

/-- **The cusp.**  The official cusp of the Gaussian integers is homeomorphic to the model of the
proofs.  The class of the point `(x + i y, t)`, `t ≥ 1`, goes to the point of the torus with the
angles `2 π x` and `2 π y` and to the number `(t - 1) / (t + 1)`; so the quotient of the horosphere
of height one goes to the boundary torus. -/
theorem exists_homeomorph_cuspModel :
    ∃ e : Published2.Cusp.horoballQuotient gaussian ≃ₜ CuspModel,
      ∀ (p : UpperHalfSpace) (hp : 1 ≤ p.t),
        (e ⟨Quotient.mk _ p, p, hp, rfl⟩).1 =
          (Circle.exp (2 * Real.pi * p.z.re), Circle.exp (2 * Real.pi * p.z.im)) ∧
        ((e ⟨Quotient.mk _ p, p, hp, rfl⟩).2 : ℝ) = (p.t - 1) / (p.t + 1) := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_inner
  have h1 : ∀ x, x ∈ Published2.Cusp.horoballQuotient gaussian ↔ ((Ψ x).1.2 : ℝ) ≤ 1 / 2 := by
    have h2 : ∀ p : UpperHalfSpace, ((project p.toOther).1.2 : ℝ) ≤ 1 / 2 ↔ 1 ≤ p.t := fun p => by
      show 1 / (1 + p.t) ≤ 1 / 2 ↔ _
      rw [one_div_le_one_div (by linarith [p.t_pos]) two_pos]
      constructor <;> intro <;> linarith
    refine fun x => ⟨?_, fun h => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      rw [hΨ, h2]
      exact hp
    · induction x using Quotient.inductionOn with | _ p
      exact ⟨p, (h2 p).1 (hΨ p ▸ h), rfl⟩
  let e : Published2.Cusp.horoballQuotient gaussian ≃ₜ CuspModel :=
    { toFun x := ((Ψ x).1.1, ⟨1 - 2 * ((Ψ x).1.2 : ℝ), by linarith [(h1 x).1 x.2], by
        have : (0 : ℝ) < (Ψ x).1.2 := (Ψ x).2
        linarith⟩)
      invFun y := ⟨Ψ.symm ⟨(y.1, ⟨(1 - (y.2 : ℝ)) / 2, by linarith [y.2.2.2], by
        linarith [y.2.2.1]⟩), show (0 : ℝ) < (1 - (y.2 : ℝ)) / 2 by linarith [y.2.2.2]⟩,
          (h1 _).2 (by
            rw [Homeomorph.apply_symm_apply]
            show (1 - (y.2 : ℝ)) / 2 ≤ 1 / 2
            linarith [y.2.2.1])⟩
      left_inv x := by
        refine Subtype.ext (Ψ.injective ?_)
        rw [Homeomorph.apply_symm_apply]
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        simp
      right_inv y := by
        refine Prod.ext (by simp) (Subtype.ext ?_)
        show 1 - 2 * ((Ψ (Ψ.symm _)).1.2 : ℝ) = y.2
        rw [Homeomorph.apply_symm_apply]
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e, fun p hp => ⟨?_, ?_⟩⟩
  · show (Ψ (Quotient.mk _ p)).1.1 = _
    rw [hΨ]
    rfl
  · show 1 - 2 * ((Ψ (Quotient.mk _ p)).1.2 : ℝ) = _
    rw [hΨ]
    show 1 - 2 * (1 / (1 + p.t)) = _
    have := p.t_pos
    field_simp
    ring

end Published2.Links.Cusp
