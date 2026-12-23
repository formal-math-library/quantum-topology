/-
The ratio of two realised extensions and twisted equivalences.
-/
import Canon.Lemmas.TensorCat.GradedExtension.RatioClass
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateCochain

/-!
# The ratio of two realised extensions

Two graded extensions that realise the same lift are in the ratio `ω` when the associativity
isomorphisms of suitable comparisons with the products of the lift differ by `ω`,
`TensorCat.RealisedExtension.HasRatio`.  Officially one extension is the other with the
associativity constraint multiplied by `ω` when there is a twisted equivalence,
`TensorCat.RealisedExtension.TwistEquiv`, for which `ω` is a normalised cocycle.  For a finite group
the twisted equivalences exist exactly for the normalised cocycles that are ratios, and all ratios
are the cocycles whose class is officially the twist of the one extension to the other.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w v₁ u₁

namespace Published2.Links.TensorCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G] [Finite G]
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- **Twisted equivalences and ratios.**  For a finite group `G` and every function `ω` there is a
twisted equivalence from `R` to `R'` with the twist `ω` exactly when `ω` is a normalised cocycle and
`R'` is in the ratio `ω` to `R`. -/
theorem nonempty_twistEquiv_iff (R R' : RealisedExtension S T) (ω : G → G → G → kˣ) :
    Nonempty (RealisedExtension.TwistEquiv ω R R') ↔
      IsNormalizedMulCocycle₃ ω ∧ R.HasRatio R' ω := by
  classical
  have key (h : IsNormalizedMulCocycle₃ ω) : IsUnitalCocycle ω :=
    ⟨h.1, h.map_one_fst, h.2, h.map_one_thd⟩
  exact ⟨fun ⟨t⟩ => ⟨t.isNormalised, t.hasRatio (key t.isNormalised)⟩,
    fun h => h.2.nonempty_twistEquiv (key h.1)⟩

/-- **Ratios and twists.**  Let the ground field be algebraically closed and the unit object of `C`
simple.  For a finite group `G` and every function `ω`, `R'` is in the ratio `ω` to `R` exactly when
`ω` is a cocycle and `R'` is officially the twist of `R` by the class of `ω`. -/
theorem hasRatio_iff_isTwist [IsAlgClosed k] [Simple (𝟙_ C.carrier)] (R R' : RealisedExtension S T)
    (ω : G → G → G → kˣ) :
    R.HasRatio R' ω ↔ ∃ hω : IsMulCocycle₃B ω,
      RealisedExtension.IsTwist (π (unitsModule k G) 3 (mkCocycle₃ ω hω)) R R' := by
  obtain ⟨ω₀, hω₀, h₀⟩ := R.exists_hasRatio R'
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := h₀.exists_eq_mul_coboundary h
    have hω : IsMulCocycle₃B ω := by
      rw [show ω = fun g h l => _ from funext fun g => funext fun h => funext fun l => hψ g h l]
      exact hω₀.mul_coboundary ψ
    exact ⟨hω, RealisedExtension.isTwist_iff_ratioClass_eq.2 (h.ratioClass_eq hω)⟩
  · rintro ⟨hω, h⟩
    have e := (h₀.ratioClass_eq hω₀).symm.trans (RealisedExtension.isTwist_iff_ratioClass_eq.1 h)
    obtain ⟨ψ, hψ⟩ := (π_mkCocycle₃_eq_iff hω₀ hω).1 e
    rw [show ω = fun g h l => _ from funext fun g => funext fun h => funext fun l => hψ g h l]
    exact h₀.mul_coboundary ψ

end Published2.Links.TensorCat
