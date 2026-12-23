import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Links3.Proofs.Skein.SurfaceCurves
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.KnotCurve

/-!
# The Chebyshev–Frobenius homomorphism

`Canon.IsChebyshevFrobenius` asks of a homomorphism between the skein algebras of a surface that it
send every simple closed curve `γ` to `T_N(γ)`, where `N` is the order of `ζ ^ 4` for the root of
unity `ζ` of the target and the source has the parameter `ζ ^ N²`. `Skein.IsChebyshevFrobenius`
asks of a linear map of skein modules that it thread `T_N` along every component of every framed
link. On every oriented surface, with or without boundary and corners, the isomorphism of the two
versions of the skein algebra carries the one property to the other.

## Main results

* `Published.Links.Skein.isChebyshevThreading_iff`: the condition on the simple closed curves.
* `Published.Links.Skein.isChebyshevFrobenius_iff`: the two notions agree over the complex numbers.
-/

open Polynomial Skein
open Published2.Links.SkeinBoundary (algebraEquiv algebraEquiv_skein)
open Published3.Links.SurfaceCurve (range_ofLink_zero carrier_single)
open scoped Manifold ContDiff

namespace Published.Links.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] (o : Manifold.Orientation I F) (hF : Module.finrank ℝ E = 2)

/-- A homomorphism `Ch` satisfies `Canon.IsChebyshevThreading m Ch` exactly when the corresponding
homomorphism sends the class `Skein.curveClass` of each knot in the surface, a simple closed curve
that may meet the boundary, to `T_m` of it. -/
theorem isChebyshevThreading_iff {R : Type*} [CommRing R] {ε ζ : Rˣ} (m : ℕ)
    (Ch : Canon.SkeinAlgebra o.toOther R ε →ₐ[R] Canon.SkeinAlgebra o.toOther R ζ) :
    Canon.IsChebyshevThreading m Ch ↔ ∀ K : Knot.Link I F 1,
      (algebraEquiv o hF R ε).arrowCongr (algebraEquiv o hF R ζ) Ch (curveClass o R ε K.carrier) =
        aeval (curveClass o R ζ K.carrier) (Chebyshev.C R m) := by
  have key (γ : Canon.SimpleClosedCurve I F) :
      Ch (γ.skein o.toOther R ε) = aeval (γ.skein o.toOther R ζ) (Chebyshev.C R m) ↔
        (algebraEquiv o hF R ε).arrowCongr (algebraEquiv o hF R ζ) Ch
            (curveClass o R ε γ.range) =
          aeval (curveClass o R ζ γ.range) (Chebyshev.C R m) := by
    rw [← algebraEquiv_skein o hF R ε, ← algebraEquiv_skein o hF R ζ, aeval_algHom_apply,
      ← (algebraEquiv o hF R ζ).injective.eq_iff]
    simp [AlgEquiv.arrowCongr]
  refine ⟨fun h K => ?_, fun h γ => (key γ).2 ?_⟩
  · rw [← range_ofLink_zero]
    exact (key _).1 (h _)
  · rw [← carrier_single]
    exact h _

/-- Over any commutative ring the two notions agree as soon as some linear map `f₀` between the
official skein algebras threads `T_N` along every framed link. -/
theorem isChebyshevFrobenius_iff_of_exists {R : Type*} [CommRing R] {ε ζ : Rˣ}
    (h₀ : ∃ f₀ : SkeinAlgebra o R ε →ₗ[R] SkeinAlgebra o R ζ,
      IsChebyshevFrobenius (orderOf (ζ ^ 4)) f₀)
    (Ch : Canon.SkeinAlgebra o.toOther R ε →ₐ[R] Canon.SkeinAlgebra o.toOther R ζ) :
    Canon.IsChebyshevFrobenius Ch ↔
      IsOfFinOrder ζ ∧ ε = ζ ^ orderOf (ζ ^ 4) ^ 2 ∧ IsChebyshevFrobenius (orderOf (ζ ^ 4))
        ((algebraEquiv o hF R ε).arrowCongr (algebraEquiv o hF R ζ) Ch).toLinearMap := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [isChebyshevThreading_iff o hF]
  refine ⟨fun h => ?_, fun h => h.map_curveClass_carrier⟩
  obtain ⟨f₀, hf₀⟩ := h₀
  let Ch₀ : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ := AlgHom.ofLinearMap f₀
    (map_one_of_map_mk_eq_thread _ f₀ hf₀) (map_mul_of_map_mk_eq_thread _ f₀ hf₀)
  rwa [KCF.algHom_eq_of_isChebyshevFrobenius_of_carrier (Ch := Ch₀) hF hf₀ fun K _ => h K]

/-- **The Chebyshev–Frobenius homomorphism.** Over the complex numbers, let `Ch` be a homomorphism
of algebras from the skein algebra of a surface at `ε` to the one at `ζ`. Then
`Canon.IsChebyshevFrobenius Ch` holds exactly when `ζ` is a root of unity, `ε = ζ ^ N²` for the
order `N` of `ζ ^ 4`, and the corresponding map `f` of skein modules satisfies
`Skein.IsChebyshevFrobenius N f`. -/
theorem isChebyshevFrobenius_iff {ε ζ : ℂˣ}
    (Ch : Canon.SkeinAlgebra o.toOther ℂ ε →ₐ[ℂ] Canon.SkeinAlgebra o.toOther ℂ ζ) :
    Canon.IsChebyshevFrobenius Ch ↔
      IsOfFinOrder ζ ∧ ε = ζ ^ orderOf (ζ ^ 4) ^ 2 ∧ IsChebyshevFrobenius (orderOf (ζ ^ 4))
        ((algebraEquiv o hF ℂ ε).arrowCongr (algebraEquiv o hF ℂ ζ) Ch).toLinearMap := by
  by_cases h : IsOfFinOrder ζ ∧ ε = ζ ^ orderOf (ζ ^ 4) ^ 2
  · obtain ⟨hζ, rfl⟩ := h
    obtain ⟨Ch₀, hCh₀⟩ := KCF.exists_algHom_isChebyshevFrobenius hF o ζ
      hζ.pow.orderOf_pos (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (ζ ^ 4)))
    exact isChebyshevFrobenius_iff_of_exists o hF ⟨_, hCh₀⟩ Ch
  · exact iff_of_false (fun h' => h ⟨h'.1, h'.2.1⟩) fun h' => h ⟨h'.1, h'.2.1⟩

end Published.Links.Skein
