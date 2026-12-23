import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Automorphisms of a finite cover

A reduced scheme has only finitely many automorphisms over another one, if it is finite over a
dense open part of it.

## Main results

* `FurtherNotions.StableMap.finite_algHom`: a reduced finite algebra has finitely many endomorphisms.
* `FurtherNotions.StableMap.finite_automorphisms`.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace FurtherNotions.StableMap

section Algebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsReduced A] [IsNoetherianRing A]

/-- A monic polynomial has finitely many roots in a reduced Noetherian ring. -/
theorem finite_roots {p : Polynomial R} (hp : p.Monic) :
    {x : A | Polynomial.aeval x p = 0}.Finite := by
  classical
  let F : A → ∀ 𝔭 : minimalPrimes A, A ⧸ 𝔭.1 := fun x 𝔭 => Ideal.Quotient.mk 𝔭.1 x
  have hF : Function.Injective F := fun x y h => by
    refine sub_eq_zero.1 ((nilradical_eq_zero A).le ?_)
    rw [nilradical, ← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 fun {𝔭} h𝔭 => Ideal.Quotient.eq.1 (congrFun h ⟨𝔭, h𝔭⟩)
  have := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  refine Set.Finite.of_finite_image (f := F) ((Set.Finite.pi (t := fun 𝔭 : minimalPrimes A =>
    {x : A ⧸ 𝔭.1 | Polynomial.aeval x p = 0}) fun 𝔭 => ?_).subset ?_) hF.injOn
  · have := 𝔭.2.1.1
    refine ((p.aroots (A ⧸ 𝔭.1)).toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots']
    exact ⟨(hp.map _).ne_zero, hx⟩
  · rintro _ ⟨x, hx, rfl⟩ 𝔭 -
    change Polynomial.aeval (Ideal.Quotient.mkₐ R 𝔭.1 x) p = 0
    rw [Polynomial.aeval_algHom_apply, show Polynomial.aeval x p = 0 from hx, map_zero]

/-- A reduced algebra that is a finite module has finitely many endomorphisms. -/
theorem finite_algHom [Module.Finite R A] : Finite (A →ₐ[R] A) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := A)
  have hfin : ∀ a : A, {x : A | Polynomial.aeval x (minpoly R a) = 0}.Finite := fun a =>
    finite_roots (minpoly.monic (Algebra.IsIntegral.isIntegral a))
  have := fun a => (hfin a).to_subtype
  refine Finite.of_injective (fun (f : A →ₐ[R] A) (a : s) =>
    (⟨f a, by simp [Polynomial.aeval_algHom_apply]⟩ :
      {x : A | Polynomial.aeval x (minpoly R (a : A)) = 0})) fun f g h => ?_
  refine AlgHom.ext_of_adjoin_eq_top hs fun a ha => ?_
  exact congrArg Subtype.val (congrFun h ⟨a, ha⟩)

end Algebra

/-- **A reduced separated scheme has finitely many automorphisms over another one** if it is finite
over an open part with dense preimage. -/
theorem finite_automorphisms {C S : Scheme.{u}} (φ : C ⟶ S) [IsReduced C] [C.IsSeparated]
    {V : S.Opens} (hV : IsAffineOpen (φ ⁻¹ᵁ V)) (hfin : (φ.app V).hom.Finite)
    [IsNoetherianRing Γ(C, φ ⁻¹ᵁ V)] (hd : Dense (φ ⁻¹ᵁ V : Set C)) :
    Finite {e : C ≅ C // e.hom ≫ φ = φ} := by
  algebraize [(φ.app V).hom]
  have hle (e : {e : C ≅ C // e.hom ≫ φ = φ}) : φ ⁻¹ᵁ V ≤ e.1.hom ⁻¹ᵁ φ ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, e.2]
  have hd' : IsDominant hV.fromSpec := ⟨by
    rw [DenseRange, hV.range_fromSpec]
    exact hd⟩
  have := finite_algHom (R := Γ(S, V)) (A := Γ(C, φ ⁻¹ᵁ V))
  refine Finite.of_injective (fun e => ({ (e.1.hom.appLE _ _ (hle e)).hom with
    commutes' := fun r => ?_ } : Γ(C, φ ⁻¹ᵁ V) →ₐ[Γ(S, V)] Γ(C, φ ⁻¹ᵁ V))) fun e e' h => ?_
  · have := Scheme.Hom.appLE_comp_appLE e.1.hom φ V (φ ⁻¹ᵁ V) (φ ⁻¹ᵁ V) le_rfl (hle e)
    simp only [e.2, ← Scheme.Hom.app_eq_appLE] at this
    exact ConcreteCategory.congr_hom this r
  · refine Subtype.ext (Iso.ext (ext_of_isDominant (ι := hV.fromSpec) ?_))
    have : e.1.hom.appLE _ _ (hle e) = e'.1.hom.appLE _ _ (hle e') :=
      CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
    rw [← hV.SpecMap_appLE_fromSpec _ hV (hle e), ← hV.SpecMap_appLE_fromSpec _ hV (hle e'), this]

end FurtherNotions.StableMap
