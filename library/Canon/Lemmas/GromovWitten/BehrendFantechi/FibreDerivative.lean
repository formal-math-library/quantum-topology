/-
Étale coordinates of a family of curves are coordinates of the fibres.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.FamilyPoints
import Canon.Lemmas.GromovWitten.PointSurface.EtaleCoordinate
import Canon.Lemmas.GromovWitten.PointSurface.SphereMap
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Étale coordinates on the fibres of a family

Let `V` be an affine part of the total space of a family over `Spec A` and `T` a function by which
it is étale over the affine line over the base.  On each fibre `T` is an étale coordinate again.  So
the points of the fibres in `V` are no nodes, and `T` is a local coordinate of the fibres.

## Main results

* `AlgebraicGeometry.Scheme.Modules.etale_of_isPullback`: étale coordinates of pull backs.
* `GromovWitten.IsPointSurface.deriv_fibre_ne_zero`: the derivative of `T` on a fibre.
* `GromovWitten.IsPointSurface.notMem_branches_fibre`: the points of a fibre in `V` are no nodes.
-/

open CategoryTheory AlgebraicGeometry Filter StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory.AnalyticPoints (map map_mem_pointsIn)
open FurtherNotions.StableMap (HasAxesChart)
open StatementNotions.SchemePoints

/-- An étale coordinate of a family is one on the pull backs of the family. -/
theorem AlgebraicGeometry.Scheme.Modules.etale_of_isPullback {A A' : CommRingCat} {X X' : Scheme}
    {f : X ⟶ Spec A} {f' : X' ⟶ Spec A'} {c : X' ⟶ X} {p : A ⟶ A'}
    (H : IsPullback c f' f (Spec.map p)) {V : X.Opens} (hV : IsAffineOpen V) {T : Γ(X, V)}
    (hT : (Polynomial.eval₂RingHom (baseToSections f V).hom T).Etale) :
    (Polynomial.eval₂RingHom (baseToSections f' (c ⁻¹ᵁ V)).hom (c.app V T)).Etale := by
  have h1 : IsPushout (f.appLE ⊤ V le_top) ((Spec.map p).appLE ⊤ ⊤ le_top)
      (c.appLE V (c ⁻¹ᵁ V) le_rfl) (f'.appLE ⊤ (c ⁻¹ᵁ V) le_top) :=
    (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := V) (UY := c ⁻¹ᵁ V) le_top le_top
      (by simp)).1 (isIso_pushoutSection_of_isAffineOpen H le_top le_top (by simp)
        (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have h2 : IsPushout (baseToSections f V) p (c.app V) (baseToSections f' (c ⁻¹ᵁ V)) := by
    refine h1.of_iso (ΓSpecIso A) (.refl _) (ΓSpecIso A') (.refl _) ?_ ?_ ?_ ?_
    · simp [baseToSections, Scheme.Hom.appLE]
    · exact (congrArg (· ≫ _) (Spec.map p).app_eq_appLE.symm).trans (ΓSpecIso_naturality p)
    · simp [Scheme.Hom.appLE]
    · simp [baseToSections, Scheme.Hom.appLE]
  algebraize [p.hom, Polynomial.mapRingHom p.hom]
  let φ : CommRingCat.of (Polynomial A) ⟶ Γ(X, V) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (baseToSections f V).hom T)
  let φ' : CommRingCat.of (Polynomial A') ⟶ Γ(X', c ⁻¹ᵁ V) :=
    CommRingCat.ofHom (Polynomial.eval₂RingHom (baseToSections f' (c ⁻¹ᵁ V)).hom (c.app V T))
  have h3 : CommRingCat.ofHom (algebraMap A (Polynomial A)) ≫ φ = baseToSections f V :=
    CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.eval₂_C _ _)
  have h4 : CommRingCat.ofHom (algebraMap A' (Polynomial A')) ≫ φ' =
      baseToSections f' (c ⁻¹ᵁ V) :=
    CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.eval₂_C _ _)
  have h5 : IsPushout φ (CommRingCat.ofHom (Polynomial.mapRingHom p.hom)) (c.app V) φ' := by
    refine .of_left (v₁₁ := p) (by rw [h3, h4]; exact h2) ?_
      (CommRingCat.isPushout_of_isPushout A (Polynomial A) A' (Polynomial A'))
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun r => ?_) ?_)
    · simpa [φ, φ'] using congr($(h2.w).hom r)
    · simp [φ, φ']
  exact (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.Etale.isStableUnderBaseChange).of_isPushout h5.flip hT

namespace GromovWitten.IsPointSurface

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {V : C.Opens} {T : Γ(C, V)} {p : A →ₐ[ℂ] ℂ} {F : Over (Spec (CommRingCat.of ℂ))} [IsProper F.hom]
  {c : F.left ⟶ C} {n : ℕ} {N : NodalCurve n} {q : N.carrier → analyticPoints F} {y : N.carrier}

/-- **The points of a fibre with an étale coordinate are no nodes.** -/
theorem notMem_branches_fibre (h : IsPointSurface N q) (hF : ∀ x, HasAxesChart F.hom x)
    (H : IsPullback c F.hom π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ)))) (hV : IsAffineOpen V)
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections π V).hom T).Etale)
    (hy : map (fibreInclusion H) (q y) ∈ pointsIn (X := totalSpace π) V) :
    y ∉ RiemannSurface.branches N.node := by
  have : IsAffineHom c := MorphismProperty.of_isPullback H.flip (isAffineHom_of_isAffine _)
  exact h.notMem_branches_of_etale hF (hV.preimage c)
    (Scheme.Modules.etale_of_isPullback H hV hT)
    ((map_mem_pointsIn (X := F) (f := (fibreInclusion H : F ⟶ totalSpace π))).1 hy)

/-- **An étale coordinate of a family is a coordinate of the fibres.** -/
theorem deriv_fibre_ne_zero (h : IsPointSurface N q) (hF : ∀ x, HasAxesChart F.hom x)
    (H : IsPullback c F.hom π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ)))) (hV : IsAffineOpen V)
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections π V).hom T).Etale)
    (hy : map (fibreInclusion H) (q y) ∈ pointsIn (X := totalSpace π) V) :
    deriv ((fun z => evalOrZero T (map (fibreInclusion H) (q z))) ∘ (chartAt ℂ y).symm)
      (chartAt ℂ y y) ≠ 0 := by
  have : IsAffineHom c := MorphismProperty.of_isPullback H.flip (isAffineHom_of_isAffine _)
  have hy' : q y ∈ pointsIn (c ⁻¹ᵁ V) :=
    (map_mem_pointsIn (X := F) (f := (fibreInclusion H : F ⟶ totalSpace π))).1 hy
  refine fun h0 => h.deriv_evalOrZero_ne_zero hF (hV.preimage c)
    (Scheme.Modules.etale_of_isPullback H hV hT) hy' ?_
  refine (EventuallyEq.deriv_eq ?_).trans h0
  filter_upwards [((chartAt ℂ y).tendsto_symm (mem_chart_source ℂ y)).eventually
    ((h.isOpen_preimage_and_finite hF _).1.mem_nhds hy')] with z hz
  exact (evalOrZero_map (fibreInclusion H) T (map_mem_pointsIn.2 hz)).symm

end GromovWitten.IsPointSurface
