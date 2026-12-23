/-
Surfaces with circles on both sides as chains of open surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.PrecappingUnion
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.OpenComparison
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Annuli at the incoming circles, in the category of chains on moduli spaces

Composition with annuli on both sides identifies the chains on the moduli spaces of surfaces with
circles with those of open surfaces whose new boundaries are alone on their boundary circles.

## Main results

* `FurtherNotions.OpenClosedModuli.IsAnnulusChain.union`: unions of annuli.
* `FurtherNotions.OpenClosedModuli.IsAnnulusChain.exists_isHomologyIso`: the quasi-isomorphism.
* `FurtherNotions.OpenClosedModuli.IsAnnulusChain.mem_range`: **gluing annuli to the incoming circles**
  is injective on homology.
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension Set
open StatementNotions.OpenModuli OrientedSimplicialSet

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCapping (IsCapChain IsCapPart exists_isCapChain_isCaps isCapPart_ends)

variable {K : Type u} [Field K] {d : ℤ} {L : Type u} {α α' β : OpenClosedBoundary L}
  {γ γ' δ : OpenBoundary L} {I : Set (Fin γ.1.numOpen)} {I' : Set (Fin γ'.1.numOpen)}
  {J : Set (Fin δ.1.numOpen)} {x : SurfaceChains (det K d γ.1 α)}
  {x' : SurfaceChains (det K d γ'.1 α')} {y : SurfaceChains (det K d β δ.1)}

/-- Unions of surfaces that turn open boundaries into incoming circles. -/
theorem IsAnnulusChain.union (h : IsAnnulusChain I x) (h' : IsAnnulusChain I' x') :
    IsAnnulusChain (γ := γ.union γ') (unionRims I I')
      (union K d γ.1 α γ'.1 α' x x') := by
  obtain ⟨a, e, g, ha, rfl, hx⟩ := h
  obtain ⟨a', e', g', ha', rfl, hx'⟩ := h'
  obtain ⟨z, hz⟩ := OrientedFamily.exists_isUnion a a'
  obtain ⟨e'', g'', h, hr⟩ := ha.union ha' hz.choose_spec.choose_spec.choose
  refine ⟨z, e'', g'', h, hr, ?_⟩
  rw [classEquiv_union, hx, hx']
  refine (OrientedPairing.cross_vertex_right _ a.cls a'.cls (𝟙 _)).trans ?_
  refine congrArg _ ((congrArg (((surfaceCategory L).union γ.1 α γ'.1 α').toFun 0
    a.cls) ?_).trans (OrientedFamily.union_cls hz))
  exact CategoryTheory.Functor.map_id_apply _ _ _

variable [CharZero K]

/-- **Open boundaries in place of circles** on both sides give a quasi-isomorphism to the chains on
the moduli spaces of open surfaces whose new boundaries are alone on their boundary circles. -/
theorem IsAnnulusChain.exists_isHomologyIso (hx : IsAnnulusChain I x) (hy : IsCapChain J y) :
    ∃ r : SurfaceChains (det K d α β) →ₗ[K] ((endsPart I J).projection K d).image.carrier,
      (∀ f, (r f).1 = SurfaceChains.equiv K d γ δ
        (comp K d γ.1 β δ.1 y (comp K d γ.1 α β f x))) ∧
      IsHomologyIso (SurfaceChains.boundary (det K d α β))
        (GComplex.koszul K (β.numClosed * d) • ((endsPart I J).projection K d).image.d) r := by
  obtain ⟨w, e₀, g₀, hw, rfl, hv⟩ := hx
  obtain ⟨a, e, g, ha, rfl, hu⟩ := hy
  obtain ⟨r, hr, hq⟩ := IsCapPart.exists_isHomologyIso (K := K) (d := d) (w := w) (a := a)
    (k := β.numClosed * d) (isCapPart_ends e₀ e) hw ha ⟨-(β.numClosed * d), by
      rw [ha.degree_eq]; ring⟩
  refine ⟨r ∘ₗ (classEquiv K d α β).toLinearMap, fun f => (hr _).trans ?_,
    IsHomologyIso.comp (.of_bijective (LinearMap.ext fun y => classEquiv_boundary y)
      (classEquiv K d α β).bijective) hq⟩
  let S := surfaceCategory L
  have h : classEquiv K d γ.1 δ.1 (comp K d γ.1 β δ.1 y (comp K d γ.1 α β f x)) =
      (S.comp γ.1 β δ.1).cross K d (chain K d a.cls)
        ((S.comp γ.1 α β).cross K d (classEquiv K d α β f) (chain K d w.cls)) := by
    rw [classEquiv_comp, classEquiv_comp, hv, hu]
  exact ((equiv_open K d _).trans (congrArg ((openMap γ δ).mapChains K d) h)).symm

/-- **Gluing annuli to the incoming circles** is injective on homology. -/
theorem IsAnnulusChain.mem_range [Nonempty L] (hx : IsAnnulusChain I x)
    {f : (⟨α⟩ : OpenClosedChains K d L) ⟶ ⟨β⟩} (hf : ChainDGCategory.d _ _ f = 0)
    (h : (show (⟨γ.1⟩ : OpenClosedChains K d L) ⟶ ⟨α⟩ from x) ≫ f ∈
      LinearMap.range (ChainDGCategory.d _ _)) : f ∈ LinearMap.range (ChainDGCategory.d _ _) := by
  obtain ⟨b⟩ := ‹Nonempty L›
  obtain ⟨δ, J, y, -, hy, -⟩ := exists_isCapChain_isCaps K d β b
  obtain ⟨r, hr, hr'⟩ := hx.exists_isHomologyIso hy
  let Q := (endsPart I J).projection K d
  obtain ⟨v, hv⟩ := AreHomologous.comp_right (X := (⟨γ.1⟩ : OpenClosedChains K d L)) (Y := ⟨β⟩)
    (Z := ⟨δ.1⟩) (f' := 0) (by rwa [AreHomologous, sub_zero]) hy.mem hy.boundary_eq_zero
  replace hv := hv.trans ((congrArg (_ - ·) Limits.zero_comp).trans (sub_zero _))
  have h₁ : OrientedSimplicialSet.boundary K d _ (SurfaceChains.equiv K d γ δ v) = (r f).1 :=
    (SurfaceChains.equiv_boundary v).symm.trans ((congrArg _ hv).trans (hr f).symm)
  refine hr'.2.1 f hf ⟨GComplex.koszul K (β.numClosed * d) •
    Q.proj.rangeRestrict (SurfaceChains.equiv K d γ δ v), Subtype.ext ?_⟩
  rw [LinearMap.smul_apply, map_smul, smul_smul, GComplex.koszul_self, one_smul]
  exact (Q.d_proj _).trans ((congrArg Q.proj h₁).trans (Q.mem_range.1 (r f).2))

end FurtherNotions.OpenClosedModuli

end
