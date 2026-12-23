/-
The homomorphisms of skein algebras induced by embeddings of surfaces, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Links2.Proofs.Skein.AlgebraWithBoundary
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Published2.SkeinAlgebraMap

/-!
# Homomorphisms of skein algebras induced by embeddings

An orientation-preserving embedding `f` of surfaces induces a homomorphism `f_*` of the skein
algebras in the proofs and one of the official skein algebras.  The isomorphisms
`Published2.Links.SkeinBoundary.algebraEquiv` carry the one to the other, for all oriented surfaces,
with or without boundary and corners; the same holds for the skein modules of three-manifolds.

## Main results

* `Published2.Links.SkeinBoundary.moduleEquiv_map`: embeddings of three-manifolds.
* `Published2.Links.SkeinBoundary.algebraEquiv_inducedMap`: embeddings of surfaces.
* `Published2.Links.SkeinBoundary.algebraEquiv_mapEquiv`: diffeomorphisms of surfaces.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinBoundary

open Skein.OtherBridge LinkClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [SecondCountableTopology M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {R : Type*} [CommRing R]
  {A : Rˣ} {f : M → M'}

/-- The comparison of the skein modules commutes with the homomorphisms induced by an
orientation-preserving embedding of three-manifolds. -/
theorem moduleEquiv_map (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f)
    (x : Canon.SkeinModule o.toOther R A) :
    moduleEquiv o' hE' R A (Canon.SkeinModule.map R A hf hinj ho x) =
      Skein.SkeinModule.map o o' R A f (moduleEquiv o hE R A x) := by
  have ho' : o.Preserves o' f := (Manifold.Orientation.preserves_toOther_iff o o' f).1 ho
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := (moduleEquiv o' hE' R A).toLinearMap ∘ₗ Canon.SkeinModule.map R A hf hinj ho)
    (h := Skein.SkeinModule.map o o' R A f ∘ₗ (moduleEquiv o hE R A).toLinearMap)
    fun L => ?_) x
  obtain ⟨K, hK, hi⟩ := exists_isIsotopic_isInterior L
  obtain ⟨U, hU⟩ := Quotient.exists_rep (linkClass K)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Canon.SkeinModule.mk_eq_mk_of_isIsotopic hK, Canon.SkeinModule.map_mk,
    moduleEquiv_mk o hE R A hi hU.symm, Skein.SkeinModule.map_mk hf hinj ho']
  exact moduleEquiv_mk o' hE' R A (isInterior_map hf hinj ho _ hi)
    (linkClass_map hf hinj ho' ho.injective_mfderiv hi hU.symm)

/-- **Induced homomorphisms agree**: the comparison of the skein algebras carries the homomorphism
`f_*` of an orientation-preserving embedding of surfaces to the official one. -/
theorem algebraEquiv_inducedMap (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    (hf : ContMDiff I I' ∞ f) (hinj : Injective f) (ho : o.Preserves o' f)
    (x : Canon.SkeinAlgebra o.toOther R A) :
    algebraEquiv o' hE' R A (Canon.SkeinAlgebra.inducedMap R A hf hinj
        ((Manifold.Orientation.preserves_toOther_iff o o' f).2 ho) x) =
      SkeinAlgebra.map hf hinj ho R A (algebraEquiv o hE R A x) := by
  have ho' := (Manifold.Orientation.preserves_toOther_iff o o' f).2 ho
  have h := moduleEquiv_map (R := R) (A := A) (finrank_thickening hE) (finrank_thickening hE')
    (Skein.contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (Skein.preserves_prodMap_id_of_contMDiff hf ho))
    (Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
      (isOrientationPreserving_fromThickening o) x)
  refine Eq.trans (congrArg (moduleEquiv _ _ R A) (LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
      (isOrientationPreserving_fromThickening o') ∘ₗ
        Canon.SkeinAlgebra.mapLinear R A hf hinj ho')
    (h := Canon.SkeinModule.map R A (Skein.contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
      ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
        (Skein.preserves_prodMap_id_of_contMDiff hf ho)) ∘ₗ
      Canon.SkeinModule.map R A contMDiff_fromThickening fromThickening_injective
        (isOrientationPreserving_fromThickening o)) fun L => ?_) x)) h
  simp only [LinearMap.comp_apply]
  rw [Canon.SkeinModule.map_mk, Canon.SkeinModule.map_mk]
  refine (congrArg _ (Canon.SkeinAlgebra.mapLinear_mk R A hf hinj ho' L)).trans
    ((Canon.SkeinModule.map_mk _ _ (isOrientationPreserving_fromThickening o') _).trans
      (Canon.SkeinModule.mk_eq_mk_of_isIsotopic
      (Canon.FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => ?_)))
  have h₁ := (contMDiff_fromThickening (I := I) (F := M)).mdifferentiable (by simp)
  have h₂ := (contMDiff_fromThickening (I := I') (F := M')).mdifferentiable (by simp)
  have e₁ := tangentMap_comp_at (L.band i t) (h₂ _)
    ((Canon.Skein.contMDiff_thicken hf).mdifferentiable (by simp) _)
  have e₂ := tangentMap_comp_at (L.band i t)
    ((Skein.contMDiff_prodMap_id hf).mdifferentiable (by simp) _) (h₁ _)
  exact e₂.symm.trans e₁

/-- The comparison carries the isomorphism of an orientation-preserving diffeomorphism `f` with
inverse `g` to the official one. -/
theorem algebraEquiv_mapEquiv (hE : Module.finrank ℝ E = 2) (hE' : Module.finrank ℝ E' = 2)
    {g : M' → M} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g) (ho : o.Preserves o' f)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (x : Canon.SkeinAlgebra o.toOther R A) :
    algebraEquiv o' hE' R A (Canon.SkeinAlgebra.mapEquiv R A hf hg
        ((Manifold.Orientation.preserves_toOther_iff o o' f).2 ho) hgf hfg x) =
      SkeinAlgebra.mapEquiv ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩ ho R A (algebraEquiv o hE R A x) :=
  algebraEquiv_inducedMap hE hE' hf (LeftInverse.injective hgf) ho x

end Published2.Links.SkeinBoundary
