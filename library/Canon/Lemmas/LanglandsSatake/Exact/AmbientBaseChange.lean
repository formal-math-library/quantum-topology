import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The lattice ambient over an algebra is a base change

The projection from the ambient over a `k`-algebra exhibits it as the product of the ambient with
the spectrum of the algebra: on standard charts this is the base change of polynomials.

## Main results

* `LanglandsSatake.isPullback_ambientProjection`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ) (K : Type u) [CommRing K] [Algebra k K]

/-- Polynomials over an algebra are the base change of polynomials. -/
theorem isPullback_spec_polynomial (σ : Type u) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := σ) (algebraMap k K))))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) : K →+* MvPolynomial σ K)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) : k →+* MvPolynomial σ k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  let : Algebra (MvPolynomial σ k) (MvPolynomial σ K) := MvPolynomial.algebraMvPolynomial
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k (MvPolynomial σ k) K (MvPolynomial σ K))

/-- **The ambient over an algebra is the base change of the ambient.** -/
theorem isPullback_ambientProjection :
    IsPullback (ρ.ambientProjection N K).left (ρ.latticeAmbient N K).hom
      (ρ.latticeAmbient N k).hom (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  let I := Σ (e : ρ.AmbientDim N), {J : ∀ j, Fin (e j) → ρ.Slots j N //
    ∀ j, Function.Injective (J j)}
  let 𝒰 : (ρ.latticeAmbient N k).left.OpenCover := Scheme.Cover.mkOfCovers I
    (fun i => Spec (CommRingCat.of (MvPolynomial (Grassmannian.ProductVariables i.2.1) k)))
    (fun i => ρ.standardChart N k i.2.2)
    (fun x => by
      obtain ⟨e, J, hJ, y, hy⟩ := ρ.exists_mem_range_standardChart N k x
      exact ⟨⟨e, J, hJ⟩, y, hy⟩)
    (fun i => ρ.isOpenImmersion_standardChart N k i.2.2)
  refine Scheme.isPullback_of_openCover _ _ _ _ 𝒰 fun i => ?_
  let hJ := i.2.2
  have := ρ.isOpenImmersion_standardChart N k hJ
  have := ρ.isOpenImmersion_standardChart N K hJ
  have hsq : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (algebraMap k K))))
      (ρ.standardChart N K hJ) (ρ.standardChart N k hJ) (ρ.ambientProjection N K).left := by
    refine IsOpenImmersion.isPullback _ _ _ _ (ρ.standardChart_projection N K hJ) ?_
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ?_)
    have h := ρ.projection_mem_range_standardChart N k (K' := K) hJ y
    rwa [← MatrixRealisation.ambientProjection_left_eq_ambientMap] at h
  have hbot := isPullback_spec_polynomial (k := k) K (Grassmannian.ProductVariables i.2.1)
  rw [← ρ.standardChart_hom N k hJ, ← ρ.standardChart_hom N K hJ] at hbot
  let e := hsq.flip.isoPullback
  refine hbot.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans hsq.flip.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ _) hsq.flip.isoPullback_hom_fst.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp

end LanglandsSatake

end
