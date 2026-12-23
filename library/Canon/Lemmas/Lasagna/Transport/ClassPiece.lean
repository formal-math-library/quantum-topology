/-
Classes of fillings under diffeomorphisms.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.Transport.SkeinModule

/-!
# The summands of the classes under diffeomorphisms

An orientation-preserving diffeomorphism carries a filling of class `x` to one of class the image
of `x`, so the isomorphism of skein lasagna modules that it induces carries the summand of each
class onto that of its image.

## Main results

* `Lasagna.Filling.HasClass.push`: the class of the image of a filling.
* `Lasagna.SkeinModule.exists_linearEquiv_classPiece`: the isomorphism of the summands.
-/

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory Module

noncomputable section

namespace Lasagna

universe v w

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {W' : Type} [TopologicalSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] [T2Space W'] {o' : Manifold.Orientation I' W'}

/-- The empty link is carried to the empty link. -/
theorem OrientedFramedLink.isMappedTo_empty (f : W → W') :
    (OrientedFramedLink.empty I W).IsMappedTo f (OrientedFramedLink.empty I' W') :=
  ⟨Set.image_empty _, Set.image_empty _⟩

/-- An orientation-preserving diffeomorphism carries a filling of class `x` to one of class the
image of `x`. -/
theorem Filling.HasClass.push (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) {ι : Type} [Finite ι]
    {L : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty I W) L}
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) :
    (F.push f hf (OrientedFramedLink.isMappedTo_empty f)).HasClass
      (((singularHomologyB ℤ 2).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom x) := by
  obtain ⟨S, _, _, _, _, _, oS, j, z, c, hj, hinj, hr, hfr, hz, hc, hcyc, rfl⟩ := hx
  let φ : C(W, W') := ⟨f, f.continuous⟩
  have hballs : ∀ p ∈ ⋃ i, (F.ball i).image,
      φ p ∈ ⋃ i, ((F.push f hf (OrientedFramedLink.isMappedTo_empty f)).ball i).image := by
    intro p hp
    obtain ⟨i, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨i, q, hq, rfl⟩
  change singularChainBoundary W 2 (singularChainPush 2 j z + c) = 0 at hcyc
  have hpush : singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c =
      singularChainPush 2 φ (singularChainPush 2 j z + c) := by
    rw [map_add, singularChainPush_comp]
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS,
    φ.comp j, z, singularChainPush 2 φ c, f.contMDiff.comp hj, f.injective.comp hinj, ?_,
    fun s b hb => ?_, hz, singularChainPush_mem_singularChainsIn 2 φ hballs hc, ?_, ?_⟩
  · show Set.range (f ∘ j) = f '' F.surface.carrier
    rw [Set.range_comp, hr]
  · refine ⟨_, hfr s b hb, ?_⟩
    have hchain : mfderiv (𝓡∂ 2) I' (f ∘ j) s =
        (mfderiv I I' f (j s)).comp (mfderiv (𝓡∂ 2) I j s) :=
      mfderiv_comp s (f.mdifferentiable (by simp) (j s)) ((hj s).mdifferentiableAt (by simp))
    exact Prod.ext (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 0)⟩ : TangentBundle I' W')) hchain).symm
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E' =>
        (⟨f (j s), T (b 1)⟩ : TangentBundle I' W')) hchain).symm
  · change singularChainBoundary W' 2
      (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c) = 0
    rw [hpush, singularChainBoundary_singularChainPush, hcyc, map_zero]
  · change _ = cycleClass ℤ (singularChainComplexB ℤ W') 2
      (complexChain (singularChainPush 2 (φ.comp j) z + singularChainPush 2 φ c))
    rw [hpush]
    simp only [complexChain_eq]
    refine Eq.trans ?_ (homologyMap_cycleClass_symm φ _ hcyc)
    rfl

namespace SkeinModule

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)

/-- **A diffeomorphism permutes the summands of the classes.**  It induces an isomorphism of
homology and one of skein lasagna modules which carries the summand of each class onto that of
its image, keeping bidegrees. -/
theorem exists_linearEquiv_classPiece (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f) :
    ∃ (h : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ]
        (singularHomologyB ℤ 2).obj (TopCat.of W'))
      (Φ : SkeinModule A o (OrientedFramedLink.empty I W) ≃ₗ[R]
        SkeinModule A o' (OrientedFramedLink.empty I' W')),
      (∀ F, Φ (mk F) = mk (LabelledFilling.push f hf (OrientedFramedLink.isMappedTo_empty f) F)) ∧
      (∀ x, (classPiece o A x).map Φ.toLinearMap = classPiece o' A (h x)) ∧
      ∀ p, (gradedPiece A o (OrientedFramedLink.empty I W) p).map Φ.toLinearMap =
        gradedPiece A o' (OrientedFramedLink.empty I' W') p := by
  obtain ⟨Φ, hΦ, hg⟩ := exists_linearEquiv_push (A := A) f hf
    (OrientedFramedLink.isMappedTo_empty f)
  let h := ((singularHomologyB ℤ 2).mapIso (TopCat.isoOfHomeo (X := TopCat.of W) (Y := TopCat.of W') f.toHomeomorph)).toLinearEquiv
  have hh : ∀ x, h x = ((singularHomologyB ℤ 2).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom x :=
    fun x => rfl
  have hh' : ∀ y,
      h.symm y = ((singularHomologyB ℤ 2).map (TopCat.ofHom ⟨f.symm, f.symm.continuous⟩)).hom y :=
    fun y => rfl
  refine ⟨h, Φ, hΦ, fun x => ?_, hg⟩
  rw [classPiece, classPiece, Submodule.map_span, Set.image_image]
  refine congrArg _ (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨F, hF, rfl⟩
    exact ⟨_, hh x ▸ Filling.HasClass.push f hf hF, (hΦ F).symm⟩
  · rintro ⟨G, hG, rfl⟩
    let P := LabelledFilling.pushEquiv (A := A) f hf
      (OrientedFramedLink.isMappedTo_empty (I := I) (I' := I') f)
    have hG' := Filling.HasClass.push f.symm hf.diffeomorph_symm hG
    rw [← hh', h.symm_apply_apply] at hG'
    exact ⟨P.symm G, hG', (hΦ _).trans (congrArg mk (P.apply_symm_apply G))⟩

end SkeinModule

end Lasagna

end
