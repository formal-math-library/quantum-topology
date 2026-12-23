import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.ClassicalBaseChange

/-!
# Universal left adjointability under equivalences and vertical isomorphisms

A pointwise equivalence of prestacks is universally left adjointable. Two morphisms of prestacks
in groupoids with an isomorphism between them over the algebras factor, by equivalences on the
groupoids of points, through one map, so their maps of de Rham prestacks are universally left
adjointable together.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence`.
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_congr`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq fiberProductSnd)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Pointwise equivalences are universally left adjointable**: over every affine point the
pullback is an equivalence, so inverse images give the universal arrows. -/
theorem isUniversallyLeftAdjointable_of_isPointwiseEquivalence {X V : Prestack k} {a : X ⟶ V}
    (ha : IsPointwiseEquivalence a) : IsUniversallyLeftAdjointable a := by
  have hE : ∀ {U : Prestack k} (t : U ⟶ V),
      (sheafPullback (fibreProduct.toPathReplacement a t)).IsEquivalence := fun {U} t => by
    have e : fibreProduct.toPathReplacement a t =
        fibreProduct.mapLeft (g := t) (f := a) a (Category.comp_id a) := by
      refine fibreProduct.hom_ext ?_ ?_ ?_
      · rw [fibreProduct.mapLeft_fst]
        exact fibreProduct.toPathReplacement_proj a t
      · rw [fibreProduct.mapLeft_snd, fibreProduct.toPathReplacement_snd]
      · rw [fibreProduct.mapLeft_path, fibreProduct.toPathReplacement_path]
    rw [e]
    have key : ∀ {f : X ⟶ V} (h : a ≫ 𝟙 V = f),
        (sheafPullback (fibreProduct.mapLeft (g := t) (f := f) a h)).IsEquivalence := by
      rintro _ rfl
      exact ha.isEquivalence_qcohHo_map_mapLeft (𝟙 V) t
    exact key _
  have huniv : ∀ {U : Prestack k} (t : U ⟶ V) {M : qcohHo.obj (op (fibreProduct a t))}
      {N : qcohHo.obj (op (pathReplacement t))}
      (η : M ⟶ (sheafPullback (fibreProduct.toPathReplacement a t)).obj N),
      IsIso η → (sheafPullback (fibreProduct.toPathReplacement a t)).IsUniversalArrowTo η :=
    fun {U} t {M N} η _ W => by
      have := hE t
      refine ⟨fun φ φ' h => (sheafPullback _).map_injective ((cancel_epi η).1 h), fun ψ =>
        ⟨(sheafPullback _).preimage (inv η ≫ ψ), ?_⟩⟩
      simp
  refine isUniversallyLeftAdjointable_iff.2 fun A t M => ?_
  have := hE t
  refine ⟨_, ((sheafPullback (fibreProduct.toPathReplacement a t)).objObjPreimageIso M).inv,
    huniv t _ inferInstance, fun A' r t' h => huniv t' _ ?_⟩
  infer_instance

variable {W V : ClassicalPrestack k} {F G : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (α : F.toFunctor ≅ G.toFunctor)
  (hα : ∀ a : W.obj,
    V.p.map (α.hom.app a) = eqToHom ((F.w_obj a).trans (G.w_obj a).symm))

/-- A point with the isomorphism from its image under the first morphism to its image under the
second. -/
def toIsoPoints : W.toBasedCategory ⥤ᵇ (LanglandsSpectral.imagePoints F).toBasedCategory where
  obj a :=
    { fst := a
      snd := G.obj a
      iso := α.app a
      isHomLift := IsHomLift.of_fac' V.p _ _ (F.w_obj a) (G.w_obj a)
        ((hα a).trans (by simp; rfl)) }
  map f := { fst := f, snd := G.map f, w := α.hom.naturality f }
  map_id a := ClassicalPrestack.FiberProductPoint.Hom.ext rfl (G.map_id a)
  map_comp f g := ClassicalPrestack.FiberProductPoint.Hom.ext rfl (G.map_comp f g)
  w := rfl

omit [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
/-- The points with their isomorphism are those with the identity of the image, up to a natural
isomorphism over each algebra, so this inclusion too is an equivalence. -/
theorem isEquivalence_fiber_toIsoPoints (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (toIsoPoints α hα) R)).IsEquivalence := by
  have := LanglandsSpectral.isEquivalence_fiber_toImagePoints F R
  let e : ∀ a : W.obj, (LanglandsSpectral.toImagePoints F).obj a ≅ (toIsoPoints α hα).obj a :=
    fun a =>
    { hom := ⟨𝟙 a, α.hom.app a, congrArg (· ≫ α.hom.app a) (F.map_id a)⟩
      inv := ⟨𝟙 a, α.inv.app a, (Category.comp_id (F.map (𝟙 a))).trans
        ((F.map_id a).trans (α.hom_inv_id_app a).symm)⟩
      hom_inv_id := ClassicalPrestack.FiberProductPoint.Hom.ext (Category.id_comp _)
        (α.hom_inv_id_app a)
      inv_hom_id := ClassicalPrestack.FiberProductPoint.Hom.ext (Category.id_comp _)
        (α.inv_hom_id_app a) }
  refine Functor.isEquivalence_of_iso (F := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (LanglandsSpectral.toImagePoints F) R))
    (NatIso.ofComponents (fun a =>
      { hom := ⟨(e a.1).hom, IsHomLift.of_fac' (LanglandsSpectral.imagePoints F).p _ _ a.2 a.2
          (LanglandsSpectral.eq_eqToHom_conj_id a.2 (W.p.map_id _))⟩
        inv := ⟨(e a.1).inv, IsHomLift.of_fac' (LanglandsSpectral.imagePoints F).p _ _ a.2 a.2
          (LanglandsSpectral.eq_eqToHom_conj_id a.2 (W.p.map_id _))⟩
        hom_inv_id := Subtype.ext (e a.1).hom_inv_id
        inv_hom_id := Subtype.ext (e a.1).inv_hom_id })
      fun {a b} f => Subtype.ext (ClassicalPrestack.FiberProductPoint.Hom.ext
        ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (α.hom.naturality f.1)))

include α hα in
/-- **Universal left adjointability passes along vertical isomorphisms of morphisms.** -/
theorem isUniversallyLeftAdjointable_deRhamMap_congr
    (H : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F)) :
    IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap G) := by
  let S := fiberProductSnd F (BasedFunctor.id V.toBasedCategory)
  have h₁ : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap
      (LanglandsSpectral.toImagePoints F)) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => LanglandsSpectral.isEquivalence_fiber_toImagePoints F R
  have h₂ : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap (toIsoPoints α hα)) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => isEquivalence_fiber_toIsoPoints α hα R
  have hS : IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap S) := by
    rw [isUniversallyLeftAdjointable_iff_forall] at H ⊢
    exact fun A t => (hasKeptUniversalArrows_comp_iff h₁ (ClassicalPrestack.deRhamMap S) t).1
      (H A t)
  exact (isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
    (hasKeptUniversalArrows_comp_iff h₂ (ClassicalPrestack.deRhamMap S) t).2
      (isUniversallyLeftAdjointable_iff_forall.1 hS A t))

end LanglandsTheory.Hecke

end
