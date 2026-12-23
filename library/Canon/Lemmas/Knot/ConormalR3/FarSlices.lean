/-
Slices of space-time at a point far from the covectors of a class.
-/
import Canon.Lemmas.Knot.ConormalR3.ConormalClass

/-!
# Slices of space-time at a far point

For a class of sheaves on space-time whose covectors lie over a ball, restriction to a time is a
slice at every point outside the ball, and one neighbourhood serves all times.  The constant sheaf
is in every class.

## Main results

* `KnotContact.exists_isSlice_timeSlice`
* `KnotContact.microClass_constant_spaceTime`
-/

universe w w' u

open CategoryTheory TopologicalSpace Set
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

/-- On a product of vector spaces the two manifold structures agree. -/
theorem isSmoothOpenEmbedding_id_prod {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] :
    IsSmoothOpenEmbedding 𝓘(ℝ, A × (B × C)) (𝓘(ℝ, A).prod (𝓘(ℝ, B).prod 𝓘(ℝ, C)))
      (id : A × (B × C) → A × (B × C)) :=
  .of_inverse (h := id)
    (contDiff_fst.contMDiff.prodMk ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
      (contDiff_snd.comp contDiff_snd).contMDiff))
    (contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
      (contMDiff_snd.comp contMDiff_snd)))
    (fun _ => rfl) fun _ => rfl

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' 1 N]

/-- A constant sheaf is in every class, on a manifold diffeomorphic to one with an inner product on
its model. -/
theorem microClass_constant {f : TopCat.of M ⟶ TopCat.of N}
    (hf : IsSmoothOpenEmbedding 𝓘(ℝ, E) I' f) (hs : Function.Surjective f)
    (Γ : Set (Manifold.CotangentBundle I' N)) (A : ModuleCat.{u} k) :
    microClass I' Γ
      ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of N) A)) := by
  refine ⟨hasBoundedStalks_single _, fun q hq => Or.inr ?_⟩
  let e : (derivedPullback k f).obj ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k (TopCat.of N) A)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of M) A) :=
    ((TopCat.Sheaf.pullback (ModuleCat.{u} k) f).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso ((pullbackConstantIso k f).app A)
  have h : microClass 𝓘(ℝ, E) (restrictCovectors 𝓘(ℝ, E) I' f ∅) ((derivedPullback k f).obj
      ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of N) A))) :=
    (microClass (k := k) 𝓘(ℝ, E) _).prop_of_iso e.symm ⟨hasBoundedStalks_single _,
      (microSupport_constant_subset k A).trans subset_union_right⟩
  exact (hf.mem_of_restrict_subset h hq (hs _)).resolve_left id

end MicrolocalSheaf

namespace KnotContact

open MicrolocalSheaf

variable {k : Type} [Ring k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {Λ : Set (Manifold.CotangentBundle (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ)))
    (Space × (PointSpace × ℝ)))}

/-- Restriction to a time is a slice at every point outside a ball that contains the base points of
the covectors of a class. -/
theorem exists_isSlice_timeSlice {r : ℝ} (hr : ∀ q ∈ Λ, ‖q.proj.1‖ ≤ r) {m : Space}
    (hm : r < ‖m‖) :
    ∃ W : Opens (TopCat.of (Space × (PointSpace × ℝ))), ∀ (t : ℝ)
      (C : ObjectProperty (SheafDerived k (TopCat.of Space))),
      (derivedPullback k (timeSlice t)).IsEquivalenceOn
          (microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) Λ) C →
        IsSlice (microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) Λ) W
          (timeSlice t) C m := by
  obtain ⟨c, B, hc, rfl, hcB, -, hB⟩ := exists_ballEmbedding (E := Space) m
    (isOpen_lt continuous_const continuous_norm) hm
  have hg : IsSmoothOpenEmbedding 𝓘(ℝ, LiftedModel.{0, 0} Space × (PointSpace × ℝ))
      (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) (Prod.map c id) :=
    (hc.prodMap .refl).comp isSmoothOpenEmbedding_id_prod
  refine ⟨⟨range (Prod.map c id), hg.isOpenEmbedding.isOpen_range⟩, fun t C hC =>
    ⟨hC, ⟨(0, 0, t), rfl⟩, fun F hF i y hy => bijective_germ_homology hg hF.1
      (fun q hq hqg => (hF.2 hq).resolve_left fun hqΛ => ?_) i y hy⟩⟩
  obtain ⟨z, hz⟩ := hqg
  exact (hr q hqΛ).not_gt (congrArg Prod.fst hz ▸ hB (hcB (mem_range_self z.1)))

variable (Λ) in
/-- A constant sheaf on space-time is in every class. -/
theorem microClass_constant_spaceTime (A : ModuleCat.{0} k) :
    microClass (𝓘(ℝ, Space).prod (𝓘(ℝ, PointSpace).prod 𝓘(ℝ, ℝ))) Λ
      ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k (TopCat.of _) A)) :=
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Space × (PointSpace × ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  microClass_constant (f := TopCat.ofHom ⟨e, e.continuous⟩) (isSmoothOpenEmbedding_id_prod.comp
    (.of_inverse e.contDiff.contMDiff e.symm.contDiff.contMDiff e.symm_apply_apply
      e.apply_symm_apply)) e.surjective _ _

end KnotContact

end
