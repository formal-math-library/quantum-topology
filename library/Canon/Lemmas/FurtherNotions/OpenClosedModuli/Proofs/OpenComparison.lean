/-
The comparison of cells and surfaces with open boundaries respects their boundary circles.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.ImageHomology
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.Proofs.CellularModel
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.EntryCells

/-!
# Open surfaces with given rims and entries

The cellular chains of open surfaces are compared with the chains on their moduli spaces by maps
that respect gluing up to boundaries.  These maps also respect the surfaces with given rims and
entries.

## Main definitions

* `FurtherNotions.OpenClosedModuli.IsOpenComparison`

## Main results

* `FurtherNotions.OpenClosedModuli.exists_isOpenComparison`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension StatementNotions.OpenModuli
open OrientedSimplicialSet
open ChainFactorization.CellList (boundaryChain glueChain)
open FurtherNotions.CircleCap (endsProjection isInvariant_hasEntries isInvariant_hasRims)
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] {d : ℤ} {L : Type u}

section Projections

open GComplex

/-- **Quasi-isomorphisms that respect projections** up to boundaries are quasi-isomorphisms between
the images. -/
theorem isHomologyIso_image {C D : GComplex.{u, u} K} {P : C.Projection} {Q : D.Projection}
    {f : C.carrier →ₗ[K] D.carrier} (hf : IsHomologyIso C.d D.d f)
    (h : ∀ x, C.d x = 0 → f (P.proj x) - Q.proj (f x) ∈ LinearMap.range D.d) :
    IsHomologyIso P.image.d Q.image.d
      (Q.proj.rangeRestrict ∘ₗ f ∘ₗ (LinearMap.range P.proj).subtype) := by
  refine ⟨LinearMap.ext fun x => Subtype.ext ?_, fun x hx ⟨y, hy⟩ => ?_, fun z hz => ?_⟩
  · exact (congrArg Q.proj (LinearMap.congr_fun hf.1 x.1)).trans (Q.d_proj (f x.1)).symm
  · have hx' : C.d x.1 = 0 := congrArg Subtype.val hx
    have h₁ := h x.1 hx'
    rw [P.mem_range.1 x.2] at h₁
    obtain ⟨a, ha⟩ := hf.2.1 x.1 hx'
      ((Submodule.sub_mem_iff_left _ (LinearMap.mem_range.2 ⟨y.1, congrArg Subtype.val hy⟩)).1 h₁)
    exact ⟨P.proj.rangeRestrict a, Subtype.ext ((P.d_proj a).trans
      ((congrArg P.proj ha).trans (P.mem_range.1 x.2)))⟩
  · obtain ⟨x, hx, w, hw⟩ := hf.2.2 z.1 (congrArg Subtype.val hz)
    obtain ⟨v, hv⟩ := h x hx
    refine ⟨P.proj.rangeRestrict x, Subtype.ext ((P.d_proj x).trans
      ((congrArg P.proj hx).trans (map_zero _))), Q.proj.rangeRestrict (w - v), Subtype.ext ?_⟩
    refine (Q.d_proj (w - v)).trans ?_
    rw [map_sub, hw, hv, map_sub, map_sub, map_sub, Q.proj_proj, Q.mem_range.1 z.2]
    exact sub_sub_sub_cancel_right _ _ _

/-- **Zigzags respect projections** up to boundaries. -/
theorem proj_zigzag {C D E : GComplex.{u, u} K} {P : C.Projection} {Q : D.Projection}
    {R : E.Projection} {w : D.carrier →ₗ[K] C.carrier} {f : D.carrier →ₗ[K] E.carrier}
    {s : C.carrier →ₗ[K] D.carrier} (hw : IsHomologyIso D.d C.d w) (hf : f ∘ₗ D.d = E.d ∘ₗ f)
    (hs : ∀ z, C.d z = 0 → D.d (s z) = 0 ∧ w (s z) - z ∈ LinearMap.range C.d)
    (hw' : ∀ x, w (Q.proj x) = P.proj (w x)) (hf' : ∀ x, f (Q.proj x) = R.proj (f x))
    {z : C.carrier} (hz : C.d z = 0) :
    f (s (P.proj z)) - R.proj (f (s z)) ∈ LinearMap.range E.d := by
  obtain ⟨h₁, a, ha⟩ := hs z hz
  obtain ⟨h₂, b, hb⟩ := hs (P.proj z) ((P.d_proj z).trans ((congrArg P.proj hz).trans (map_zero _)))
  obtain ⟨y, hy⟩ := hw.2.1 (s (P.proj z) - Q.proj (s z))
    (by rw [map_sub, h₂, Q.d_proj, h₁, map_zero, sub_zero])
    ⟨b - P.proj a, by
      rw [map_sub, hb, P.d_proj, ha, map_sub, map_sub, hw']
      exact sub_sub_sub_cancel_right _ _ _⟩
  exact ⟨f y, by rw [← hf', ← map_sub, ← hy, ← LinearMap.comp_apply, ← hf, LinearMap.comp_apply]⟩

end Projections

variable [CharZero K]

/-- The surfaces with given rims and entries. -/
abbrev endsPart {α β : OpenBoundary L} (I : Set (Fin α.1.numOpen)) (J : Set (Fin β.1.numOpen)) :
    ((surfaceCategory L).hom α β).Part :=
  (rimsPart α.1 J ⊓ entriesPart β.1 I).surfaceClasses (detOrientationTheory L)

/-- The maps `φ` from the cellular chains of open surfaces to the chains on their moduli spaces are
quasi-isomorphisms that keep degrees and, up to boundaries, respect gluing and the surfaces with
given rims and entries. -/
structure IsOpenComparison (φ : ∀ α β : OpenBoundary L,
    ChainFactorization.SurfaceChains K d α.1 β.1 →ₗ[K] ((surfaceCategory L).hom α β).Chains K d) :
    Prop where
  isHomologyIso α β : IsHomologyIso (boundaryChain K d α.1 β.1) (boundary K d _) (φ α β)
  mem {α β n} {x : ChainFactorization.SurfaceChains K d α.1 β.1} :
    x ∈ chainsOfDegree K d α.1 β.1 n → φ α β x ∈ ((surfaceCategory L).hom α β).ofDegree K d n
  glue {α β γ q x} {y : ChainFactorization.SurfaceChains K d β.1 γ.1} :
    boundaryChain K d α.1 β.1 x = 0 → y ∈ chainsOfDegree K d β.1 γ.1 q →
      boundaryChain K d β.1 γ.1 y = 0 → φ α γ (glueChain K d α.1 β.1 γ.1 x y) -
        ((surfaceCategory L).comp α β γ).cross K d (φ β γ y) (φ α β x) ∈
        LinearMap.range (boundary K d ((surfaceCategory L).hom α γ))
  proj {α β x} (I : Set (Fin α.1.numOpen)) (J : Set (Fin β.1.numOpen)) :
    boundaryChain K d α.1 β.1 x = 0 → φ α β ((endsProjection K d I J).proj x) -
      (endsPart I J).proj K d (φ α β x) ∈
        LinearMap.range (boundary K d ((surfaceCategory L).hom α β))

variable (K d L) in
/-- **The comparison of open surfaces respects rims and entries.** -/
theorem exists_isOpenComparison :
    ∃ φ : ∀ α β : OpenBoundary L, ChainFactorization.SurfaceChains K d α.1 β.1 →ₗ[K]
      ((surfaceCategory L).hom α β).Chains K d, IsOpenComparison φ := by
  obtain ⟨s, hs, h⟩ := Supplements.CellularModel.exists_isCellularComparison_flags K d L
  let D (α β : OpenBoundary L) := (Universal.contraction L K d).discSystem.chainMap α β
  let W (α β : OpenBoundary L) := (flaggedSurfacesToFlags (orientationTheory L)).chainMap K d α β
  let F (α β : OpenBoundary L) := (orientedFamilyMap L).functor.chainMap K d α β ∘ₗ
    (flaggedSurfacesToSurfaces (orientationTheory L)).chainMap K d α β
  let ι (α β : OpenBoundary L) :=
    (fullHom (R := K) _ (cellObject K d α) (cellObject K d β)).symm.toLinearMap
  have e (α β : OpenBoundary L) x : SurfaceChains.equiv K d α β
      ((SurfaceChains.equiv K d α β).symm x) = x := LinearEquiv.apply_symm_apply _ x
  refine ⟨fun α β => F α β ∘ₗ s α β ∘ₗ D α β ∘ₗ ι α β, fun α β => ?_, fun {α β n x} hx => ?_,
    fun {α β γ q x y} hx hq hy => ?_, fun {α β x} I J hx => ?_⟩
  · have h₁ : IsHomologyIso (ChainDGCategory.d (moduliObject K d α) (moduliObject K d β))
        (boundary K d ((surfaceCategory L).hom α β)) (SurfaceChains.equiv K d α β).toLinearMap :=
      .of_bijective (LinearMap.ext fun x => SurfaceChains.equiv_boundary x)
        (SurfaceChains.equiv K d α β).bijective
    have h₀ : IsHomologyIso (boundaryChain K d α.1 β.1)
        (ChainDGCategory.d (cellObject K d α) (cellObject K d β)) (ι α β) :=
      .of_bijective (LinearMap.ext fun _ => rfl) (LinearEquiv.bijective _)
    refine (congrArg (IsHomologyIso _ _) (LinearMap.ext fun x => ?_)).mp
      (h₀.comp ((h.isHomologyIso α β).comp h₁))
    exact e α β _
  · have h₁ := SurfaceChains.mem_ofDegree_iff.1 (h.mem α β n (ι α β x) hx)
    exact (congrArg (· ∈ OrientedSimplicialSet.ofDegree K d _ n) (e α β _)).mp h₁
  · obtain ⟨z, hz⟩ := h.comp α β γ q (ι α β x) (ι β γ y) ((congrArg (ι α β) hx).trans (map_zero _))
      hq ((congrArg (ι β γ) hy).trans (map_zero _))
    refine ⟨SurfaceChains.equiv K d α γ z, (SurfaceChains.equiv_boundary z).symm.trans
      ((congrArg _ hz).trans ((map_sub _ _ _).trans ?_))⟩
    refine congrArg₂ (· - ·) (e α γ _) ((SurfaceChains.equiv_comp _ _).trans ?_)
    exact congrArg₂ (fun g f => ((surfaceCategory L).comp α β γ).cross K d g f) (e β γ _) (e α β _)
  · let P : ModuliPart α.1 β.1 := rimsPart α.1 J ⊓ entriesPart β.1 I
    let T := fillingFlags (orientationTheory L)
    have hD : IsHomologyIso (ChainDGCategory.d (cellObject K d α) (cellObject K d β))
      (ChainDGCategory.d (T.object K d α) (T.object K d β)) (D α β) :=
        isQuasiFullyFaithful_discSystem _ _
    have h₀ : D α β (ι α β ((endsProjection K d I J).proj x)) =
        (P.fillingClasses (orientationTheory L)).proj K d (D α β (ι α β x)) :=
      functor_map_proj (X := cellObject K d α) (Y := cellObject K d β) P
        (isInvariant_hasRims.and (isInvariant_hasEntries I))
        (fun hl h => and_congr (h.hasRims_iff hl) (h.hasEntries_iff hl)) (ι α β x)
    have hF := (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d
        ⟨α⟩ ⟨β⟩).comp ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
          (K := K) (d := d) bijective_classMap_orientedFamilyMap ⟨α⟩ ⟨β⟩)
    have h₁ := proj_zigzag (P := (P.fillingClasses (orientationTheory L)).projection K d)
      (Q := (P.flaggedClasses (orientationTheory L)).projection K d)
      (R := (endsPart I J).projection K d)
      (isQuasiFullyFaithful_flaggedSurfacesToFlags d ⟨α⟩ ⟨β⟩) hF.1 (hs α β)
      (OrientedSimplicialSet.Part.proj_mapChains _ _ _ (P.flaggedSurfacesToFlags_mem_iff _))
      (fun w => (congrArg ((orientedFamilyMap L).functor.chainMap K d α β)
        (OrientedSimplicialSet.Part.proj_mapChains _ _ _ (P.flaggedSurfacesToSurfaces_mem_iff _)
          w)).trans (OrientedSimplicialSet.Part.proj_mapChains _ _ _ P.orientedFamilyMap_mem_iff _))
      (z := D α β (ι α β x)) (d_eq_zero_of_isHomologyIso hD ((congrArg (ι α β) hx).trans
        (map_zero _)))
    rw [← h₀] at h₁
    exact h₁

end FurtherNotions.OpenClosedModuli

end
