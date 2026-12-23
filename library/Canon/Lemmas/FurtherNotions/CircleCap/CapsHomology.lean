/-
Caps and the homology of surfaces with rims.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.ChainFactorization.DerivedExtension.ShiftPairing
import Canon.Lemmas.FurtherNotions.CircleCap.Renumbered
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Summand

/-!
# Caps and surfaces with rims

Composition with some chains of surfaces makes the surfaces with an outgoing boundary
quasi-isomorphic to the surfaces with given rims.  This does not depend on the numbering of the
boundaries.

## Main definitions

* `FurtherNotions.CircleCap.IsRimCap`

## Main results

* `FurtherNotions.CircleCap.IsRimCap.of_isRenumbering`
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellList ChainFactorization.DerivedExtension

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α α' β β' : OpenClosedBoundary L}

/-- Renumbering the outgoing boundaries. -/
theorem rimsProj_surfaceRelabel (f : BoundaryIso β β') (J : Set (Fin β.numOpen))
    (x : SurfaceChains K d α β) : rimsProj K d α (f.intervals '' J)
        (glueChain K d α β β' x (surfaceRelabel K d f)) =
      glueChain K d α β β' (rimsProj K d α J x) (surfaceRelabel K d f) := by
  refine LinearMap.congr_fun (f := rimsProj K d α (f.intervals '' J) ∘ₗ
      (glueChain K d α β β').flip (surfaceRelabel K d f))
    (g := (glueChain K d α β β').flip (surfaceRelabel K d f) ∘ₗ rimsProj K d α J)
    (surfaceChains_ext fun l hl => ?_) x
  have e : glueChain K d α β β' (chainClass K d l) (surfaceRelabel K d f) =
      chainClass K d (l.reindex (.refl α) f) :=
    (glueChain_chainClass hl (isNodal_relabelling_iso f)).trans
      (glueSum_relabelling_iso_right f hl)
  have hl' : (l.reindex (.refl α) f).IsNodal := hl.reindex _ _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.flip_apply, e]
  by_cases h : HasRims l J
  · rw [rimsProj_chainClass hl h, rimsProj_chainClass hl' ((hasRims_reindex_iff _ f).2 h), e]
  · rw [rimsProj_chainClass_of_not hl h,
      rimsProj_chainClass_of_not hl' (mt (hasRims_reindex_iff _ f).1 h), map_zero,
      LinearMap.zero_apply]

theorem smul_comp_surfaceRelabel (f : BoundaryIso β β') {s s' : K} (h : s * s' = 1)
    (x : SurfaceChains K d α β) : s • glueChain K d α β' β (s' • glueChain K d α β β' x
      (surfaceRelabel K d f)) (surfaceRelabel K d f.symm) = x := by
  rw [LinearMap.map_smul₂, comp_surfaceRelabel_symm]
  exact (mul_smul s s' x).symm.trans (h ▸ chains_one_smul x)

theorem comp_eq_of_renumbered {γ : OpenClosedBoundary L} {x : SurfaceChains K d α β}
    {x' : SurfaceChains K d α' β'} {e : BoundaryIso α α'} {f : BoundaryIso β β'} {s : K}
    (h : glueChain K d α β β' x (surfaceRelabel K d f) =
      s • glueChain K d α α' β' (surfaceRelabel K d e) x') (y : SurfaceChains K d γ α) :
    s • glueChain K d γ β' β (glueChain K d γ α' β' (glueChain K d γ α α' y
      (surfaceRelabel K d e)) x') (surfaceRelabel K d f.symm) = glueChain K d γ α β y x := by
  rw [glueChain_assoc y, ← LinearMap.map_smul₂, ← map_smul, ← h, ← glueChain_assoc y,
    comp_surfaceRelabel_symm]

section Caps

variable {K L : Type u} [Field K] [CharZero K] {d : ℤ} {α α' β β' : OpenClosedBoundary L}
  {J : Set (Fin β.numOpen)} {J' : Set (Fin β'.numOpen)} {k : ℤ}

/-- Composition with `x` is a quasi-isomorphism from the surfaces with outgoing boundary `α` to
those with the rims `J`. -/
def IsRimCap (J : Set (Fin β.numOpen)) (k : ℤ) (x : SurfaceChains K d α β) : Prop :=
  ∀ a : Open K d L, ∃ r : SurfaceChains K d a.obj.boundary α →ₗ[K]
      (rimsSummand (K := K) (d := d) J).functor.obj a,
    (∀ y, (r y).1 = glueChain K d _ α β y x) ∧ IsHomologyIso (boundaryChain K d _ α)
      ((shiftFunctor (rimsSummand J).functor k).d a) r

theorem IsRimCap.of_isRenumbering {x : SurfaceChains K d α β} {x' : SurfaceChains K d α' β'}
    (h : IsRenumbering J J' x x') (h' : IsRimCap J' k x') : IsRimCap J k x := by
  intro a
  obtain ⟨r, hr, hq⟩ := h' a
  obtain ⟨e, f, s, rfl, hs, h⟩ := h
  have hf : f.symm.intervals '' (f.intervals '' J) = J := f.intervals.symm_image_image J
  let E : SurfaceChains K d a.obj.boundary α →ₗ[K] SurfaceChains K d a.obj.boundary α' :=
    (glueChain K d _ _ _).flip (surfaceRelabel K d e)
  have hE : IsHomologyIso (boundaryChain K d _ α) (boundaryChain K d _ α') E :=
    .of_bijective (LinearMap.ext fun y => (boundaryChain_comp_surfaceRelabel e y).symm)
      (Function.bijective_iff_has_inverse.2 ⟨fun y => glueChain K d _ _ _ y
        (surfaceRelabel K d e.symm), comp_surfaceRelabel_symm e, comp_surfaceRelabel_symm e.symm⟩)
  let F : (rimsSummand (K := K) (d := d) (f.intervals '' J)).functor.obj a →ₗ[K]
      (rimsSummand (K := K) (d := d) J).functor.obj a :=
    (s • (glueChain K d _ _ _).flip (surfaceRelabel K d f.symm)).restrict fun z hz =>
      Submodule.smul_mem _ s ((rimsSummand J).mem_range.2 (by
        have h := rimsProj_surfaceRelabel (K := K) (d := d) f.symm (f.intervals '' J) z
        rw [hf] at h
        exact h.trans (congrArg (fun w => glueChain K d _ _ _ w _)
          ((rimsSummand (f.intervals '' J)).mem_range.1 hz))))
  have hF : IsHomologyIso ((shiftFunctor (rimsSummand (f.intervals '' J)).functor k).d a)
      ((shiftFunctor (rimsSummand J).functor k).d a) F := by
    obtain ⟨s', hs'⟩ := hs.exists_right_inv
    refine .of_bijective (LinearMap.ext fun z => Subtype.ext ?_)
      (Function.bijective_iff_has_inverse.2 ⟨fun w => ⟨s' • glueChain K d _ _ _ w.1
        (surfaceRelabel K d f), Submodule.smul_mem _ s'
          ((rimsSummand (f.intervals '' J)).mem_range.2 ((rimsProj_surfaceRelabel f J w.1).trans
            (congrArg (fun w => glueChain K d _ _ _ w _) ((rimsSummand J).mem_range.1 w.2))))⟩,
        fun z => Subtype.ext ?_, fun w => Subtype.ext ?_⟩)
    · exact (congrArg (s • ·) ((LinearMap.map_smul₂ (glueChain K d _ _ _) _ _ _).trans
        (congrArg (_ • ·) (boundaryChain_comp_surfaceRelabel f.symm z.1).symm))).trans
          ((smul_comm s _ _).trans
            (congrArg (_ • ·) (map_smul (boundaryChain K d _ β) s _).symm))
    · exact smul_comp_surfaceRelabel f.symm (mul_comm s s' ▸ hs') z.1
    · exact smul_comp_surfaceRelabel f hs' w.1
  refine ⟨F ∘ₗ r ∘ₗ E, fun y => ?_, (hE.comp hq).comp hF⟩
  have h₁ : (F (r (E y))).1 = s • glueChain K d _ _ _ (glueChain K d _ _ _
      (glueChain K d _ _ _ y (surfaceRelabel K d e)) x') (surfaceRelabel K d f.symm) :=
    congrArg (fun w => s • glueChain K d _ _ _ w (surfaceRelabel K d f.symm)) (hr (E y))
  exact h₁.trans (comp_eq_of_renumbered h y)

end Caps

end FurtherNotions.CircleCap
