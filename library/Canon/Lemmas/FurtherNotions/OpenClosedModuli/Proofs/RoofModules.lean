/-
Cells and surfaces with outgoing circles, as modules over the roof.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.CapsUnderPullback
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Outgoing circles over the roof

Caps turn the outgoing circles of cells and of surfaces into open boundaries.  By the roof over the
two categories of open surfaces the morphisms into a boundary with circles are the same in both
categories, as modules over the roof.

## Main results

* `FurtherNotions.OpenClosedModuli.correspond_caps`: **the caps by cells and by surfaces correspond.**
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension StatementNotions.OpenModuli
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

open CircleCap CircleCapping

omit [CharZero K] in
/-- Surfaces with given rims, after the filling systems are forgotten. -/
theorem toSurfaceClasses_proj {β : OpenBoundary L} (J : Set (Fin β.1.numOpen)) (α : OpenBoundary L)
    (x : ((flaggedSurfaces (orientationTheory L)).hom α β).Chains K d) :
    ((orientedFamilyMap L).functor.map α β).mapChains K d
      (((flaggedSurfacesToSurfaces (orientationTheory L)).map α β).mapChains K d
        (((flaggedRims (orientationTheory L) J).part α).proj K d x)) =
      (((surfaceRims (detOrientationTheory L) J).classes).part α).proj K d
        (((orientedFamilyMap L).functor.map α β).mapChains K d
          (((flaggedSurfacesToSurfaces (orientationTheory L)).map α β).mapChains K d x)) := by
  rw [((flaggedRims (orientationTheory L) J).part α).proj_mapChains
    ((surfaceRims (orientationTheory L) J).classes.part α) _
      (flaggedSurfacesToSurfaces_mem_iff _ J) x]
  exact ((surfaceRims (orientationTheory L) J).classes.part α).proj_mapChains
    ((surfaceRims (detOrientationTheory L) J).classes.part α) _ (orientedFamilyMap_mem_iff J) _

theorem toClasses_ofClasses {X Y : (StatementNotions.OpenModuli.surfaceCategory L).ChainCategory K d}
    (f : X ⟶ Y) : (ModuliChains.toClasses K d L).map ((ModuliChains.ofClasses K d L).map f) = f :=
  (SurfaceChains.equiv K d X.boundary Y.boundary).apply_symm_apply f

theorem toClasses_forgetFlags {X Y : (flaggedSurfaces (orientationTheory L)).ChainCategory K d}
    (f : X ⟶ Y) : ((forgetFlags K d L).comp (ModuliChains.toClasses K d L)).map f =
      (toSurfaceClasses K d L).map f :=
  toClasses_ofClasses ((toSurfaceClasses K d L).map f)

theorem isQuasiFullyFaithful_toClasses_forgetFlags :
    IsQuasiFullyFaithful ((forgetFlags K d L).comp (ModuliChains.toClasses K d L)) :=
  (((isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d).comp
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
      bijective_classMap_orientedFamilyMap)).comp
        (ModuliChains.isQuasiFullyFaithful_ofClasses K d L)).comp
          (ModuliChains.isQuasiFullyFaithful_toClasses K d L)

/-- **Surfaces with outgoing circles, over the roof.** The caps of the circles of `β` by cells and
by surfaces correspond. -/
theorem correspond_caps {β : OpenClosedBoundary L} {b : L} {β' : OpenBoundary L}
    {J : Set (Fin β'.1.numOpen)} {km : SurfaceChains (det K d β β'.1)}
    {kc : ChainFactorization.SurfaceChains K d β β'.1} (hm : IsCapChain J km)
    (hc : IsCaps b J β.numClosed kc) :
    Correspond (roofCells K d L) (roofChains K d L) (v := roofObj K d β')
      (show (⟨β⟩ : OpenClosed K d L) ⟶ (roofCells K d L).obj (roofObj K d β') from kc)
      (show (⟨β⟩ : OpenClosedChains K d L) ⟶ (roofChains K d L).obj (roofObj K d β') from km) := by
  let T := orientationTheory L
  let v := roofObj K d β'
  let k : ℤ := β.numClosed * d
  let S : Summand (homFunctor (.id K _) v.snd) := (flaggedRims T J).summand (.id K _)
  let S₁ : Summand (homFunctor (.id K _) ((forgetStructures K d L).obj v.snd)) :=
    (fillingRims T J).summand (.id K _)
  let S₂ : Summand (homFunctor (.id K _)
      ((ModuliChains.toClasses K d L).obj ((forgetFlags K d L).obj v.snd))) :=
    (surfaceRims (detOrientationTheory L) J).classes.summand (.id K _)
  have hα : IsCap (openInclusion K d L) (toFlags K d L) S₁ k
    (show (⟨β⟩ : OpenClosed K d L) ⟶ (openInclusion K d L).obj v.fst from kc) v.hom :=
    isCellCap_of_isCaps (e := ⟨β⟩) hc
  have hα' : IsCap (OpenClosedChains.openInclusion K d L) (ModuliChains.toClasses K d L) S₂ k
    (show (⟨β⟩ : OpenClosedChains K d L) ⟶ (OpenClosedChains.openInclusion K d L).obj
      ((forgetFlags K d L).obj v.snd) from km) (𝟙 _) := hm.isModuliCap
  have h₁ (a) (x : a ⟶ v.snd) : (forgetStructures K d L).map (S.proj a x) =
      S₁.proj _ ((forgetStructures K d L).map x) :=
    ((flaggedRims T J).part a.boundary).proj_mapChains ((fillingRims T J).part a.boundary) _
      (flaggedSurfacesToFlags_mem_iff T J) x
  have h₂ (a) (x : a ⟶ v.snd) :
      (ModuliChains.toClasses K d L).map ((forgetFlags K d L).map (S.proj a x)) =
        S₂.proj ((ModuliChains.toClasses K d L).obj ((forgetFlags K d L).obj a))
          ((ModuliChains.toClasses K d L).map ((forgetFlags K d L).map x)) :=
    (toClasses_forgetFlags _).trans ((toSurfaceClasses_proj J a.boundary x).trans
      (congrArg (S₂.proj ((ModuliChains.toClasses K d L).obj ((forgetFlags K d L).obj a)))
        (toClasses_forgetFlags x)).symm)
  exact correspond_of_isCap (F := toFlags K d L) (G := forgetStructures K d L)
    (f := openInclusion K d L) (H := forgetFlags K d L) (g := ModuliChains.toClasses K d L)
    (i := OpenClosedChains.openInclusion K d L) (k := k) (v := v) (S := S) (S₁ := S₁) (S₂ := S₂)
    (bijective_map_openInclusion K d L) (OpenClosedChains.bijective_map_openInclusion K d L) h₁ h₂
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d) isQuasiFullyFaithful_toClasses_forgetFlags hα
    hα'

end FurtherNotions.OpenClosedModuli
