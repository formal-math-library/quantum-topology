/-
Chains of filling systems of annuli and the chains of annuli over them.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Triangular
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Annulus.Surfaces
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Comparison
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Entries
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.ReachedCells
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.JoinedChains
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Flags

/-!
# Lifting chains of annuli

A cycle of filling systems of annuli with one outgoing boundary comes from a cycle of surfaces with
filling systems, which is homologous to a multiple of any single annulus.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_lift_annulus`
-/

open CategoryTheory Simplicial ChainFactorization ChainFactorization.DerivedExtension Function Set
open StatementNotions.OpenModuli

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

variable {K : Type u} [Field K] {d : ℤ} {X Y : OrientedSimplicialSet.{u}} {φ : X.Hom Y}

/-- Cycles lift along quasi-isomorphisms that are onto. -/
theorem Hom.exists_lift (h : IsHomologyIso (boundary K d X) (boundary K d Y) (φ.mapChains K d))
    (hs : ∀ n, Surjective (φ.toFun n)) {m : ℤ} {y : Y.Chains K d} (hy : y ∈ Y.ofDegree K d m)
    (hy' : boundary K d Y y = 0) :
    ∃ x ∈ X.ofDegree K d m, boundary K d X x = 0 ∧ φ.mapChains K d x = y := by
  have hφ {n : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d n) := φ.mapChains_mem hx
  obtain ⟨x, hx, z, hz, hx', rfl⟩ := GComplex.exists_of_isHomologyIso (M := X.complex K d)
    (N := Y.complex K d) h hφ (x := 0) (zero_mem _) hy (map_zero _)
    (by rw [map_zero, add_zero]; exact hy')
  obtain ⟨w, rfl⟩ := φ.surjective_mapChains hs z
  let w' := DirectSum.decompose (X.ofDegree K d) w (m + 1)
  have hw : φ.mapChains K d w' = φ.mapChains K d w :=
    (GComplex.map_decompose_same (M := X.complex K d) (N := Y.complex K d) hφ w (m + 1)).trans
      (DirectSum.decompose_of_mem_same _ hz)
  refine ⟨boundary K d X w' + x, add_mem ?_ hx, ?_, ?_⟩
  · have h := boundary_mem w'.2
    rwa [add_sub_cancel_right] at h
  · rw [map_add, boundary_boundary, zero_add, ← zero_add (boundary K d X x)]
    exact hx'
  · rw [map_add, ← φ.boundary_mapChains, hw]

end StatementNotions.OpenModuli.OrientedSimplicialSet

namespace FurtherNotions.OpenClosedModuli

open OrientedSimplicialSet SurfaceFamily

variable {L : Type u}

/-- If each incoming boundary is alone on its boundary circle, so is a single outgoing one. -/
theorem next_eq_one {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
    (hβ : β.numOpen = 1) (h : X.HasEntries univ) : X.next = 1 := by
  have h' (i) : X.next (.inl i) = .inl i := h i trivial
  refine Equiv.ext fun k => k.rec h' fun k => ?_
  cases e : X.next (.inr k) with
  | inl i => exact absurd (X.next.injective (e.trans (h' i).symm)) Sum.inr_ne_inl
  | inr k' => exact congrArg Sum.inr (Fin.ext (by omega))

/-- The surfaces of genus zero whose incoming boundaries are alone on their boundary circles, and
which have no free circles if there is one outgoing boundary. -/
def annuliPart (α β : OpenClosedBoundary L) : ModuliPart α β where
  mem X := X.IsReached ∧ X.degree = -α.numOpen ∧ X.HasEntries univ
  mem_of_isSmoothIso h hY := ⟨h.isReached hY.1, h.isPairIso.degree_eq.trans hY.2.1,
    h.hasEntries hY.2.2⟩
  mem_comap_iff θ X := and_congr (isReached_comap_iff X θ)
    (and_congr (by rw [degree_comap]) (hasEntries_comap_iff θ))

variable {α β : OpenBoundary L} {K : Type u} [Field K] {d : ℤ}

/-- **Lifting cycles of annuli.** -/
theorem exists_lift_annulus [CharZero K] (hβ : β.1.numOpen = 1)
    {θ : ((fillingFlags (orientationTheory L)).hom α β).Chains K d}
    (hθ : boundary K d _ θ = 0)
    (hθd : θ ∈ ((fillingFlags (orientationTheory L)).hom α β).ofDegree K d (d * -α.1.numOpen))
    (hθr : θ ∈ reachedChains K d (orientationTheory L) α β (-α.1.numOpen))
    (hθe : ((entriesPart β.1 univ).fillingClasses (orientationTheory L)).proj K d θ = θ)
    {z : FlaggedFamily (orientationTheory L) α.1 β.1 0 Empty}
    (hz : (annuliPart α.1 β.1).mem z.surface) :
    ∃ y ∈ ((flaggedSurfaces (orientationTheory L)).hom α β).ofDegree K d (d * -α.1.numOpen),
      boundary K d _ y = 0 ∧
      ((flaggedSurfacesToFlags (orientationTheory L)).map α β).mapChains K d y = θ ∧
      ∃ r : K, ((flaggedSurfacesToSurfaces (orientationTheory L)).map α β).mapChains K d y -
        r • chain K d (X := (orientedSystem (orientationTheory L)).category.hom α β)
          ((orientedSystem (orientationTheory L)).cls (n := 0) ⟨z.surface, z.orientation⟩) ∈
            LinearMap.range
              (boundary K d ((orientedSystem (orientationTheory L)).category.hom α β)) := by
  let T := orientationTheory L
  let P := annuliPart α.1 β.1
  have h0 : (P.fillingClasses T).proj K d θ = θ := by
    refine Eq.trans (Cone.partChains_eq ?_ hθr) hθe
    rintro n _ ⟨x, ⟨h1, h2⟩, rfl⟩
    by_cases h : x.surface.HasEntries univ
    · rw [Part.proj_chain ((flagClass_mem_fillingClasses_iff (P := P)).2 ⟨h1, h2, h⟩),
        Part.proj_chain ((flagClass_mem_fillingClasses_iff (P := entriesPart β.1 univ)).2 h)]
    · rw [Part.proj_chain_of_not (mt (flagClass_mem_fillingClasses_iff (P := P)).1
          fun h' => h h'.2.2),
        Part.proj_chain_of_not
          (mt (flagClass_mem_fillingClasses_iff (P := entriesPart β.1 univ)).1 h)]
  obtain ⟨y, hy, hy', rfl⟩ := Hom.exists_lift
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d ⟨α⟩ ⟨β⟩) (surjective_flaggedSurfacesToFlags T)
      hθd hθ
  refine ⟨(P.flaggedClasses T).proj K d y, Part.proj_mem _ hy, ?_, ?_, ?_⟩
  · rw [Part.boundary_proj, hy', map_zero]
  · exact (Part.proj_mapChains _ _ _ (P.flaggedSurfacesToFlags_mem_iff T) y).trans h0
  · obtain ⟨r, hr⟩ := P.exists_proj_sub_smul_mem_range (d := d) (isSmooth_orientationTheory L)
      (m := -α.1.numOpen) (fun h => h.2.1) (fun X Y hX hY hX' hY' =>
        exists_isSmoothIso_of_isReached hβ hX' hY' hX.1 hY.1 (next_eq_one hβ hX.2.2)
          (next_eq_one hβ hY.2.2) hX.2.1 hY.2.1) hz
      (((flaggedSurfacesToSurfaces T).map α β).mapChains_mem hy)
    refine ⟨r, ?_⟩
    have h := Part.proj_mapChains (K := K) (d := d) _ _ _ (P.flaggedSurfacesToSurfaces_mem_iff T) y
    exact h ▸ hr

variable (K d α β) in
/-- Filling systems are forgotten. -/
def forgetChains : ((flaggedSurfaces (orientationTheory L)).hom α β).Chains K d →ₗ[K]
    ((StatementNotions.OpenModuli.surfaceCategory L).hom α β).Chains K d :=
  ((orientedFamilyMap L).functor.map α β).mapChains K d ∘ₗ
    ((flaggedSurfacesToSurfaces (orientationTheory L)).map α β).mapChains K d

/-- **Lifting cycles of annuli.** -/
theorem exists_lift_surface [CharZero K] (hβ : β.1.numOpen = 1)
    {θ : ((fillingFlags (orientationTheory L)).hom α β).Chains K d}
    (hθ : boundary K d _ θ = 0)
    (hθd : θ ∈ ((fillingFlags (orientationTheory L)).hom α β).ofDegree K d (d * -α.1.numOpen))
    (hθr : θ ∈ reachedChains K d (orientationTheory L) α β (-α.1.numOpen))
    (hθe : ((entriesPart β.1 univ).fillingClasses (orientationTheory L)).proj K d θ = θ)
    {x : StatementNotions.OpenModuli.OrientedFamily α β 0}
    (hx : (annuliPart α.1 β.1).mem x.1.toOpen) :
    ∃ y ∈ ((flaggedSurfaces (orientationTheory L)).hom α β).ofDegree K d (d * -α.1.numOpen),
      boundary K d _ y = 0 ∧
      ((flaggedSurfacesToFlags (orientationTheory L)).map α β).mapChains K d y = θ ∧
      ∃ r : K, forgetChains α β K d y - r • chain K d x.cls ∈
        LinearMap.range (boundary K d ((StatementNotions.OpenModuli.surfaceCategory L).hom α β)) := by
  let X := x.1.toOpen
  let z : FlaggedFamily (orientationTheory L) α.1 β.1 0 Empty := .ofPair ⟨X, X.detEquiv x.2⟩
  obtain ⟨y, h1, h2, h3, r, w, hw⟩ := exists_lift_annulus hβ hθ hθd hθr hθe (z := z) hx
  let F : ((orientedSystem (orientationTheory L)).category.hom α β).Hom
    ((StatementNotions.OpenModuli.surfaceCategory L).hom α β) := (orientedFamilyMap L).functor.map α β
  refine ⟨y, h1, h2, h3, r, F.mapChains K d w, ?_⟩
  have h4 : F.mapChains K d (chain K d ((orientedSystem (orientationTheory L)).cls (n := 0)
      ⟨X, X.detEquiv x.2⟩)) = chain K d x.cls := by
    refine (F.mapChains_chain _).trans (congrArg (chain K d) ?_)
    exact ((orientedFamilyMap L).classMap_cls _).trans
      ((StatementNotions.OpenModuli.surfaceSystem L).cls_eq_cls.2
        ⟨_, .refl _, isCarried_of_eq (toPair_detEquiv x.2)⟩)
  rw [F.boundary_mapChains, hw, map_sub, map_smul]
  exact congrArg (fun c => forgetChains α β K d y - r • c) h4

end FurtherNotions.OpenClosedModuli
