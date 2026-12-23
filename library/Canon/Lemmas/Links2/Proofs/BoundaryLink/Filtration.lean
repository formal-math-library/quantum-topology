/-
The two notions of a boundary link and of a finite type invariant of homology spheres agree.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.HomologySphere.FiniteType
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Links2.Proofs.BoundaryLink.SeifertSurface

/-!
# Boundary links and finite type invariants of homology spheres

A boundary link is a link whose components bound disjoint Seifert surfaces.  The library gives
these surfaces as subsets flattened by charts, the proof as embedded smooth surfaces with an
orientation; both describe the same links.  So the filtrations of the free module on the classes
of homology spheres by surgery on boundary links agree, and the finite type invariants too.

## Main results

* `Published2.Links.BoundaryLink.isBoundaryLink_iff`: boundary links.
* `Published2.Links.BoundaryLink.isUnitFramedBoundaryLink_circleTube_iff`: boundary links with
  framings `1` and `-1`.
* `Published2.Links.BoundaryLink.map_boundaryLinkFiltration`: the filtrations.
* `Published2.Links.BoundaryLink.isFiniteTypeInvariant_iff`: the finite type invariants.
-/

open Function Manifold Manifold3 Set Topology
open scoped ContDiff

noncomputable section

namespace Published2.Links.BoundaryLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- **The two notions of a boundary link agree.**  Let `L` be a link in a Hausdorff 3-manifold and
`τ` a family of solid tori around its components, as a framed link is given in the proof.  The
cores of `τ` bound disjoint embedded oriented surfaces (`Canon.IsBoundaryLink`) exactly when `L`
is a boundary link in the sense of the library (`Knot.Link.IsBoundaryLink`). -/
theorem isBoundaryLink_iff [T2Space M] (L : Knot.Link (𝓡 3) M n) {τ : Fin n → Circle × ℂ → M}
    (hτ : ∀ i, Canon.coreCircle (τ i) = range (L i)) :
    Canon.IsBoundaryLink τ ↔ L.IsBoundaryLink := by
  have hK : ∀ i, (L.component i).carrier = Canon.coreCircle (τ i) := fun i => by
    rw [hτ, Knot.Link.carrier_component]
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S, fun i => ?_, hS⟩
    obtain ⟨F, _, _, _, _, _, _, o, f, hf, hs, hd, hfS, hb⟩ := h i
    rw [← hfS]
    exact isSeifertSurface_range o hf hs hd (hb.trans (hK i).symm)
  · rintro ⟨S, h, hS⟩
    refine ⟨S, hS, fun i => ?_⟩
    obtain ⟨cs, hm, o, hs, hd, hb⟩ := exists_structure_of_isSeifertSurface (h i)
    refine ⟨S i, inferInstance, cs, hm, inferInstance,
      isCompact_iff_compactSpace.1 (h i).isCompact,
      isConnected_iff_connectedSpace.1 (h i).isConnected, o, Subtype.val, IsEmbedding.subtypeVal,
      hs, hd, Subtype.range_val, ?_⟩
    rw [hb, Subtype.image_preimage_val, ← hK i]
    exact inter_eq_right.2 (h i).carrier_subset

/-- **The two notions of a unit-framed boundary link agree.**  Let `T` be an orientation preserving
tube around the link `L`, by which the library frames it.  The solid tori of `T` are a boundary
link with framings `1` and `-1` in the sense of the proof (`Canon.IsUnitFramedBoundaryLink`)
exactly when `L` is a boundary link and the framings of `T` are `1` and `-1`
(`Knot.Tube.HasUnitFraming`).  Every framed link of the proof comes from such a tube
(`Canon.IsFramedLinkTubes.exists_tube`). -/
theorem isUnitFramedBoundaryLink_circleTube_iff [T2Space M] {L : Knot.Link (𝓡 3) M n}
    (T : Knot.Tube L) {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o) :
    Canon.IsUnitFramedBoundaryLink o.toOther T.circleTube ↔
      L.IsBoundaryLink ∧ T.HasUnitFraming := by
  have hB := isBoundaryLink_iff L T.coreCircle_circleTube
  constructor
  · rintro ⟨-, hu, hb⟩
    choose ε hε using hu
    exact ⟨hB.1 hb, ε, fun i => (T.hasFraming_iff_isSeifertFramedTube hT i _).2 (hε i)⟩
  · rintro ⟨hL, ε, hε⟩
    exact ⟨T.isFramedLinkTubes_circleTube hT,
      fun i => ⟨ε i, (T.hasFraming_iff_isSeifertFramedTube hT i _).1 (hε i)⟩, hB.2 hL⟩

/-- **The two filtrations by boundary links agree.**  The bijection between the classes of integral
homology spheres carries the term of index `d` of `HomologySphere.boundaryLinkFiltration` onto
that of `Canon.boundaryLinkFiltration`. -/
theorem map_boundaryLinkFiltration (R : Type) [CommRing R] (d : ℕ) :
    (HomologySphere.boundaryLinkFiltration R d).map
        (Finsupp.lmapDomain R R HomologySphereClass.otherEquiv) =
      Canon.boundaryLinkFiltration R d := by
  classical
  rw [HomologySphere.boundaryLinkFiltration, Submodule.map_span, Canon.boundaryLinkFiltration]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨M, L, T, hM, hL, hu, W, hW, hsurg, rfl⟩, rfl⟩
    have hT : T.PreservesOrientation M.orientation := fun i => by
      obtain ⟨c, e, L', T', hT', hS⟩ := hsurg Finset.univ
      have h := hS.2.1 (e.symm ⟨i, Finset.mem_univ i⟩)
      rwa [hT', e.apply_symm_apply] at h
    exact ⟨Canon.OrientedHomologySphere.ofBundled M hM, T.circleTube,
      fun s => Canon.OrientedHomologySphere.ofBundled (W s) (hW s),
      (isUnitFramedBoundaryLink_circleTube_iff T hT).2 ⟨hL, hu⟩,
      fun s => (hsurg s).isFramedSurgery,
      HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
  · rintro _ ⟨P, τ, N, hτ, hsurg, rfl⟩
    let M := BordismB.ClosedOrientedManifold.ofOther P.toClosedOrientedManifold
    let W := fun s => BordismB.ClosedOrientedManifold.ofOther (N s).toClosedOrientedManifold
    have hM := Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther P
    have hW := fun s => Canon.OrientedHomologySphere.isIntegralHomologySphere_ofOther (N s)
    obtain ⟨L, T, hT, hTe, rfl⟩ :=
      Canon.IsFramedLinkTubes.exists_tube (o := M.orientation) hτ.1
    obtain ⟨hL, hu⟩ := (isUnitFramedBoundaryLink_circleTube_iff T hT).1 hτ
    refine ⟨_, ⟨M, L, T, hM, hL, hu, W, hW, fun s => ?_, rfl⟩,
      HomologySphereClass.lmapDomain_otherEquiv_sum R W hW⟩
    simp only [hTe]
    exact Clasper.isTubeSurgery_of_isFramedSurgery (oM := M.orientation)
      (oN := (W s).orientation) (hsurg s)

/-- The free modules on the two sets of classes of homology spheres are isomorphic, by the
bijection of the classes. -/
def freeModuleEquiv (R : Type) [CommRing R] :
    (HomologySphereClass →₀ R) ≃ₗ[R] (Canon.HomologySphereClass →₀ R) :=
  Finsupp.domLCongr HomologySphereClass.otherEquiv

theorem freeModuleEquiv_eq (R : Type) [CommRing R] :
    (freeModuleEquiv R : (HomologySphereClass →₀ R) →ₗ[R] Canon.HomologySphereClass →₀ R) =
      Finsupp.lmapDomain R R HomologySphereClass.otherEquiv :=
  LinearMap.ext fun x => Finsupp.equivMapDomain_eq_mapDomain _ x

/-- The finite type invariants of the proof, with values in any module `A`, are the linear maps
from the free module on the classes of homology spheres to `A` which vanish on the term of index
`d + 1` of one of the three filtrations of the library. -/
theorem isFiniteTypeHomologySphereInvariant_iff {R : Type} [CommRing R] {A : Type*}
    [AddCommGroup A] [Module R A] (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] A) :
    Canon.IsFiniteTypeHomologySphereInvariant
        (fun k => (F k).map (freeModuleEquiv R : _ →ₗ[R] Canon.HomologySphereClass →₀ R)) d
        (v ∘ₗ ((freeModuleEquiv R).symm : _ →ₗ[R] HomologySphereClass →₀ R)) ↔
      (F = HomologySphere.algebraicallySplitFiltration R ∨
        F = HomologySphere.boundaryLinkFiltration R ∨ F = HomologySphere.yGraphFiltration R) ∧
      F (d + 1) ≤ LinearMap.ker v := by
  have key : ∀ (G : ℕ → Submodule R (HomologySphereClass →₀ R))
      (G' : ℕ → Submodule R (Canon.HomologySphereClass →₀ R)),
      (∀ k, (G k).map (Finsupp.lmapDomain R R HomologySphereClass.otherEquiv) = G' k) →
      ((fun k => (F k).map (freeModuleEquiv R : _ →ₗ[R] Canon.HomologySphereClass →₀ R)) = G' ↔
        F = G) := fun G G' h => by
    rw [← funext h, funext_iff, funext_iff, ← freeModuleEquiv_eq]
    exact forall_congr' fun k =>
      (Submodule.map_injective_of_injective (freeModuleEquiv R).injective).eq_iff
  refine and_congr (or_congr (key _ _ fun k => map_asFiltration_eq R k)
    (or_congr (key _ _ fun k => map_boundaryLinkFiltration R k)
      (key _ _ fun k => Clasper.map_yFiltration_eq R k))) ?_
  rw [Canon.VanishesAboveDegree, Submodule.map_le_iff_le_comap, ← LinearMap.ker_comp,
    LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id]

/-- **The two notions of a finite type invariant of homology spheres agree.**  A linear form `v`
on the free module is a finite type invariant of degree `d` for the filtration `F` in the sense
of the library (`HomologySphere.IsFiniteTypeInvariant`) exactly when it is one in the sense of
the proof (`Canon.IsFiniteTypeHomologySphereInvariant`) for the same filtration, both read in the
classes of homology spheres of the proof.  This holds for all `F`, `d` and `v`. -/
theorem isFiniteTypeInvariant_iff {R : Type} [CommRing R]
    (F : ℕ → Submodule R (HomologySphereClass →₀ R)) (d : ℕ)
    (v : (HomologySphereClass →₀ R) →ₗ[R] R) :
    HomologySphere.IsFiniteTypeInvariant F d v ↔
      Canon.IsFiniteTypeHomologySphereInvariant
        (fun k => (F k).map (freeModuleEquiv R : _ →ₗ[R] Canon.HomologySphereClass →₀ R)) d
        (v ∘ₗ ((freeModuleEquiv R).symm : _ →ₗ[R] HomologySphereClass →₀ R)) :=
  (isFiniteTypeHomologySphereInvariant_iff F d v).symm

end Published2.Links.BoundaryLink

end
