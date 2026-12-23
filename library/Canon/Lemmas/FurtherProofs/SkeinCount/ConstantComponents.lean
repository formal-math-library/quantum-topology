/-
Perturbations at the constant components of maps.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.StatementNotions.OpenModuli.BorderedSurface

/-!
# Perturbations and constant components

A perturbation is given for the maps of Riemann surfaces with boundary that are constant on no
component.  It extends to all maps: the components on which a map is constant get no perturbation.

## Main definitions

* `Supplements.barePart hf hL`: the part of a map on the components on which it is not constant.

## Main results

* `Supplements.exists_perturbation_extension`: the extension of a perturbation to all maps.
-/

open Filter Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace Supplements

attribute [local instance] StatementNotions.OpenModuli.borderedRiemannSurface_opens

section BarePart

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The components of the domain on which a map is not constant form an open and closed set. -/
theorem isClopen_setOf_exists_ne (f : S → X) :
    IsClopen {p | ∃ q ∈ connectedComponent p, f q ≠ f p} := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have h {p q : S} (hq : q ∈ connectedComponent p) (hp : ∃ r ∈ connectedComponent p, f r ≠ f p) :
      ∃ r ∈ connectedComponent q, f r ≠ f q := by
    rw [← connectedComponent_eq hq]
    by_cases hpq : f p = f q
    · rwa [← hpq]
    · exact ⟨p, mem_connectedComponent, hpq⟩
  have hn (p : S) : connectedComponent p ∈ 𝓝 p :=
    isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine ⟨⟨isOpen_iff_mem_nhds.2 fun p hp => mem_of_superset (hn p) fun q hq hq' => hp ?_⟩,
    isOpen_iff_mem_nhds.2 fun p hp => mem_of_superset (hn p) fun q hq => h hq hp⟩
  exact h (connectedComponent_eq hq ▸ mem_connectedComponent) hq'

variable [TopologicalSpace X] {L : Set X} [BorderedRiemannSurface S] [CompactSpace S]

/-- The part of a map on the components of its domain on which it is not constant. -/
def barePart {f : S → X} (hf : Continuous f) (hL : MapsTo f ((𝓡∂ 2).boundary S) L) :
    BareMap L where
  carrier := (⟨_, (isClopen_setOf_exists_ne f).isOpen⟩ : Opens S)
  compactSpace := isCompact_iff_compactSpace.1 (isClopen_setOf_exists_ne f).isClosed.isCompact
  toFun p := f p
  continuous_toFun := hf.comp continuous_subtype_val
  mapsTo_boundary p hp := hL (by rwa [ModelWithCorners.boundary_open] at hp)
  isBare p := by
    obtain ⟨q, hq, hne⟩ := p.2
    have h1 := (isClopen_setOf_exists_ne f).connectedComponent_subset p.2
    refine ⟨⟨q, h1 hq⟩, ?_, hne⟩
    exact (isPreconnected_connectedComponent.preimage_of_isOpenMap Subtype.val_injective
      (isClopen_setOf_exists_ne f).isOpen.isOpenEmbedding_subtypeVal.isOpenMap
      (by simpa using h1)).subset_connectedComponent mem_connectedComponent hq

end BarePart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}

open Classical in
/-- The branches of a perturbation at the components of a domain on which the map is not constant,
and no perturbation at the others. -/
def extendedBranch (Λ : Perturbation σ J L) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {f : S → X}
    (hf : Continuous f) (hL : MapsTo f ((𝓡∂ 2).boundary S) L) (k : Fin Λ.number) (p : S) :
    ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  if h : ∃ q ∈ connectedComponent p, f q ≠ f p then
    Λ.branch (barePart hf hL) k (⟨p, h⟩ : (⟨_, (isClopen_setOf_exists_ne f).isOpen⟩ : Opens S))
  else J

/-- The branches at a map depend smoothly on the point of its domain. -/
theorem contMDiff_extendedBranch (Λ : Perturbation σ J L) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {f : S → X}
    (hf : Continuous f) (hL : MapsTo f ((𝓡∂ 2).boundary S) L) (k : Fin Λ.number) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : S × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (extendedBranch Λ hf hL k q.1 q.2) := by
  classical
  rintro ⟨p, x⟩
  have hU := isClopen_setOf_exists_ne f
  by_cases hp : ∃ q ∈ connectedComponent p, f q ≠ f p
  · let U : Opens S := ⟨_, hU.isOpen⟩
    let r : S → U := fun q => if h : q ∈ U then ⟨q, h⟩ else ⟨p, hp⟩
    have hr : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ r p := by
      refine (ContMDiffAt.subtypeVal_comp_iff U r p).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
      filter_upwards [hU.isOpen.mem_nhds hp] with q hq
      exact congrArg Subtype.val (dif_pos hq)
    have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) ((𝓡∂ 2).prod 𝓘(ℝ, E)) ∞
        (fun q : S × X => ((r q.1, q.2) : U × X)) (p, x) :=
      (ContMDiffAt.comp (p, x) hr contMDiffAt_fst).prodMk contMDiffAt_snd
    refine (((Λ.contMDiff (barePart hf hL) k) (r p, x)).comp (p, x) h1).congr_of_eventuallyEq ?_
    filter_upwards [(hU.isOpen.preimage continuous_fst).mem_nhds hp] with q hq
    have h2 : extendedBranch Λ hf hL k q.1 = Λ.branch (barePart hf hL) k (r q.1) :=
      (dif_pos hq).trans (congrArg (Λ.branch (barePart hf hL) k) (dif_pos hq).symm)
    rw [h2]
    rfl
  · refine ((Λ.isTamed.contMDiff.comp contMDiff_snd) (p, x)).congr_of_eventuallyEq ?_
    filter_upwards [(hU.compl.isOpen.preimage continuous_fst).mem_nhds hp] with q hq
    rw [show extendedBranch Λ hf hL k q.1 = J from dif_neg hq]
    rfl

/-- **A perturbation extends to all maps.**  Constant components allowed, each map of a compact
Riemann surface with boundary gets as many branches.  They are smooth and tame, there is no
perturbation at the components on which the map is constant, and at the others the branches are
those of the bare map that the map is there, up to order. -/
theorem exists_perturbation_extension (Λ : Perturbation σ J L) :
    ∃ B : ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (f : S → X), Continuous f →
        MapsTo f ((𝓡∂ 2).boundary S) L → Fin Λ.number → S →
          ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (f : S → X) (hf : Continuous f)
        (hL : MapsTo f ((𝓡∂ 2).boundary S) L),
        (∀ k, ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          fun q : S × X => Bundle.TotalSpace.mk'
            (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
            (B S f hf hL k q.1 q.2)) ∧
        (∀ k p, σ.IsTamed (B S f hf hL k p)) ∧
        (∀ k p, (∀ q ∈ connectedComponent p, f q = f p) → B S f hf hL k p = J) ∧
        ∀ (u : BareMap L) (U : Opens S), (∀ p, p ∈ U ↔ ∃ q ∈ connectedComponent p, f q ≠ f p) →
          ∀ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U, BorderedRiemannSurface.IsBiholomorphism e →
            (∀ p, f (e p) = u.toFun p) →
              ∃ π : Equiv.Perm (Fin Λ.number), ∀ k p x,
                B S f hf hL (π k) (e p) x = Λ.branch u k p x := by
  have hpos {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [BorderedRiemannSurface S] [CompactSpace S] {f : S → X} (hf : Continuous f)
      (hL : MapsTo f ((𝓡∂ 2).boundary S) L) (k : Fin Λ.number)
      (p : (⟨_, (isClopen_setOf_exists_ne f).isOpen⟩ : Opens S)) :
      extendedBranch Λ hf hL k p = Λ.branch (barePart hf hL) k p := dif_pos p.2
  refine ⟨fun S _ _ _ _ f hf hL => extendedBranch Λ hf hL, fun S _ _ _ _ f hf hL =>
    ⟨contMDiff_extendedBranch Λ hf hL, fun k p => ?_, fun k p h => dif_neg ?_,
      fun u U hU e he hue => ?_⟩⟩
  · show σ.IsTamed (extendedBranch Λ hf hL k p)
    rw [extendedBranch]
    split_ifs
    exacts [Λ.isTamed_branch _ k _, Λ.isTamed]
  · exact fun ⟨q, hq, hne⟩ => hne (h q hq)
  · obtain rfl : U = ⟨_, (isClopen_setOf_exists_ne f).isOpen⟩ := Opens.ext (Set.ext hU)
    obtain ⟨π, hπ⟩ := Λ.branch_isomorphic u (barePart hf hL) e he (funext hue)
    exact ⟨π, fun k p x => (congrFun (hpos hf hL (π k) (e p)) x).trans (hπ k p x)⟩

end Supplements
