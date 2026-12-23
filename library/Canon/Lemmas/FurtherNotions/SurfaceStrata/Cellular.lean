/-
A surface that a list presents is made of discs and annuli.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.CappedDisc
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Model
import Canon.Lemmas.FurtherNotions.SurfaceStrata.PieceHomeo
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Reading

/-!
# Surfaces presented by lists are made of discs and annuli

The coordinate of an annulus shows that its component is a sphere with two holes and that its
interior is the standard annulus of modulus `1`.

## Main results

* `FurtherNotions.SurfaceStrata.Presents.isCellular`: the surface is made of discs and annuli.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Set TopologicalSpace
open scoped Manifold

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- An isomorphism of two open parts is holomorphic as a map of surfaces. -/
theorem mdifferentiable_restrict {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {U : Opens X} {V : Opens Y} {Φ : X → Y} {Ψ : Y → X}
    (m : PieceMap True (U : Set X) V Φ Ψ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (m.bijOn.mapsTo.restrict : U → V) := fun x => by
  have h := m.mdifferentiableOn trivial
  rw [U.isOpen.interior_eq] at h
  have h1 := (h.mdifferentiableAt (U.isOpen.mem_nhds x.2)).comp x
    (contMDiff_subtype_val.mdifferentiable one_ne_zero x)
  rw [← mdifferentiableWithinAt_univ] at h1 ⊢
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 h1

section Ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {Q : Set X}
  {Φ : ℂ → X} {Ψ : X → ℂ}

/-- The interior of a ring is an annulus of modulus `1`. -/
theorem isAnnulusOfModulus_of_pieceMap (m : PieceMap True ring Q Φ Ψ) :
    RiemannSurface.IsAnnulusOfModulus (⟨interior Q, isOpen_interior⟩ : Opens X) 1 := by
  have m' : PieceMap True (⟨interior Q, isOpen_interior⟩ : Opens X) (standardAnnulus 1 : Set ℂ)
      Ψ Φ := by
    have hA : (standardAnnulus 1 : Set ℂ) = interior ring := by
      ext z
      rw [mem_interior_ring, ← one_add_one_eq_two]
      rfl
    have hi := m.symm.invOn.mono interior_subset interior_subset
    rw [hA]
    exact ⟨hi.bijOn m.symm.mapsTo_interior m.mapsTo_interior, hi,
      m.symm.continuousOn.mono interior_subset, m.continuousOn.mono interior_subset,
      fun h => (m.symm.mdifferentiableOn h).mono interior_subset⟩
  exact ⟨one_pos, ⟨⟨⟨m'.bijOn.mapsTo.restrict, m'.symm.bijOn.mapsTo.restrict,
    fun x => Subtype.ext (m'.invOn.1 x.2), fun y => Subtype.ext (m'.invOn.2 y.2)⟩,
    mdifferentiable_restrict m', mdifferentiable_restrict m'.symm⟩⟩⟩

end Ring

section Genus

open Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

/-- A component that is a ring with two holes filled is a sphere. -/
theorem hasGenus_zero_of_pieceMap {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] {n : ℕ} {c : BoundaryCoordinates X n} {i j : Fin n}
    (hij : i ≠ j) (h : ∀ k, c.point k ∈ connectedComponent (c.point i) ↔ k = i ∨ k = j)
    {Φ : ℂ → X} {Ψ : X → ℂ} (f : PieceMap True ring (piece c j) Φ Ψ) {μ ζ : Circle}
    (h1 : Φ 1 = c.boundaryParam j μ) (h2 : Φ 2 = c.boundaryParam i ζ) :
    Surface.HasGenus (connectedComponent (c.point i)) 0 := by
  let e := Finite.equivFin (Fin 1 ⊕ (univ : Set (Fin 1)))
  let k : (univ : Set (Fin 1)) := ⟨0, trivial⟩
  have hk : e (.inl k) ≠ e (.inr k) := fun h => Sum.inl_ne_inr (e.injective h)
  have f' := pieceMap_copy k
  obtain ⟨χ, ω, hχ, hω⟩ := exists_rimMaps hij h f h1 h2
  obtain ⟨χ', ω', hχ', hω'⟩ := exists_rimMaps hk (point_mem_ring_iff k) f'
    (boundaryParam_inr_one k).symm (boundaryParam_inl_one _).symm
  have m := f.comp f'.symm
  rw [piece, piece, ← connectedComponent_eq ((h j).2 (.inr rfl)),
    ← connectedComponent_eq ((point_mem_ring_iff k _).2 (.inr rfl))] at m
  refine (hasGenus_iff_of_homeo_two hk hij (point_mem_ring_iff k) h (ψ₁ := χ'.symm.trans χ)
    (ψ₂ := ω'.symm.trans ω) m.bijOn m.invOn m.continuousOn m.continuousOn_symm (fun η => ?_)
    (fun η => ?_) 0).2 (hasGenus_point _)
  · obtain ⟨η, rfl⟩ := χ'.surjective η
    rw [← hχ', Function.comp_apply, f'.invOn.1 (by norm_num [ring, Circle.norm_coe]), hχ,
      Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  · obtain ⟨η, rfl⟩ := ω'.surjective η
    rw [← hω', Function.comp_apply, f'.invOn.1 (by norm_num [ring, Circle.norm_coe]), hω,
      Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

end Genus

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β} {l : CellList α β}

/-- A surface that a list presents is made of discs and annuli. -/
theorem Presents.isCellular (h : Presents S l) : S.IsCellular := by
  have := S.compactSpace
  obtain ⟨R⟩ := h
  intro k
  obtain ⟨i, ⟨hi, hk⟩, -⟩ := R.existsUnique_hole (S.coords.point k)
  have he := connectedComponent_eq hk
  obtain h | ⟨c, ζ, hS, hi, Φ, ⟨⟨Ψ, f⟩, h1⟩, h2⟩ | h : BoundsDisc S.coords i ∨
      (∃ c ζ, IsCutEnd S c i ζ) ∨ S.IsExceptionalAnnulus i := by
    have h := R.describes i hi
    generalize R.items i = g at h
    cases h with
    | freeDisc h => exact .inl h
    | disc h => exact .inl h
    | annulus h => exact .inr (.inl ⟨_, _, h⟩)
    | freeAnnulus h => exact .inr (.inl ⟨_, _, h⟩)
    | exceptional h => exact .inr (.inr h)
  · refine ⟨he ▸ h.1, .inl ?_⟩
    rw [he]
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ((h.2 _ a.2).trans
      (h.2 _ b.2).symm)⟩, ⟨i, mem_connectedComponent⟩⟩
  · have hc := (hS _).2 (.inr rfl)
    refine ⟨he ▸ hasGenus_zero_of_pieceMap hi hS f h1 h2, .inr (.inl ⟨⟨_, mem_range_self c,
      he ▸ hc⟩, ?_⟩)⟩
    rw [piece, ← connectedComponent_eq hc, ← he] at f
    exact isAnnulusOfModulus_of_pieceMap f
  · refine ⟨he ▸ h.1, .inr (.inr ?_)⟩
    rw [BorderedNodalSurface.IsExceptionalAnnulus, he]
    exact h

end FurtherNotions.SurfaceStrata
