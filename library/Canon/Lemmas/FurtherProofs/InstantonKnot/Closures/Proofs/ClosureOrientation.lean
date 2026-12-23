/-
Orientations of closures.
-/
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureSides
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KeepsSign

/-!
# Orientations of closures

The interior of a sutured manifold lies in its closures by a local diffeomorphism that preserves
orientation.  So a bijection of two closures that is the inclusion there keeps local signs.

## Main results

* `InstantonKnot.isLocalDiffeomorphAt_inclM`, `InstantonKnot.preservesAt_inclM`: the inclusion.
* `InstantonKnot.keepsSignAt_inclM`: bijections of closures.
-/

open Set Topology Filter Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured Manifold

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M']
  [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}
  {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli} {r : Fin γ.numAnnuli → Circle ≃ₜ Circle}
  {Y Z : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z}

theorem notMem_corners {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) : x ∉ γ.corners := fun h => by
  obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
  exact ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).1
    (γ.collar_subset i (mem_range_self p)) hx

theorem preservesAt_inclM (C : γ.Closure oY) {x : M} (hx : x ∉ γ.corners) :
    o.PreservesAt oY C.inclM x := by
  obtain ⟨b, b', hb, hb', h⟩ := C.positive x hx
  exact Orientation.preservesAt_of_basis rfl b hb b' hb' fun i => (h i).symm

theorem isLocalDiffeomorphAt_inclM (C : γ.Closure oY) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ C.inclM x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx ?_ ?_
  · filter_upwards [(isClosed_corners γ).isOpen_compl.mem_nhds (notMem_corners hx)] with y hy
    exact contMDiffAt_inclM C hy
  · obtain ⟨A, hA, -⟩ := preservesAt_inclM C (notMem_corners hx)
    exact (funext hA : ⇑A = _) ▸ A.bijective

/-- A bijection of two closures that is the inclusion on the sutured manifold keeps local signs
there. -/
theorem keepsSignAt_inclM (hμ : IsSuturedHomeomorph γ γ' μ e r) (C : γ.Closure oY)
    (D : γ'.Closure oZ) {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) {Ψ : Y → Z}
    (hΨ : ∀ x ∉ γ.rMinus, Ψ (C.inclM x) = D.inclM (μ x)) :
    KeepsSignAt oY oZ Ψ (C.inclM x) := by
  rintro f U y s hU hfU - hyU hfx hs
  have hf := hfU.continuousAt (hU.mem_nhds hyU)
  have hx0 : x ∉ γ.rMinus := fun h0 => ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x).1
    (γ.boundary_eq.superset (.inl (.inl (.inr h0)))) hx
  have hΨ' := eventually_of_mem (γ.isClosed_rMinus.isOpen_compl.mem_nhds hx0) hΨ
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_inclM C hx
  have hyΦ : C.inclM x ∈ Φ.target := by rw [hΦ hxΦ]; exact Φ.map_source hxΦ
  let k : Y → M := Φ.symm
  have hk : k (C.inclM x) = x := (congrArg k (hΦ hxΦ)).trans (Φ.left_inv hxΦ)
  have hkc : ∀ y ∈ Φ.target, ContinuousAt k y := fun y hy =>
    Φ.symm.contMDiffOn.continuousOn.continuousAt (Φ.open_target.mem_nhds hy)
  have hkd : MDifferentiableAt (𝓡 3) (𝓡∂ 3) k (C.inclM x) :=
    Φ.symm.mdifferentiableAt (by simp) hyΦ
  have hkp : oY.PreservesAt o k (C.inclM x) := by
    refine Orientation.PreservesAt.of_comp_right (preservesAt_inclM C (notMem_corners hx)) ?_ hkd
      ((isLocalDiffeomorphAt_inclM C hx).mdifferentiableAt (by simp))
    refine (Orientation.preservesAt_id o x).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with z hz
    exact ((congrArg k (hΦ hz)).trans (Φ.left_inv hz)).symm
  have h1 : o.HasLocalSign (k ∘ f) y s := hasLocalSign_comp hf BoundarylessManifold.isInteriorPoint
    (hfx ▸ (eventually_of_mem (Φ.open_target.mem_nhds hyΦ) hkc)) (hfx ▸ hkd) (hfx ▸ hkp) hs
  have hkf : ContinuousAt (k ∘ f) y := ContinuousAt.comp (hfx ▸ hkc _ hyΦ) hf
  have hkfy : (k ∘ f) y = x := (congrArg k hfx).trans hk
  have h2 := h1.comp_homeomorphPreserves hkf (hkfy ▸ hx) hμ.homeomorphPreserves
  have hx' : (𝓡∂ 3).IsInteriorPoint (μ x) :=
    (Brouwer.isInteriorPoint_iff_of_isOpenEmbedding (𝓡∂ 3) (𝓡∂ 3) μ.isOpenEmbedding x).2 hx
  have hμy : (μ ∘ k ∘ f) y = μ x := congrArg μ hkfy
  have h3 := hasLocalSign_comp (g := D.inclM) (μ.continuous.continuousAt.comp hkf) (hμy ▸ hx')
    (.of_forall fun _ => D.inclM.continuous.continuousAt)
    (hμy ▸ (isLocalDiffeomorphAt_inclM D hx').mdifferentiableAt (by simp))
    (hμy ▸ preservesAt_inclM D (notMem_corners hx')) h2
  refine h3.congr ?_
  filter_upwards [hf.preimage_mem_nhds (hfx ▸ Φ.open_target.mem_nhds hyΦ),
    hkf.eventually (hkfy ▸ hΨ'), hkf.preimage_mem_nhds (hkfy ▸ Φ.open_source.mem_nhds hxΦ)]
    with z h4 h5 h6
  refine h5.symm.trans (congrArg Ψ ?_)
  exact (hΦ h6).trans (Φ.right_inv h4)

end FurtherProofs.InstantonKnot
