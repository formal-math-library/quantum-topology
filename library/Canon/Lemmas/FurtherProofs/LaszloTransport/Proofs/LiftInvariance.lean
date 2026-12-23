/-
Flat sections at the pointed curves of two uniformisations of one surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.IsotopyInvariance
import Canon.Lemmas.FurtherProofs.LaszloRoute.PointedCurves
import Canon.Lemmas.FurtherProofs.LaszloTransport.Proofs.Baer
import Canon.Lemmas.FurtherProofs.LaszloTransport.Unmarked

/-!
# Flat sections and uniformisations

Two uniformisations of surfaces by one group differ by a diffeomorphism, which carries the pointed
curve of one to that of the other.  If a map of the half-plane that commutes with the group lifts
it, the diffeomorphism is isotopic to the identity by Baer's theorem, so that flat sections have the
same value at both curves.

## Main results

* `LaszloTransport.exists_diffeomorph_comp_eq`: the diffeomorphism.
* `LaszloTransport.isImage_of_comp_eq`: it carries the pointed curves to one another.
* `LaszloTransport.flatSection_eq_of_lift`: the values of flat sections agree.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks Filter Function LaszloRoute
  LieAlgebra QuantumGroup Set UpperHalfPlane
open scoped Manifold ContDiff MatrixGroups Topology

namespace LaszloTransport

section Diffeomorph

variable {S S' : BordismB.ClosedOrientedManifold 2} {Γ : Subgroup SL(2, ℝ)} {P : ℂ → S.carrier}
  {P' : ℂ → S'.carrier}

/-- A uniformisation by a group factors smoothly through another one by that group. -/
theorem exists_contMDiff_comp_eq (hP : IsSmoothUniformisation S Γ P)
    (hP' : IsSmoothUniformisation S' Γ P') :
    ∃ f : S.carrier → S'.carrier, ContMDiff (𝓡 2) (𝓡 2) ∞ f ∧ ∀ z : ℍ, f (P z) = P' z := by
  have hs := hP.isQuotientCoveringMap.surjective
  let f : S.carrier → S'.carrier := fun y => P' (surjInv hs y : ℍ)
  have hf : ∀ z : ℍ, f (P z) = P' z := fun z => by
    obtain ⟨a, ha⟩ := hP.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (surjInv_eq hs (P z))
    exact (congrArg (fun w : ℍ => P' w) ha).symm.trans (hP'.isQuotientCoveringMap.map_smul a)
  refine ⟨f, fun y => ?_, hf⟩
  obtain ⟨z, rfl⟩ := hs y
  obtain ⟨V, σ, hσ, hz, hσz⟩ := hP.exists_isBranch z
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (P' ∘ σ) (P z) := by
    refine ContMDiffAt.comp _ ?_ (hσ.contMDiffOn.contMDiffAt (hσ.isOpen.mem_nhds hz))
    rw [hσz]
    exact (hP'.isLocalDiffeomorphAt z).contMDiffAt
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hσ.isOpen.mem_nhds hz] with x hx
  exact (congrArg f (hσ.apply_eq x hx)).symm.trans (hf ⟨σ x, hσ.mapsTo hx⟩)

/-- **Two surfaces uniformised by one group are diffeomorphic** over the half-plane. -/
theorem exists_diffeomorph_comp_eq (hP : IsSmoothUniformisation S Γ P)
    (hP' : IsSmoothUniformisation S' Γ P') :
    ∃ φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier, ∀ z : ℍ, φ (P z) = P' z := by
  obtain ⟨f, hf, hfP⟩ := exists_contMDiff_comp_eq hP hP'
  obtain ⟨f', hf', hfP'⟩ := exists_contMDiff_comp_eq hP' hP
  refine ⟨⟨⟨f, f', fun y => ?_, fun y => ?_⟩, hf, hf'⟩, hfP⟩
  · obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective y
    exact (congrArg f' (hfP z)).trans (hfP' z)
  · obtain ⟨z, rfl⟩ := hP'.isQuotientCoveringMap.surjective y
    exact (congrArg f (hfP' z)).trans (hfP z)

/-- A map over the half-plane preserves the orientations. -/
theorem preserves_of_comp_eq (hP : IsSmoothUniformisation S Γ P)
    (hP' : IsSmoothUniformisation S' Γ P') {φ : S.carrier → S'.carrier}
    (hφ : ∀ z : ℍ, φ (P z) = P' z) : S.orientation.Preserves S'.orientation φ := by
  intro y
  obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective y
  obtain ⟨V, σ, hσ, hz, hσz⟩ := hP.exists_isBranch z
  have h1 : S.orientation.PreservesAt S'.orientation (P' ∘ σ) (P z) := by
    refine Manifold.Orientation.PreservesAt.comp ?_ (hσ.preservesAt hP hz) ?_
      ((hσ.contMDiffOn.contMDiffAt (hσ.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))
    · rw [hσz]
      exact hP'.preservesAt z
    · rw [hσz]
      exact (hP'.isLocalDiffeomorphAt z).contMDiffAt.mdifferentiableAt (by simp)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hσ.isOpen.mem_nhds hz] with x hx
  exact (hφ ⟨σ x, hσ.mapsTo hx⟩).symm.trans (congrArg φ (hσ.apply_eq x hx))

end Diffeomorph

variable {M : MarkedSurface} [IsEmpty M.points] {Γ : Subgroup SL(2, ℝ)}
  {P P' : ℂ → M.surface.carrier} {c c' : PointedCurve M 1}

/-- A diffeomorphism over the half-plane carries the pointed curve of one uniformisation to that of
the other one. -/
theorem isImage_of_comp_eq (hP : IsSmoothUniformisation M.surface Γ P)
    (hP' : IsSmoothUniformisation M.surface Γ P') (hc : IsUniformisedBy c P)
    (hc' : IsUniformisedBy c' P') {φ : Morphism.MarkedDiffeo M M}
    (hφ : ∀ z : ℍ, φ.1 (P z) = P' z) : PointedCurve.IsImage φ c c' := by
  have hφσ : ∀ {V σ}, IsBranch M.surface P V σ → ∀ x ∈ V, φ.1 x = P' (σ x) := fun hσ x hx =>
    (congrArg φ.1 (hσ.apply_eq x hx)).symm.trans (hφ ⟨_, hσ.mapsTo hx⟩)
  refine ⟨fun y => ?_, fun k => ?_, fun k => ?_, fun p => isEmptyElim p⟩
  · obtain ⟨z, rfl⟩ := hP.isQuotientCoveringMap.surjective y
    obtain ⟨V, σ, hσ, hz, -⟩ := hP.exists_isBranch z
    refine MDifferentiableAt.congr_of_eventuallyEq (M := c.complexStructure.Curve)
      (M' := c'.complexStructure.Curve) (MDifferentiableAt.comp (M := c.complexStructure.Curve)
        (M'' := c'.complexStructure.Curve) (P z)
        (hc'.isStructureOf.mdifferentiableAt hP' (hσ.mapsTo hz))
        (hc.isStructureOf V σ hσ (P z) hz)) ?_
    filter_upwards [hσ.isOpen.mem_nhds hz] with x hx using hφσ hσ x hx
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [hc.point_eq, hc'.point_eq]
    exact (hφ UpperHalfPlane.I).symm
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    obtain ⟨V, σ, hσ, hz, hσz⟩ := hP.exists_isBranch UpperHalfPlane.I
    have hI : Tendsto σ (𝓝 (P Complex.I)) (𝓝 Complex.I) := by
      have h := hσ.continuousAt hz
      rwa [ContinuousAt, hσz] at h
    rw [hc.point_eq]
    filter_upwards [hσ.isOpen.mem_nhds hz, hI.eventually (hc.coord_eq.and hc'.coord_eq)]
      with y hy h
    rw [hφσ hσ y hy, h.2, ← h.1, hσ.apply_eq y hy]

/-- On a surface without marked points the diffeomorphisms that preserve the orientation are those
of marked surfaces. -/
def toMarkedDiffeo (f : Surface.diffeoGroup M.surface.orientation (∅ : Set M.surface.carrier)) :
    Morphism.MarkedDiffeo M M :=
  ⟨⟨f.1.toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩, f.2.1.1.2.2, by
    rw [show (M.points : Set M.surface.carrier) = ∅ from isEmpty_coe_sort.1 ‹_›, image_empty],
    fun p => isEmptyElim p⟩

/-- **Flat sections have the same value at the curves of two uniformisations** by one group if one
of them is the other one after a map of the half-plane that commutes with the group. -/
theorem flatSection_eq_of_lift {g : ℕ} (hg : 2 ≤ g)
    (hM : Surface.IsOfType M.surface.carrier g 0 0) (hP : IsSmoothUniformisation M.surface Γ P)
    (hP' : IsSmoothUniformisation M.surface Γ P') {F : ℍ → ℍ} (hF : Continuous F)
    (hPF : ∀ z, P' (F z) = P z) (heq : ∀ a ∈ Γ, ∀ z, F (a • z) = a • F z)
    (hc : IsUniformisedBy c P) (hc' : IsUniformisedBy c' P') {N K : ℕ} {hN : 2 ≤ N}
    {l : M.points → Weight N K} (Φ : flatSections hN l) : Φ.1 1 c' = Φ.1 1 c := by
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_comp_eq hP' hP
  let f : Surface.diffeoGroup M.surface.orientation (∅ : Set M.surface.carrier) :=
    ⟨φ.toHomeomorph, ⟨⟨φ.contMDiff, φ.symm.contMDiff, preserves_of_comp_eq hP' hP hφ⟩,
      fun x hx => by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
        exact hx.elim⟩, image_empty _⟩
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := mem_smoothIsotopicToOne_of_lift hg M.surface hM hP' f hF
    (fun z => (hPF z).trans (hφ z).symm) heq
  have hiso : Morphism.Isotopic (toMarkedDiffeo f) (toMarkedDiffeo (M := M) 1) :=
    ⟨fun t => toMarkedDiffeo ⟨G t, hG t⟩, hGs, congrArg toMarkedDiffeo (Subtype.ext hG0),
      congrArg toMarkedDiffeo (Subtype.ext hG1)⟩
  have h := pushForm_flatSection_eq_of_isotopic hiso (l' := l) (fun p => isEmptyElim p)
    (fun p => isEmptyElim p) (isImage_of_comp_eq hP' hP hc' hc hφ)
    (isImage_of_comp_eq hP hP hc hc fun _ => rfl) Φ
  rwa [eq_of_isPushforward ((isPushforward_iff _).2 rfl),
    eq_of_isPushforward ((isPushforward_iff _).2 rfl)] at h

end LaszloTransport

end
