/-
Manifolds with the same flat bundles contract the same loops of their common boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Proofs.Base
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Complexity
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Extension
import Canon.Lemmas.FurtherProofs.UniversalPairing.FiniteGroups.Proofs.Haken
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.CappingKernel
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Irreducible

/-!
# The same bundles give the same contractible loops

The groups of irreducible three-manifolds with boundary are residually finite.  Any three-manifold
maps to a component of an irreducible capping without contracting further loops of the boundary, so
the flat bundles of finite groups see which of these loops are contractible.

## Main results

* `UniversalPairing.exists_residuallyFinite`: a map which keeps the loops of the boundary.
* `UniversalPairing.sameKernel_of_sameBundles`: the same bundles give the same contractible loops.
-/

open scoped Manifold
open Set BordismB FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The component of a point of the boundary is a part of the manifold. -/
theorem exists_connectedSpace_part (A : SigmaManifold S) (p : S.carrier) :
    ∃ (a : LocallyConstant A.carrier (Fin 2)) (s : LocallyConstant S.carrier (Fin 2))
      (ha : ∀ q, a (A.boundaryMap q) = s q), s p = 0 ∧
        ConnectedSpace (part A a s ha 0).carrier := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) A.carrier
  have hC := isClopen_connectedComponent (x := A.boundaryMap p)
  have hU : (fibreOpens (.ofIsClopen hC) 0 : Set A.carrier) =
    connectedComponent (A.boundaryMap p) := LocallyConstant.ofIsClopen_fiber_zero hC
  exact ⟨.ofIsClopen hC, (LocallyConstant.ofIsClopen hC).comap (boundaryInclusion A),
    fun _ => rfl, hU.ge mem_connectedComponent,
    isConnected_iff_connectedSpace.1 (hU.symm ▸ isConnected_connectedComponent)⟩

/-- **The loops of the boundary are seen by a residually finite group**: some map to a space with
such a group contracts no further ones. -/
theorem exists_residuallyFinite (A : SigmaManifold S) (p : S.carrier) :
    ∃ (X : Type) (_ : TopologicalSpace X) (g : C(A.carrier, X)),
      Group.ResiduallyFinite (FundamentalGroup X (g (boundaryInclusion A p))) ∧
        ∀ l, FundamentalGroup.map g _ (FundamentalGroup.map (boundaryInclusion A) p l) = 1 →
          FundamentalGroup.map (boundaryInclusion A) p l = 1 := by
  -- the component of the point, its capping, and the component of the point there
  obtain ⟨a, s, ha, hp, _⟩ := exists_connectedSpace_part A p
  have : Nonempty (closedPart S s 0).carrier := ⟨⟨p, hp⟩⟩
  obtain ⟨A', F, f, hF, hf, hA', -⟩ := exists_isCapping_isIrreducible (part A a s ha 0)
  obtain ⟨a', s', ha', hp', _⟩ := exists_connectedSpace_part A' ⟨p, hp⟩
  have : Nonempty (closedPart (closedPart S s 0) s' 0).carrier := ⟨⟨⟨p, hp⟩, hp'⟩⟩
  obtain ⟨r, hr, hrf⟩ := hf.exists_continuous hF rfl (C := fibreOpens a' 0)
    ⟨isClosed_fibreOpens a' 0, (fibreOpens a' 0).isOpen⟩ (isConnected_iff_connectedSpace.2 ‹_›)
  obtain ⟨ρ, hρ, hρA, -⟩ := exists_retraction_of_isClopen (C := fibreOpens a 0)
    ⟨isClosed_fibreOpens a 0, (fibreOpens a 0).isOpen⟩ (x := A.boundaryMap p) ((ha p).trans hp)
  refine ⟨(part A' a' s' ha' 0).carrier, inferInstance, ⟨r ∘ ρ, hr.comp hρ⟩,
    residuallyFinite_of_isIrreducible_carrier (isIrreducible_part hA' ha' 0) _, fun l hl => ?_⟩
  induction l using Quotient.inductionOn with
  | _ γ =>
    have hs : ∀ t, s (γ t) = 0 := fun t =>
      ((s.isLocallyConstant.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace t 0).trans
        ((congrArg s γ.source).trans hp)
    let γ₀ : Path (⟨p, hp⟩ : (closedPart S s 0).carrier) ⟨p, hp⟩ :=
      { toFun := fun t => ⟨γ t, hs t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    have hs' : ∀ t, s' (γ₀ t) = 0 := fun t =>
      ((s'.isLocallyConstant.comp_continuous γ₀.continuous).apply_eq_of_preconnectedSpace t
        0).trans ((congrArg s' γ₀.source).trans hp')
    have h : (γ₀.map (boundaryInclusion A').continuous).Homotopic (Path.refl _) :=
      homotopic_refl_of_apply_eq (continuous_subtype_val (p := (· ∈ fibreOpens a' 0)))
        (Quotient.exact hl) fun t => (hrf (γ₀ t) ((ha' _).trans (hs' t))).symm.trans
          (congrArg (fun x => (r x : A'.carrier)) (hρA ((part A a s ha 0).boundaryMap (γ₀ t))).symm)
    exact Quotient.sound (homotopic_refl_of_apply_eq
      (continuous_subtype_val (p := (· ∈ fibreOpens a 0)))
      (Quotient.exact ((hf.map_boundaryInclusion_eq_one_iff hF rfl _ ⟦γ₀⟧).2 (Quotient.sound h)))
      fun _ => rfl)

/-- **Manifolds which no finite group tells apart contract the same loops** of their boundary. -/
theorem sameKernel_of_sameBundles {A B : SigmaManifold S} (h : SameBundles (.mk A) (.mk B)) :
    SameKernel A B := by
  have key : ∀ {A B : SigmaManifold S}, SameBundles (.mk A) (.mk B) → ∀ p l,
      FundamentalGroup.map (boundaryInclusion A) p l = 1 →
        FundamentalGroup.map (boundaryInclusion B) p l = 1 := fun {A B} h p l hl => by
    obtain ⟨X, _, g, _, hg⟩ := exists_residuallyFinite B p
    exact hg l (apply_map_eq_one_of_boundaryMass_eq (sameBundles_mk.1 h) _ hl)
  exact fun p l => ⟨key h p l, key (fun G _ _ => (h G).symm) p l⟩

end UniversalPairing
