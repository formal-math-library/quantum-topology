/-
The holonomy of a hyperbolic structure that extends to a complete one.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.BoundarylessModel
import Canon.Lemmas.Hyperbolic.IsometryExtension

/-!
# Extensions of hyperbolic structures

* `Hyperbolic.DevelopingPair.hol_mem_of_forall_eq`: if a hyperbolic 3-manifold is mapped to a
  complete one by a map that is in the universal covers the developing map, then its holonomy group
  lies in the group of the complete manifold.
-/

namespace Hyperbolic

/-- If a map `f` to a complete hyperbolic manifold `Z` is in the universal covers the developing map
of `P`, then the holonomy of `P` takes its values in the group of `Z`. -/
theorem DevelopingPair.hol_mem_of_forall_eq {X E Γ Z : Type*} [TopologicalSpace X]
    [TopologicalSpace E] [Group Γ] [MulAction Γ E] [TopologicalSpace Z]
    {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E} {P : DevelopingPair e} {S : CompleteStructure Z}
    {f : X → Z} (hf : ∀ p : E, f (e.symm (Quotient.mk _ p)) = S.proj (P.dev p))
    (hP : IsOpenMap P.dev) (γ : Γ) : P.hol γ ∈ S.Γ := by
  have := P.simplyConnectedSpace
  obtain ⟨p⟩ : Nonempty E := inferInstance
  have h (q : E) : S.proj (P.hol γ (P.dev q)) = S.proj (P.dev q) := by
    rw [← P.dev_apply, ← hf, ← hf]
    exact congrArg f (P.isQuotientCoveringMap_proj.map_smul γ)
  obtain ⟨δ, hδ, hδp⟩ := S.proj_eq_iff_exists_mem.1 (h p).symm
  obtain ⟨V, hV, hpV, hinj⟩ := S.developingPair.isQuotientCoveringMap_proj.isCoveringMap
    |>.isLocalHomeomorph.isLocallyInjective (P.hol γ (P.dev p))
  suffices h1 : P.hol γ = δ from h1 ▸ hδ
  refine UpperHalfSpace.isometryEquiv_eq_of_eqOn (U := Set.range P.dev ∩ P.hol γ ⁻¹' V ∩ δ ⁻¹' V)
    ((hP.isOpen_range.inter (hV.preimage (P.hol γ).continuous)).inter (hV.preimage δ.continuous))
    ⟨P.dev p, ⟨⟨p, rfl⟩, hpV⟩, ?_⟩ ?_
  · rwa [Set.mem_preimage, hδp]
  · rintro _ ⟨⟨⟨q, rfl⟩, h1⟩, h2⟩
    exact hinj h1 h2 ((h q).trans (S.proj_apply_of_mem hδ _).symm)

end Hyperbolic
