/-
Complete hyperbolic structures are those of the orbit spaces of hyperbolic 3-space.
-/
import Canon.Lemmas.CompleteStructure.OrbitSpace

/-!
# Complete developing pairs

If the developing map of a hyperbolic structure on `X` is a covering map, it identifies the
universal cover of `X` with hyperbolic 3-space `H³`, and `X` becomes the orbit space of `H³` by the
image of the holonomy.

## Main results

* `Hyperbolic.DevelopingPair.isComplete_iff_exists_developingPair`: the complete developing pairs
  are those of the orbit spaces of `H³`, with the identity of `H³` as the developing map.
-/

open Filter Topology

namespace Hyperbolic.DevelopingPair

variable {X E Γ : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- A hyperbolic structure on `X` with a developing map and its holonomy is complete if and only if
it is the structure `Hyperbolic.CompleteStructure.developingPair` of `X` as an orbit space of `H³`:
an isomorphism from the universal cover of `X` and its group of covering transformations to `H³` and
the group of the orbit space carries the developing map and the holonomy to the identity of `H³` and
the inclusion of the group, and the charts are among those of the orbit space. -/
theorem isComplete_iff_exists_developingPair {P : DevelopingPair e} :
    P.IsComplete ↔ ∃ (S : CompleteStructure X) (f : E ≃ₜ UpperHalfSpace) (θ : Γ ≃* S.Γ),
      (∀ p, S.proj (f p) = e.symm (Quotient.mk _ p)) ∧
      (∀ p, S.developingPair.dev (f p) = P.dev p) ∧
      (∀ γ, S.developingPair.hol (θ γ) = P.hol γ) ∧ P.atlas ⊆ S.developingPair.atlas := by
  have := P.simplyConnectedSpace
  have := P.t2Space
  refine ⟨fun h => ?_, fun ⟨S, f, _, _, h, _⟩ => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : E ≃ₜ UpperHalfSpace, P.dev = f :=
      ⟨(ComparisonTheorems.CompleteStructure.isCoveringMap_iff_isHomeomorph.1 h).homeomorph P.dev, rfl⟩
    have hp := P.isQuotientCoveringMap_proj
    have hdev (γ : Γ) (p : E) : f (γ • p) = P.hol γ (f p) := hf ▸ P.dev_apply γ p
    have hinj : Function.Injective P.hol := (injective_iff_map_eq_one _).2 fun γ hγ => by
      obtain ⟨p⟩ := (inferInstance : Nonempty E)
      have := hp.isCancelSMul
      refine isCancelSMul_iff_eq_one_of_smul_eq.1 this γ p (f.injective ?_)
      rw [hdev, hγ]
      rfl
    obtain ⟨S, hS, hproj⟩ := ComparisonTheorems.CompleteStructure.exists_completeStructure_of_covering
      (hp.isCoveringMap.comp_homeomorph f.symm) (hp.surjective.comp f.symm.surjective) P.hol.range
      fun a b => hp.apply_eq_iff_mem_orbit.trans ⟨fun ⟨γ, hγ⟩ => ⟨P.hol γ, ⟨γ, rfl⟩, by
        rw [← f.apply_symm_apply b, ← hdev, ← f.apply_symm_apply a]
        exact congrArg f hγ⟩, fun ⟨_, ⟨γ, rfl⟩, h⟩ => ⟨γ, f.injective <| by
          rw [f.apply_symm_apply, ← h, ← f.apply_symm_apply b, f.symm_apply_apply]
          exact hdev γ _⟩⟩
    refine ⟨S, f, (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hS.symm), fun p => ?_,
      fun p => (congrFun hf p).symm, fun _ => rfl, fun φ hφ q hq => ?_⟩
    · rw [hproj, Function.comp_apply, f.symm_apply_apply]
    · have hq' : S.proj q ∈ φ.source := hq
      rw [hproj] at hq'
      obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ (f.symm q) hq'
      refine ⟨g.symm, ((f.symm.continuous.tendsto q).eventually hg).mono fun z hz => ?_⟩
      rw [hf, f.apply_symm_apply] at hz
      change φ (S.proj z) = g.symm z
      rw [hproj, g.eq_symm_apply]
      exact hz.symm
  · rw [IsComplete, show P.dev = f from funext fun p => (h p).symm]
    exact f.isCoveringMap

end Hyperbolic.DevelopingPair
