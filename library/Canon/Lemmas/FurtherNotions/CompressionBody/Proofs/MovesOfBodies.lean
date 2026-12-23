/-
Systems of circles whose compression bodies agree are joined by isotopies and handleslides.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FurtherNotions.CompressionBody.Killed
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CompleteSystems

/-!
# From compression bodies to moves

Two complete systems of circles on an open surface whose compression bodies are homeomorphic with
the bottom fixed kill each other, so isotopies and handleslides lead from one to the other.  For
attaching circles on a closed surface this is applied to the surface without the basepoint.

## Main results

* `FurtherNotions.CompressionBody.systemsJoined`: on an open surface.
* `FurtherNotions.CompressionBody.areEquivalentFamilies`: off a point of a closed surface.
-/

open Set Function FloerAnalysis TopologicalSpace Sutured.Slides
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CompressionBody

/-- **Complete systems with one compression body are joined** by isotopies and handleslides. -/
theorem systemsJoined {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [SecondCountableTopology X] {n m : ℕ} {γ : Fin n → Circle → X} {δ : Fin m → Circle → X}
    (hγ : IsCompleteSystem γ) (hδ : IsCompleteSystem δ) (C : CompressionBody γ)
    (C' : CompressionBody δ) (d : C.carrier ≃ₜ C'.carrier)
    (hd : ∀ x, d (C.product (x, 0)) = C'.product (x, 0)) : SystemsJoined γ δ :=
  systemsJoined_of_killed hγ hδ
    (C.isKilledBy C' d.symm.continuous fun x => d.symm_apply_eq.2 (hd x).symm)
    (C'.isKilledBy C d.continuous hd)

/-- **Attaching circles with one compression body are equivalent**: isotopies and handleslides off
the basepoint lead from one family to the other. -/
theorem areEquivalentFamilies {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] {w : S} {U : Opens S} (hU : (U : Set S) = {w}ᶜ) {n : ℕ}
    {γ δ : Fin n → Circle → U} (hγ : IsAttachingFamily (fun i => Subtype.val ∘ γ i) w)
    (hδ : IsAttachingFamily (fun i => Subtype.val ∘ δ i) w) (C : CompressionBody γ)
    (C' : CompressionBody δ) (d : C.carrier ≃ₜ C'.carrier)
    (hd : ∀ x, d (C.product (x, 0)) = C'.product (x, 0)) :
    AreEquivalentFamilies w (fun i => Subtype.val ∘ γ i) fun i => Subtype.val ∘ δ i := by
  have : Nonempty S := ⟨w⟩
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  have hsys : ∀ {c : Fin n → Circle → U},
      IsAttachingFamily (fun i => Subtype.val ∘ c i) w →
      MOV.IsSystem {w} fun i => Subtype.val ∘ c i := fun {c} h =>
    ⟨h.1, h.2.1, fun i => disjoint_singleton_right.2 fun hw => h.2.2.2 (mem_iUnion.2 ⟨i, hw⟩),
      h.2.2.1⟩
  have hcomp : ∀ {c : Fin n → Circle → U},
      IsAttachingFamily (fun i => Subtype.val ∘ c i) w → IsCompleteSystem c :=
    fun {c} h => by
      obtain ⟨c', hc', he⟩ := FurtherProofs.FloerNaturality.exists_isCompleteSystem (hsys h) hU
      obtain rfl : c' = c := funext fun i => Subtype.val_injective.comp_left (he i)
      exact hc'
  obtain ⟨σ, hσ⟩ := C.systemsJoined (hcomp hγ) (hcomp hδ) C' d hd
  refine (Relation.ReflTransGen.lift (fun (a : Fin n → Circle → U) i => Subtype.val ∘ a i)
    (fun _ _ h => FurtherProofs.FloerNaturality.isCircleMove_val
      (fun h : w ∈ U => hU.subset h rfl) h) _ _ hσ).tail (.inl ?_)
  exact MOV.isSmoothCircleIsotopy_symm ((hsys hδ).isSmoothCircleIsotopy
    (σ.surjective.range_comp fun i => range (Subtype.val ∘ δ i)))

end FurtherNotions.CompressionBody

end
