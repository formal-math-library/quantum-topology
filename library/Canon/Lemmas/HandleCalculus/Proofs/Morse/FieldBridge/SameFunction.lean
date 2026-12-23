/-
Generic fields of one function reduced to ordered pairs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Nearby
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Segment

/-!
# Generic fields of one function

Being carried along by a flow map is a step between generic fields, so by the reduction to
ordered pairs any two generic fields of one Morse function are joined by steps as soon as the
fields of ordered pairs are.

## Main results

* `HandleCalculus.Cerf.areFieldsJoined_of_orderedPairs`: the reduction for steps between fields.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- Any two generic fields of one Morse function are joined by steps if those of ordered pairs
are. -/
theorem areFieldsJoined_of_orderedPairs
    (hsweep : ∀ h a b X φ (N : Node M) Y ψ (N' : Node M), IsOrderedPair h a b X Y →
      IsFieldNode X φ N → IsFieldNode Y ψ N' → Relation.EqvGen IsFieldStep X Y)
    {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) :
    AreChainJoined IsFieldOf IsFieldStep f f := by
  rintro X Y ⟨hX, -, φ, N, hN⟩ ⟨hY, -, ψ, N', hN'⟩
  let R : (M → EuclideanSpace ℝ (Fin 4)) × Node M → (M → EuclideanSpace ℝ (Fin 4)) × Node M →
      Prop := fun a b => Relation.EqvGen IsFieldStep a.1 b.1
  have h : Relation.EqvGen R (X, N) (Y, N') :=
    eqvGen_of_orderedPairs (fun g hg V ρ P hV hP χ hχ => by
        have hg' : IsMorseFunction (𝓡 4) (g ∘ χ.symm) := ⟨hg.1.comp χ.symm.contMDiff,
          fun x hx => (hg.2 _ ((isCriticalPoint_comp_diffeomorph_iff χ.symm).1 hx)
            ).comp_isLocalDiffeomorphAt (χ.symm.isLocalDiffeomorph x)⟩
        have hV' : IsPseudoGradient (g ∘ χ.symm) (fieldImage χ V) :=
          isPseudoGradient_fieldImage χ hg'.1
            (by rwa [show (g ∘ χ.symm) ∘ χ = g from funext fun x => by simp])
        exact .rel _ _ (.rel _ _ ⟨⟨⟨g, hg, hV⟩, ρ, P, hP⟩, ⟨⟨_, hg', hV'⟩, _, _, hP.map χ⟩,
          .inl ⟨χ, hχ, rfl⟩⟩))
      (fun h a b V ρ P W σ P' H hP hP' => .rel _ _ (hsweep h a b V ρ P W σ P' H hP hP'))
      hf hX hN hY hN'
  have key : ∀ a b, Relation.EqvGen R a b → Relation.EqvGen IsFieldStep a.1 b.1 := by
    intro a b hab
    induction hab with
    | rel a b hab => exact hab
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  exact key _ _ h

end HandleCalculus.Cerf

end
