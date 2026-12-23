/-
The generic fields of a closed four-manifold form one class under the steps.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthSteps.Fields
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Chain
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.GenericFamily
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.SameFunction

/-!
# Generic fields of a closed four-manifold

Any two generic fields on a closed four-manifold are joined by pushes, families which make at most
one slide and births, in either direction.

## Main results

* `HandleCalculus.Cerf.areFieldsJoined`: fields of any two Morse functions are joined;
* `HandleCalculus.Cerf.eqvGen_isFieldStep_of_isGenericField`: any two generic fields are joined.
-/

noncomputable section

open Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The fields of one Morse function are joined by steps. -/
theorem areFieldsJoined_self {f : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) :
    AreChainJoined IsFieldOf IsFieldStep f f :=
  areFieldsJoined_of_orderedPairs (fun _ _ _ _ _ _ _ _ _ H hN hN' =>
    let ⟨_, _, _, _, F, hfin, h0, h1, hone, htr, e0, e1⟩ := exists_generic_family H hN hN'
    .trans _ _ _ e0 (.trans _ _ _ (F.eqvGen_isFieldStep hfin h0 h1 hone htr) e1)) hf

/-- **Cerf's theorem for fields**: fields of any two Morse functions are joined by steps. -/
theorem areFieldsJoined {f g : M → ℝ} (hf : IsMorseFunction (𝓡 4) f)
    (hg : IsMorseFunction (𝓡 4) g) : AreChainJoined IsFieldOf IsFieldStep f g :=
  areFieldsJoined_of_refl (fun _ h => areFieldsJoined_self h) hf hg

/-- Any two generic fields on a closed four-manifold are joined by steps. -/
theorem eqvGen_isFieldStep_of_isGenericField {X Y : M → EuclideanSpace ℝ (Fin 4)}
    (hX : IsGenericField X) (hY : IsGenericField Y) : Relation.EqvGen IsFieldStep X Y :=
  let ⟨_, hf, hfX⟩ := hX.1
  let ⟨_, hg, hgY⟩ := hY.1
  areFieldsJoined hf hg X Y ⟨hfX, hX⟩ ⟨hgY, hY⟩

end HandleCalculus.Cerf

end
