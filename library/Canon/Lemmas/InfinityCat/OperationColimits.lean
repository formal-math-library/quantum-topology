import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition

/-!
# Colimits and the functors of the operations of an ∞-operad

Let `q : C ⟶ O` be a coCartesian fibration of ∞-operads.  An operation `f` of `O` from the objects
`X j` to `Y` determines a functor `⊗f : ∏ C_{X j} ⟶ C_Y`, up to equivalence, because the fibre over
the sum of the `X j` is the product of the `C_{X j}`.  The fibration is compatible with colimits of
a shape if the fibres over the objects of `O` have them and these functors preserve them in each
variable.

See more: J. Lurie, *Higher algebra*, Proposition 2.1.2.12, Remark 2.1.2.16, Definition 3.1.1.18.

## Main results

* `InfinityCat.exists_operationFunctor`: the functor of an operation.
* `InfinityCat.isCompatibleWithColimitsOfShape_iff_operationFunctor`.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable {C O : SSet.{u}} {r : O ⟶ NFin.{u}} {q : C ⟶ O}

/-- **The functor of an operation.**  Let the functors of edges `e j` from `Xs` to `X j` be an
equivalence from the fibre over `Xs` to the product of the fibres over the `X j`.  Then an edge `f`
from `Xs` to `Y` has a functor from this product to the fibre over `Y`. -/
theorem exists_operationFunctor (hq : IsCoCartesianFibration q) {n : ℕ} {Xs Y : O _⦋0⦌}
    {X : Fin n → O _⦋0⦌} {e : ∀ j, Edge Xs (X j)}
    (hs : ∃ F : ∀ j, (fibre q Xs : SSet.{u}) ⟶ fibre q (X j),
      (∀ j, IsAssociatedFunctor q (e j) (F j)) ∧ IsEquivalence (Pi.lift F)) (f : Edge Xs Y) :
    ∃ T : ∏ᶜ (fun j => (fibre q (X j) : SSet.{u})) ⟶ fibre q Y,
      ∀ F A, (∀ j, IsAssociatedFunctor q (e j) (F j)) → IsAssociatedFunctor q f A →
        AreNaturallyEquivalent (Pi.lift F ≫ T) A := by
  have := hq.1
  have : Quasicategory (fibre q Y : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨F, hF, _, _, W, h₁, -⟩ := hs
  obtain ⟨A, hA⟩ := hq.exists_isAssociatedFunctor f
  refine ⟨W ≫ A, fun F' A' hF' hA' => ?_⟩
  have h := AreNaturallyEquivalent.pi_lift fun j => (hF' j).areNaturallyEquivalent hq rfl (hF j)
  have h' : AreNaturallyEquivalent (Pi.lift F ≫ W ≫ A) A := by simpa using h₁.symm.comp_right A
  exact ((h.comp_right (W ≫ A)).trans h').trans (hA.areNaturallyEquivalent hq rfl hA')

/-- **Compatibility with colimits, by the functors of operations.**  Let `q : C ⟶ O` be a
coCartesian fibration of ∞-operads: the functors of edges `e j` that exhibit an object as the sum of
the `X j` are an equivalence from its fibre to the product of the fibres over the `X j`.  Then `q`
is compatible with `K`-indexed colimits exactly when the fibres over the objects of `O` have
`K`-indexed colimits and, for every operation `f` from the `X j` to `Y`, the functor
`T : ∏ C_{X j} ⟶ C_Y` of `f` preserves them in each variable, the other ones being fixed. -/
theorem isCompatibleWithColimitsOfShape_iff_operationFunctor (hq : IsCoCartesianFibration q)
    (hs : ∀ (n : ℕ) (Xs : O _⦋0⦌) (X : Fin n → O _⦋0⦌) (e : ∀ j, Edge Xs (X j)),
      (∀ j, r.app _ (e j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge r (e j).edge) →
        ∃ F : ∀ j, (fibre q Xs : SSet.{u}) ⟶ fibre q (X j),
          (∀ j, IsAssociatedFunctor q (e j) (F j)) ∧ IsEquivalence (Pi.lift F)) (K : SSet.{u}) :
    IsCompatibleWithColimitsOfShape K r q ↔
      (∀ Y : O _⦋0⦌, r.app _ Y = NFin.pt 1 → HasColimitsOfShape K (fibre q Y : SSet.{u})) ∧
        ∀ (n : ℕ) (Xs Y : O _⦋0⦌) (X : Fin n → O _⦋0⦌) (e : ∀ j, Edge Xs (X j)) (f : Edge Xs Y)
          (T : ∏ᶜ (fun j => (fibre q (X j) : SSet.{u})) ⟶ fibre q Y),
          (∀ j, r.app _ (e j).edge = (NFin.rho n j).edge ∧ IsCoCartesianEdge r (e j).edge) →
          r.app _ f.edge = (NFin.fold n).edge →
          (∀ F A, (∀ j, IsAssociatedFunctor q (e j) (F j)) → IsAssociatedFunctor q f A →
            AreNaturallyEquivalent (Pi.lift F ≫ T) A) →
          ∀ (i : Fin n) (V : ∀ j : {j : Fin n // j ≠ i}, (fibre q (X j) : SSet.{u}) _⦋0⦌)
            (S : (fibre q (X i) : SSet.{u}) ⟶ ∏ᶜ fun j => (fibre q (X j) : SSet.{u})),
            S ≫ Pi.π _ i = 𝟙 _ → (∀ j : {j : Fin n // j ≠ i}, S ≫ Pi.π _ j.1 = const (V j)) →
              PreservesColimitsOfShape K (S ≫ T) := by
  have := hq.1
  have (x : O _⦋0⦌) : Quasicategory (fibre q x : SSet.{u}) := quasicategory_fibre q _
  refine and_congr_right fun _ => forall_congr' fun n => forall_congr' fun Xs =>
    forall_congr' fun Y => ⟨fun h X e f T he hf hT i V S hi hV => ?_,
      fun h X e f he hf i V G hG => ?_⟩
  · obtain ⟨F, hF, _, _, W, -, h₂⟩ := hs n Xs X e he
    obtain ⟨A, hA⟩ := hq.exists_isAssociatedFunctor f
    have hc (j : Fin n) : AreNaturallyEquivalent ((S ≫ W) ≫ F j) (S ≫ Pi.π _ j) := by
      simpa using (h₂.comp_left S).comp_right (Pi.π (fun j => (fibre q (X j) : SSet.{u})) j)
    refine (FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
      (((hT F A hF hA).symm.comp_left (S ≫ W)).trans ?_)).1 (h X e f he hf i V ((S ≫ W) ≫ A)
        ⟨F, A, S ≫ W, hF, hA, rfl, hi ▸ hc i, fun j => hV j ▸ hc j⟩)
    simpa using (h₂.comp_left S).comp_right T
  · obtain ⟨F, A, L, hF, hA, rfl, hi, hj⟩ := hG
    obtain ⟨T, hT⟩ := exists_operationFunctor hq (hs n Xs X e he) f
    let S : (fibre q (X i) : SSet.{u}) ⟶ ∏ᶜ fun j => (fibre q (X j) : SSet.{u}) :=
      Pi.lift fun j => if h : j = i then h ▸ 𝟙 _ else const (V ⟨j, h⟩)
    have hSi : S ≫ Pi.π _ i = 𝟙 _ := by simp [S]
    have hSj (j : {j : Fin n // j ≠ i}) : S ≫ Pi.π _ j.1 = const (V j) := by simp [S, j.2]
    refine (FoundationalLemmas.GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
      ?_).1 (h X e f T he hf hT i V S hSi hSj)
    have hS : AreNaturallyEquivalent (Pi.lift fun j => S ≫ Pi.π _ j) (Pi.lift fun j => L ≫ F j) :=
      AreNaturallyEquivalent.pi_lift fun j => by
        by_cases hji : j = i
        · subst hji
          exact hSi ▸ hi.symm
        · exact hSj ⟨j, hji⟩ ▸ (hj ⟨j, hji⟩).symm
    have hS' : (Pi.lift fun j => S ≫ Pi.π _ j) = S := Pi.hom_ext _ _ fun j => by simp
    have hL : (Pi.lift fun j => L ≫ F j) = L ≫ Pi.lift F := Pi.hom_ext _ _ fun j => by simp
    rw [hS', hL] at hS
    exact (hS.comp_right T).trans (by simpa using (hT F A hF hA).comp_left L)

end InfinityCat
