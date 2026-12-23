/-
Two Y-graphs side by side in a composite, one in each factor.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClassLaws
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.TwistedExample
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Composite

/-!
# Two Y-graphs in a composite

A Y-graph in each of two cobordisms gives two disjoint Y-graphs in their composite.  Surgery along
one of them, or along both, is the composite of the surgeries on the factors.

## Main results

* `FurtherTheorems.LMOFunctor.exists_two_yGraphs`: the two Y-graphs and their surgeries.
* `FurtherTheorems.LMOFunctor.exists_trivial_and_twisted_yGraph`: an example in which one of the
  surgeries changes nothing, and the other one does.
-/

open Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold

noncomputable section

namespace FurtherTheorems.LMOFunctor

variable {g h f : ℕ}

/-- The class of the cube is a left unit. -/
theorem cube_comp (a : CobordismClass 0 g) : CobordismClass.comp cubeClass.1 a = a := by
  rw [← show CobordismClass.mk (Cobordism.identity 0) = cubeClass.1 from
    Quot.sound identity_zero_equivalent_cube, CobordismClass.identity_comp]

/-- The class of the cube is a right unit. -/
theorem comp_cube (a : CobordismClass g 0) : CobordismClass.comp a cubeClass.1 = a := by
  rw [← show CobordismClass.mk (Cobordism.identity 0) = cubeClass.1 from
    Quot.sound identity_zero_equivalent_cube, CobordismClass.comp_identity]

/-- **Y-graphs in two cobordisms lie side by side in the composite.** -/
theorem exists_two_yGraphs {M M' : Cobordism g h} {N N' : Cobordism h f}
    (hM : M.IsYGraphSurgery M') (hN : N.IsYGraphSurgery N') {X X₁ X₂ X₁₂ : Cobordism g f}
    (hX : Cobordism.IsComposite M N X) (h₁ : Cobordism.IsComposite M' N X₁)
    (h₂ : Cobordism.IsComposite M N' X₂) (h₁₂ : Cobordism.IsComposite M' N' X₁₂) :
    ∃ (T : X.InteriorPiece) (G₁ G₂ : GraphClasper T.space.orientation (∅ : Set T.space.carrier))
      (U₁ U₂ : Set T.space.carrier) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → T.space.carrier)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → T.space.carrier),
      G₁.IsYGraph ∧ G₂.IsYGraph ∧ G₁.IsSurgeryTube U₁ κ₁ ∧ G₂.IsSurgeryTube U₂ κ₂ ∧
        Disjoint U₁ U₂ ∧ X.IsSurgeryAlong T κ₁ X₁ ∧ X.IsSurgeryAlong T κ₂ X₂ ∧
          X.IsSurgeryAlong T (Sum.elim κ₁ κ₂) X₁₂ := by
  obtain ⟨P, G, U, κ, hG, hU, hR⟩ := hM.exists_family
  obtain ⟨Q, G', U', κ', hG', hU', hR'⟩ := hN.exists_family
  obtain ⟨T, S, V, θ, hS, hV, hall⟩ := exists_composite hG hU hG' hU' hX
  have hM₀ : ∀ p : Finset (Fin 1), p = ∅ → M.IsSurgeryAlong P
      (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) M := fun p hp => by
    simpa only [if_pos hp] using hR p
  have hM₁ : ∀ p : Finset (Fin 1), p ≠ ∅ → M.IsSurgeryAlong P
      (fun x : (Σ i : p, Fin (G i).numEdges × Bool) => κ x.1 x.2) M' := fun p hp => by
    simpa only [if_neg hp] using hR p
  have hN₀ : ∀ p : Finset (Fin 1), p = ∅ → N.IsSurgeryAlong Q
      (fun x : (Σ i : p, Fin (G' i).numEdges × Bool) => κ' x.1 x.2) N := fun p hp => by
    simpa only [if_pos hp] using hR' p
  have hN₁ : ∀ p : Finset (Fin 1), p ≠ ∅ → N.IsSurgeryAlong Q
      (fun x : (Σ i : p, Fin (G' i).numEdges × Bool) => κ' x.1 x.2) N' := fun p hp => by
    simpa only [if_neg hp] using hR' p
  have one : ∀ (y : Fin 1 ⊕ Fin 1) {R : Cobordism g f}, X.IsSurgeryAlong T
      (fun x : (Σ z : ({y} : Finset (Fin 1 ⊕ Fin 1)), Fin (S z).numEdges × Bool) => θ x.1 x.2) R →
        X.IsSurgeryAlong T (θ y) R := fun y R h => by
    refine (isSurgeryAlong_iff_of_bijective (e := fun x => (⟨⟨y, Finset.mem_singleton_self y⟩, x⟩ :
      Σ z : ({y} : Finset (Fin 1 ⊕ Fin 1)), Fin (S z).numEdges × Bool))
        ⟨fun x y e => eq_of_heq (Sigma.mk.inj_iff.1 e).2, ?_⟩ fun _ => rfl).2 h
    rintro ⟨⟨z, hz⟩, x⟩
    obtain rfl := Finset.mem_singleton.1 hz
    exact ⟨x, rfl⟩
  refine ⟨T, S (.inl 0), S (.inr 0), V (.inl 0), V (.inr 0), θ (.inl 0), θ (.inr 0), (hS _).1,
    (hS _).1, (hS _).2, (hS _).2, hV Sum.inl_ne_inr,
    one _ (hall {.inl 0} h₁ (hM₁ _ (by decide)) (hN₀ _ (by decide))),
    one _ (hall {.inr 0} h₂ (hM₀ _ (by decide)) (hN₁ _ (by decide))), ?_⟩
  refine (isSurgeryAlong_iff_of_bijective (e := Sum.elim
    (fun x => (⟨⟨.inl 0, Finset.mem_univ _⟩, x⟩ :
      Σ z : (Finset.univ : Finset (Fin 1 ⊕ Fin 1)), Fin (S z).numEdges × Bool))
    fun x => ⟨⟨.inr 0, Finset.mem_univ _⟩, x⟩) ⟨?_, ?_⟩ ?_).2
      (hall Finset.univ h₁₂ (hM₁ _ (by decide)) (hN₁ _ (by decide)))
  · rintro (x | x) (y | y) e
    · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    · exact absurd (Subtype.mk.inj (Sigma.mk.inj_iff.1 e).1) Sum.inl_ne_inr
    · exact absurd (Subtype.mk.inj (Sigma.mk.inj_iff.1 e).1) Sum.inr_ne_inl
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  · rintro ⟨⟨i | i, hi⟩, x⟩ <;> obtain rfl := Subsingleton.elim 0 i
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]
  · rintro (x | x) <;> rfl

/-- Surgery along a Y-graph with unknotted, unlinked leaves gives the cobordism back. -/
theorem isYGraphSurgery_self (M : Cobordism g f) : M.IsYGraphSurgery M := by
  obtain ⟨j, hj, h⟩ := M.exists_box
  let P : M.InteriorPiece := ⟨⟨openBox, boxOrientation⟩, j, hj, h⟩
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  obtain ⟨G, U, κ, hG, hκ, hM⟩ := exists_trivial_yGraph_of_isOpenEmbedding hj M.param
    (fun x ⟨w, hw⟩ => P.map_notMem_range w ⟨x, hw.symm⟩) (Classical.arbitrary openBox)
  exact ⟨P, G, hG, U, κ, hκ, hM⟩

/-- **Two Y-graphs of which one changes nothing**, in a cobordism of the class of the cube. -/
theorem exists_trivial_and_twisted_yGraph :
    ∃ (M N : Cobordism 0 0) (a b : yGraphClass cubeClass) (P : M.InteriorPiece)
      (G₁ G₂ : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (U₁ U₂ : Set P.space.carrier) (κ₁ : Fin G₁.numEdges × Bool → ℝ × ℂ → P.space.carrier)
      (κ₂ : Fin G₂.numEdges × Bool → ℝ × ℂ → P.space.carrier),
      Quot.mk _ M = a.1.1 ∧ Quot.mk _ N = b.1.1 ∧ a ≠ b ∧ G₁.IsYGraph ∧ G₂.IsYGraph ∧
        G₁.IsSurgeryTube U₁ κ₁ ∧ G₂.IsSurgeryTube U₂ κ₂ ∧ Disjoint U₁ U₂ ∧
          M.IsSurgeryAlong P κ₁ M ∧ M.IsSurgeryAlong P κ₂ N ∧
            M.IsSurgeryAlong P (Sum.elim κ₁ κ₂) N := by
  obtain ⟨N, hN, hL, hne⟩ := exists_isYGraphSurgery_not_equivalent_cube
  obtain ⟨M, hM⟩ := Cobordism.exists_isComposite cubeCobordism cubeCobordism
  obtain ⟨R, hR⟩ := Cobordism.exists_isComposite cubeCobordism N
  obtain ⟨P, G₁, G₂, U₁, U₂, κ₁, κ₂, h₁, h₂, hκ₁, hκ₂, hd, hs₁, hs₂, hs⟩ :=
    exists_two_yGraphs (isYGraphSurgery_self _) hN hM hM hR hR
  have eM : (Quot.mk _ M : CobordismClass 0 0) = cubeClass.1 :=
    (CobordismClass.comp_mk hM).symm.trans (cube_comp _)
  have eR : (Quot.mk _ R : CobordismClass 0 0) = Quot.mk _ N :=
    (CobordismClass.comp_mk hR).symm.trans (cube_comp _)
  exact ⟨M, R, ⟨cubeClass, .refl _⟩, ⟨⟨Quot.mk _ N, N, rfl, hL⟩, .rel _ _ ⟨_, N, rfl, rfl, hN⟩⟩, P,
    G₁, G₂, U₁, U₂, κ₁, κ₂, eM, eR, fun e => hne (Cobordism.equivalent_of_mk_eq
      (congrArg (fun c : yGraphClass cubeClass => c.1.1) e)), h₁, h₂, hκ₁, hκ₂, hd, hs₁, hs₂, hs⟩

end FurtherTheorems.LMOFunctor

end
