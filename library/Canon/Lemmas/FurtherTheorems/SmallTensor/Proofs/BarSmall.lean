import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.BarCompletion

/-!
# The bar construction of essentially small infinity-categories

If a monoidal infinity-category and infinity-categories on which it acts from the right and from the
left are equivalent to small simplicial sets, then so are the fibres of the two-sided bar
construction: over `[n]` it is a product of `n + 2` factors.

## Main results

* `FurtherTheorems.SmallTensor.exists_small_fibre_bar`: the fibres are essentially small.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding Homotopy PreservesFilteredColimits fibreMap

namespace FurtherTheorems.SmallTensor

open InfinityCat FoundationalLemmas.MonoidalTensor FurtherTheory.StableRelativeTensor

/-- The sets of simplices of a product of a small family of simplicial sets with small sets of
simplices are small. -/
theorem small_obj_pi {J : Type} {S : J → SSet.{u}} (h : ∀ j n, Small.{w} ((S j).obj n)) (n) :
    Small.{w} ((∏ᶜ S).obj n) := by
  have := fun j => h j n
  refine small_of_injective (β := ∀ j, (S j).obj n) (f := fun x j => (Pi.π S j).app n x)
    fun x y hxy => ?_
  refine SSet.yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun j => SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrFun hxy j

/-- An equivalence has an inverse that is an equivalence. -/
theorem exists_isEquivalence_inverse {X Y : SSet.{u}} {f : X ⟶ Y} (h : IsEquivalence f) :
    ∃ g : Y ⟶ X, IsEquivalence g :=
  have ⟨_, _, g, h₁, h₂⟩ := h
  ⟨g, ‹_›, ‹_›, f, h₂.symm, h₁.symm⟩

variable {A M N : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **The fibres of the bar construction are essentially small** if the underlying
infinity-categories are. -/
theorem exists_small_fibre_bar (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l)
    (hA : ∃ (S : SSet.{w + 1}) (e : S ⟶ (deltaUnderlying 1 p : SSet.{w + 1})),
      (∀ n, Small.{w} (S.obj n)) ∧ InfinityCat.IsEquivalence e)
    (hM : ∃ (S : SSet.{w + 1}) (e : S ⟶ (tensoredUnderlying p r : SSet.{w + 1})),
      (∀ n, Small.{w} (S.obj n)) ∧ InfinityCat.IsEquivalence e)
    (hN : ∃ (S : SSet.{w + 1}) (e : S ⟶ (tensoredUnderlying p l : SSet.{w + 1})),
      (∀ n, Small.{w} (S.obj n)) ∧ InfinityCat.IsEquivalence e)
    (s : (NDelta.{w + 1} 1) _⦋0⦌) :
    ∃ (S : SSet.{w + 1}) (e : S ⟶ (fibre (barToBase p r l) s : SSet.{w + 1})),
      (∀ n, Small.{w} (S.obj n)) ∧ InfinityCat.IsEquivalence e := by
  obtain ⟨k, rfl⟩ := exists_eq_pt s
  obtain ⟨SA, eA, hSA, heA⟩ := hA
  obtain ⟨SM, eM, hSM, heM⟩ := hM
  obtain ⟨SN, eN, hSN, heN⟩ := hN
  obtain ⟨R, hR⟩ := (FurtherTheory.RightTensored.isCoCartesianFibration hr
    ).exists_isAssociatedFunctor (vertexEdge.{w + 1} k 0)
  obtain ⟨L, hL⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (vertexEdge.{w + 1} k (Fin.last k))
  obtain ⟨F, -, hF⟩ := hl.isDeltaMonoidal.segal fun _ => ⦋k⦌
  obtain ⟨G, hG⟩ := exists_isEquivalence_inverse hF
  obtain ⟨H, hH⟩ := exists_isEquivalence_inverse (isEquivalence_barParts hr hl k hR hL)
  have hP := isEquivalence_piMap (fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋k⦌ => eA) fun _ => heA
  have hE := LanglandsTheory.isEquivalence_tensorHom (LanglandsTheory.isEquivalence_tensorHom
    (hP.comp hG) heM) heN
  refine ⟨_, _, fun n => ?_, hE.comp hH⟩
  have := small_obj_pi (fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋k⦌ => hSA) n
  have := hSM n
  have := hSN n
  exact inferInstanceAs (Small.{w} ((_ × SM.obj n) × SN.obj n))

end FurtherTheorems.SmallTensor
