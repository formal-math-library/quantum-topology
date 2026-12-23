/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherCat.NUplePi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.SegalMap

/-!
# The columns of a grid of endomorphisms of an identity

In a fold Segal space a grid of endomorphisms of the identity of an object is the same as its
columns: the Segal condition along the object.

## Main results

* `HigherFusion.isWeakEquivalence_gridColumns`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)}

/-- If the maps out of every factor of a finite product of Kan complexes are jointly weak homotopy
equivalences, so are the products of these maps. -/
theorem isWeakEquivalence_pi_lift_pi_map {ι κ : Type} [Finite κ] {A : κ → SSet.{u}}
    {B : ι → κ → SSet.{u}} [∀ j, SSet.KanComplex (A j)] [∀ i j, SSet.KanComplex (B i j)]
    (g : ∀ i j, A j ⟶ B i j) (h : ∀ j, IsWeakEquivalence (Pi.lift fun i => g i j)) :
    IsWeakEquivalence (Pi.lift fun i => Limits.Pi.map (g i)) := by
  let e : (∏ᶜ fun j => ∏ᶜ fun i => B i j) ≅ ∏ᶜ fun i => ∏ᶜ B i :=
    { hom := Pi.lift fun i => Limits.Pi.map fun j => Pi.π _ i
      inv := Pi.lift fun j => Limits.Pi.map fun i => Pi.π _ j }
  have := fun j => kanComplex_pi fun i => B i j
  rw [show (Pi.lift fun i => Limits.Pi.map (g i)) =
      Limits.Pi.map (fun j => Pi.lift fun i => g i j) ≫ e.hom from
    Pi.hom_ext _ _ fun i => Pi.hom_ext _ _ fun j => by simp [e]]
  have := e.isIso_hom
  exact (isWeakEquivalence_pi_map h).comp (isWeakEquivalence_of_isIso e.hom)

/-- **The Segal map of grids.**  In a fold Segal space the columns of a grid at the successive edges
along `x` are jointly a levelwise weak equivalence from the space of grids with `a` columns to the
`a`-th power of the space of chains along the identity of `x`. -/
theorem isWeakEquivalence_gridColumns (hX : IsNFoldSegal X) (x : X.Obj) (a : ℕ)
    (b : SimplexCategory) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence
      ((Pi.lift fun i : Fin a => gridColumn X x (b := b) (SimplexCategory.mkOfSucc i)).app K) := by
  have hK (c : SimplexCategory) (L) :
      SSet.KanComplex (((endChainSpace X x ⦋a⦌).curry.obj (op c)).obj L) :=
    CellSeparation.kanComplex_obj (isNFoldSegal_endChainSpace hX x ⦋a⦌) _
  have hK' (c : SimplexCategory) (L) :
      SSet.KanComplex (((X.homSpace x x).curry.obj (op c)).obj L) :=
    CellSeparation.kanComplex_obj (hX.homSpace x x) _
  have := kanComplex_pi_obj (fun _ : Fin (b.len + 1) => (endChainSpace X x ⦋a⦌).curry.obj (op ⦋0⦌))
    (fun _ => hK _) K
  have := kanComplex_pi_obj (fun _ : Fin (b.len + 1) => (X.homSpace x x).curry.obj (op ⦋0⦌))
    (fun _ => hK' _) K
  have : SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    kanComplex_stdSimplex_zero
  have h (c : SimplexCategory) : IsWeakEquivalence (Pi.lift fun i : Fin a =>
      ((curryMap (chainEdge x (SimplexCategory.mkOfSucc i))).app (op c)).app K) := by
    have := (isWeakEquivalence_pi_lift_app_iff _ _ _).1
      (isWeakEquivalence_chainEdges hX x a (op ((consFunctor (n + 1)).obj (c, K.unop))))
    exact this
  rw [isWeakEquivalence_pi_lift_app_iff]
  have hV (i : Fin a) : chainVertices (endChainSpace X x ⦋a⦌) b ≫ (Pi.lift fun j => Pi.π _ j ≫
      (curryMap (chainEdge x (SimplexCategory.mkOfSucc i))).app (op ⦋0⦌)) =
      (curryMap (chainEdge x (SimplexCategory.mkOfSucc i))).app (op b) ≫
        chainVertices (X.homSpace x x) b :=
    Pi.hom_ext _ _ fun j => by simp [chainVertices]
  have hP (i : Fin a) : (Pi.lift fun _ : Fin (b.len + 1) =>
      (endChainSpace X x ⦋a⦌).objPoint (idChain X x ⦋a⦌)) ≫ (Pi.lift fun j => Pi.π _ j ≫
      (curryMap (chainEdge x (SimplexCategory.mkOfSucc i))).app (op ⦋0⦌)) =
      𝟙 _ ≫ Pi.lift fun _ => (X.homSpace x x).objPoint (X.idHom x) :=
    Pi.hom_ext _ _ fun j => by
      simp [objPoint_comp_curryMap, objMap_chainEdge_idChain]
  refine isWeakEquivalence_pi_lift_hoPullback_map _ _ _ (fun i => NatTrans.congr_app (hV i) K)
    (fun i => NatTrans.congr_app (hP i) K) (h b)
    (isWeakEquivalence_pi_lift_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      (fun _ => SSet.stdSimplex.isTerminalObj₀) _) ?_
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso
    (Limits.Pi.mapIso fun _ : Fin a => piObjIso (fun _ : Fin (b.len + 1) =>
      (X.homSpace x x).curry.obj (op ⦋0⦌)) K).hom) ?_
  have := fun c => hK c K
  have := fun c => hK' c K
  have e := (isWeakEquivalence_of_isIso (piObjIso (fun _ : Fin (b.len + 1) =>
    (endChainSpace X x ⦋a⦌).curry.obj (op ⦋0⦌)) K).hom).comp
      (isWeakEquivalence_pi_lift_pi_map _ fun _ : Fin (b.len + 1) => h ⦋0⦌)
  convert e using 1
  refine Pi.hom_ext _ _ fun i => Pi.hom_ext _ _ fun j => ?_
  simp [← NatTrans.comp_app]

end HigherFusion
