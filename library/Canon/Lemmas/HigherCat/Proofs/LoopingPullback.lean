import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.BaseChange
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.LoopingPi

/-!
# Iterated loopings of homotopy pullbacks

Iterated looping takes levelwise homotopy pullback squares to such squares.  An (n+1)-uple
simplicial space whose arrows in the first direction are the pairs of objects has contractible
spaces of arrows, and if this is so in the second direction, then it is so in the first direction of
the spaces of arrows.

## Main results

* `HigherCat.isHomotopyPullback_iteratedLoopingMap_app`
* `HigherCat.isWeakEquivalence_toUnit_homSpace_of_ends`
* `HigherCat.isWeakEquivalence_pi_lift_ends_homSpace`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion

noncomputable section

namespace HigherCat

universe u

variable {n : ℕ}

/-- Iterated looping preserves levelwise homotopy pullback squares. -/
theorem isHomotopyPullback_iteratedLoopingMap_app : ∀ (k : ℕ) {n : ℕ}
    {D A C B : NUpleSimplicialSpace.{u} (n + k)} {a : D ⟶ A} {c : D ⟶ C} {f : A ⟶ B} {g : C ⟶ B},
    (∀ K, IsHomotopyPullback (a.app K) (c.app K) (f.app K) (g.app K)) →
    (∀ K, SSet.KanComplex (D.obj K)) → (∀ K, SSet.KanComplex (A.obj K)) →
    (∀ K, SSet.KanComplex (C.obj K)) → (∀ K, SSet.KanComplex (B.obj K)) →
    ∀ {x : D.Obj} {y : A.Obj} {z : C.Obj} {t : B.Obj} (hy : objMap a x = y) (hz : objMap c x = z)
      (ht : objMap f y = t) (hs : objMap g z = t) (K : (Fin n → SimplexCategory)ᵒᵖ),
      IsHomotopyPullback ((iteratedLoopingMap k a hy).app K) ((iteratedLoopingMap k c hz).app K)
        ((iteratedLoopingMap k f ht).app K) ((iteratedLoopingMap k g hs).app K)
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, _, _, _, K => h K
  | k + 1, _, _, _, _, _, _, _, _, _, h, kD, kA, kC, kB, _, _, _, _, hy, hz, ht, hs, K =>
    isHomotopyPullback_iteratedLoopingMap_app k
      (isHomotopyPullback_homSpaceMapOfEq_app h kD kA kC kB hy hy hz hz ht ht hs hs)
      (kanComplex_homSpace_obj kD _ _) (kanComplex_homSpace_obj kA _ _)
      (kanComplex_homSpace_obj kC _ _) (kanComplex_homSpace_obj kB _ _) _ _ _ _ K

/-- Weak equivalences to a power with two factors, written as pairs. -/
theorem isWeakEquivalence_pi_lift_iff {S T : SSet.{u}} {f : Fin 2 → (S ⟶ T)} :
    IsWeakEquivalence (Pi.lift f) ↔ IsWeakEquivalence (lift (f 0) (f 1)) := by
  have : IsIso (lift (Pi.π (fun _ : Fin 2 => T) 0) (Pi.π (fun _ : Fin 2 => T) 1)) :=
    ⟨Pi.lift (Fin.cons (fst T T) fun _ => snd T T), by
      refine Limits.Pi.hom_ext _ _ fun v => ?_
      fin_cases v <;> simp, by ext : 1 <;> simp⟩
  have hw := isWeakEquivalence_of_isIso
    (lift (Pi.π (fun _ : Fin 2 => T) 0) (Pi.π (fun _ : Fin 2 => T) 1))
  have e : lift (f 0) (f 1) = Pi.lift f ≫
      lift (Pi.π (fun _ : Fin 2 => T) 0) (Pi.π (fun _ : Fin 2 => T) 1) := by
    ext : 1 <;> simp
  rw [e]
  exact ⟨fun h => h.comp hw, IsWeakEquivalence.of_comp_right hw⟩

/-- If the arrows in the first direction are the pairs of objects, then the spaces of arrows between
two objects are weakly contractible. -/
theorem isWeakEquivalence_toUnit_homSpace_of_ends {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y : X.Obj)
    (h : ∀ K, IsWeakEquivalence
      (Pi.lift fun v : Fin 2 => (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K)) (K) :
    IsWeakEquivalence (toUnit ((X.homSpace x y).obj K)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have h₂ := (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence
    (isWeakEquivalence_pi_lift_iff.1 (h K))
    (show Δ[0] ⟶ (X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K from
      (lift (X.objPoint x) (X.objPoint y)).app K)).comp (isWeakEquivalence_of_isIso (toUnit _))
  rwa [toUnit_unique (_ ≫ toUnit _) (toUnit _)] at h₂

/-- If the arrows in the second direction are the pairs of objects, then so it is in the first
direction of the spaces of arrows. -/
theorem isWeakEquivalence_pi_lift_ends_homSpace {X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y : X.Obj)
    (h : ∀ (a : SimplexCategory) (K : (Fin n → SimplexCategory)ᵒᵖ), IsWeakEquivalence
      (Pi.lift fun v : Fin 2 => ((X.curry.obj (op a)).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun v : Fin 2 =>
      ((X.homSpace x y).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app K) := by
  let L (a : SimplexCategory) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
    op ((consFunctor n).obj (a, K.unop))
  let m (v : Fin 2) : L ⦋1⦌ ⟶ L ⦋0⦌ :=
    ((consFunctor n).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 K.unop))).op
  have kc (a) : SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
    (Δ[0] : SSet.{u})).obj (L a)) := kanComplex_stdSimplex_zero
  have k₁ (a) : SSet.KanComplex ((X.curry _⦋1⦌).obj (L a)) := kX _
  have k₀ (a) : SSet.KanComplex ((X.curry _⦋0⦌).obj (L a)) := kX _
  have k₂ (a) : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (L a)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (L a)) ((X.curry _⦋0⦌).obj (L a))
  exact isWeakEquivalence_pi_lift_hoPullback_map
    (a := X.ends.app (L ⦋1⦌)) (b := (lift (X.objPoint x) (X.objPoint y)).app (L ⦋1⦌))
    (f := fun _ : Fin 2 => X.ends.app (L ⦋0⦌))
    (g := fun _ : Fin 2 => (lift (X.objPoint x) (X.objPoint y)).app (L ⦋0⦌))
    (fun v => (X.curry _⦋1⦌).map (m v))
    (fun v => ((Functor.const _).obj (Δ[0] : SSet.{u})).map (m v))
    (fun v => (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).map (m v))
    (fun v => (X.ends.naturality (m v)).symm)
    (fun v => ((lift (X.objPoint x) (X.objPoint y)).naturality (m v)).symm)
    (h ⦋1⦌ K) (isWeakEquivalence_pi_lift_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      (fun _ => SSet.stdSimplex.isTerminalObj₀) _)
    (isWeakEquivalence_pi_lift_tensorHom (fun v => (X.curry _⦋0⦌).map (m v))
      (fun v => (X.curry _⦋0⦌).map (m v)) (h ⦋0⦌ K) (h ⦋0⦌ K))

end HigherCat

