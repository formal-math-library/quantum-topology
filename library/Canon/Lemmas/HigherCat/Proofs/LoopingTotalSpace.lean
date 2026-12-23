import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.MonoidalLooping.Witnesses.Unique
import Canon.Lemmas.HigherCat.LoopDelooping
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherCat.Proofs.LoopingFibre

/-!
# Iterated loopings of completions and of homotopy fibres

A completion of a fold Segal space that is complete in the later directions does not change the
iterated loopings.  The iterated loopings of a homotopy fibre are those of the total space if the
other corners have trivial ones.

## Main results

* `HigherCat.IsCompletion.isWeakEquivalence_iteratedLoopingMap`
* `HigherCat.isWeakEquivalence_iteratedLoopingMap_fst`
-/

universe u

open CategoryTheory CartesianMonoidalCategory Opposite HigherCat.NUpleSimplicialSpace
open AdditionalLemmas.Completion
open FurtherTheory.FusionLoops.HigherCat (hoPullbackFunctor.snd)

noncomputable section

namespace HigherCat

/-- Iterated loopings are complete in the later directions in which the space is. -/
theorem SatisfiesCSS.iteratedLooping :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)} {i : Fin n},
      SatisfiesCSS X (i.addNat k) → ∀ x : X.Obj,
        SatisfiesCSS (NUpleSimplicialSpace.iteratedLooping k X x) i
  | 0, _, _, _, h, _ => h
  | k + 1, _, X, _, h, x => SatisfiesCSS.iteratedLooping k (h.homSpace x x) (X.idHom x)

/-- A completion of a fold Segal space that is complete in the later directions does not change the
iterated loopings. -/
theorem IsCompletion.isWeakEquivalence_iteratedLoopingMap (k : ℕ) {n : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (n + k)} {f : X ⟶ Y} (hf : IsCompletion f)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hX : ∀ i : Fin n, SatisfiesCSS X (i.addNat k))
    {x : X.Obj} {y : Y.Obj} (hy : objMap f x = y) (K) :
    IsWeakEquivalence ((NUpleSimplicialSpace.iteratedLoopingMap k f hy).app K) :=
  have c := hf.iteratedLoopingMap k hy
  c.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal ⟨c.1, fun _ =>
    kanComplex_iteratedLooping_obj k kX x _, fun i => SatisfiesCSS.iteratedLooping k (hX i) x⟩
      c.2.1 K

variable (k : ℕ) {n : ℕ} {B C X : NUpleSimplicialSpace.{u} (n + k)}

/-- If the corners of a homotopy fibre other than the total space have weakly contractible loopings,
then its loopings are those of the total space. -/
theorem isWeakEquivalence_iteratedLoopingMap_fst (f : X ⟶ C) (g : B ⟶ C)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K))
    (hB : ∀ b K, IsWeakEquivalence (toUnit ((iteratedLooping k B b).obj K)))
    (hC : ∀ c K, IsWeakEquivalence (toUnit ((iteratedLooping k C c).obj K)))
    {x : NUpleSimplicialSpace.Obj (hoPullbackFunctor f g)} {y : X.Obj}
    (hy : objMap (hoPullbackFunctor.fst f g) x = y) (K) :
    IsWeakEquivalence ((iteratedLoopingMap k (hoPullbackFunctor.fst f g) hy).app K) := by
  have kF (K) : SSet.KanComplex ((hoPullbackFunctor f g).obj K) :=
    have := kX K; have := kC K; have := kB K; kanComplex_hoPullback _ _
  have kP (K) : SSet.KanComplex ((hoPullbackFunctor f (𝟙 C)).obj K) :=
    have := kX K; have := kC K; kanComplex_hoPullback _ _
  have w : toPathFibration f g ≫ hoPullbackFunctor.snd f (𝟙 C) = hoPullbackFunctor.snd f g ≫ g :=
    hoPullbackFunctor_map_comp_snd _ _
  have sq := isHomotopyPullback_iteratedLoopingMap_app k (isHomotopyPullback_toPathFibration_app f g
    kX kC kB) kF kP kB kC (x := x) rfl rfl rfl (congrArg (fun t => objMap t x) w).symm K
  have e : toPathFibration f g ≫ hoPullbackFunctor.fst f (𝟙 C) = hoPullbackFunctor.fst f g :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  have hy' : objMap (hoPullbackFunctor.fst f (𝟙 C)) (objMap (toPathFibration f g) x) = y :=
    (congrArg (fun t => objMap t x) e).trans hy
  rw [iteratedLoopingMap_congr k e.symm hy hy', iteratedLoopingMap_comp k _ _ rfl hy' hy']
  exact ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ ((hC _ K).of_comp_right
    (by rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]; exact hB _ K))).1 sq).2.comp
      (isWeakEquivalence_iteratedLoopingMap_app k _ hy' kP kX
        (fun K => isWeakEquivalence_hoPullback_fst_of_isIso (f.app K) (𝟙 _)) K)

/-- The same for the homotopy fibre of a map to a homotopy pullback. -/
theorem isWeakEquivalence_iteratedLoopingMap_fst_of_hoPullback
    {A S F : NUpleSimplicialSpace (n + k)} {α : A ⟶ C} {β : S ⟶ C}
    (f : X ⟶ hoPullbackFunctor α β) (g : B ⟶ hoPullbackFunctor α β)
    (kA : ∀ K, SSet.KanComplex (A.obj K)) (kC : ∀ K, SSet.KanComplex (C.obj K))
    (kS : ∀ K, SSet.KanComplex (S.obj K)) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K))
    (hA : ∀ a K, IsWeakEquivalence (toUnit ((iteratedLooping k A a).obj K)))
    (hC : ∀ c K, IsWeakEquivalence (toUnit ((iteratedLooping k C c).obj K)))
    (hS : ∀ s K, IsWeakEquivalence (toUnit ((iteratedLooping k S s).obj K)))
    (hB : ∀ b K, IsWeakEquivalence (toUnit ((iteratedLooping k B b).obj K)))
    (hF : F = hoPullbackFunctor f g) {q : F ⟶ X} (hq : HEq q (hoPullbackFunctor.fst f g))
    (x : F.Obj) (K) : IsWeakEquivalence ((iteratedLoopingMap k q (x := x) rfl).app K) := by
  subst hF
  obtain rfl := eq_of_heq hq
  exact isWeakEquivalence_iteratedLoopingMap_fst k f g kX (fun K =>
    have := kA K; have := kC K; have := kS K; kanComplex_hoPullback _ _) kB hB (fun c K =>
      (isWeakEquivalence_toUnit_iff (isWeakEquivalence_iteratedLoopingMap_snd k α β kA kC kS hA hC
        (x := c) rfl K)).2 (hS _ K)) rfl K

end HigherCat

end
