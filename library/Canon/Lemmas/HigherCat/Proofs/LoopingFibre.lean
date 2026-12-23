import Canon.Lemmas.HigherCat.Proofs.LoopingPullback

/-!
# Iterated loopings over trivial corners

Let two corners of a homotopy pullback of multiple simplicial spaces have weakly contractible
iterated loopings.  Then the loopings of the homotopy pullback are those of the third corner.  So
the loopings of a homotopy pullback over it are a homotopy pullback over the loopings of this
corner.

## Main results

* `HigherCat.isWeakEquivalence_iteratedLoopingMap_snd`
* `HigherCat.isHomotopyPullback_iteratedLoopingMap_toPathFibration`
-/

universe u

open CategoryTheory CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace AdditionalLemmas.Completion
open FurtherTheory.FusionLoops.HigherCat (hoPullbackFunctor.snd)

noncomputable section

namespace HigherCat

variable (k : ℕ) {n : ℕ} {A B C S X : NUpleSimplicialSpace.{u} (n + k)} (α : A ⟶ C) (β : S ⟶ C)

/-- If two corners of a homotopy pullback have weakly contractible loopings, then the others have
equivalent loopings. -/
theorem isWeakEquivalence_iteratedLoopingMap_snd (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kS : ∀ K, SSet.KanComplex (S.obj K))
    (hA : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping k A x).obj K)))
    (hC : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping k C x).obj K)))
    {x : NUpleSimplicialSpace.Obj (hoPullbackFunctor α β)} {y : S.Obj}
    (hy : objMap (hoPullbackFunctor.snd α β) x = y) (K) :
    IsWeakEquivalence ((iteratedLoopingMap k (hoPullbackFunctor.snd α β) hy).app K) := by
  have kM (K) : SSet.KanComplex ((hoPullbackFunctor α β).obj K) :=
    have := kA K; have := kC K; have := kS K; kanComplex_hoPullback _ _
  have kP (K) : SSet.KanComplex ((hoPullbackFunctor α (𝟙 C)).obj K) :=
    have := kA K; have := kC K; kanComplex_hoPullback _ _
  have w : toPathFibration α β ≫ hoPullbackFunctor.snd α (𝟙 C) = hoPullbackFunctor.snd α β ≫ β :=
    hoPullbackFunctor_map_comp_snd _ _
  have sq := isHomotopyPullback_iteratedLoopingMap_app k (isHomotopyPullback_toPathFibration_app α β
    kA kC kS) kM kP kS kC (x := x) rfl hy rfl (hy ▸ (congrArg (fun t => objMap t x) w).symm) K
  have hP := (isWeakEquivalence_toUnit_iff (isWeakEquivalence_iteratedLoopingMap_app k
    (hoPullbackFunctor.fst α (𝟙 C)) (x := objMap (toPathFibration α β) x) rfl kP kA
    (fun K => isWeakEquivalence_hoPullback_fst_of_isIso (α.app K) (𝟙 _)) K)).2 (hA _ K)
  exact ((isHomotopyPullback_iff_of_isWeakEquivalence_left _ _ ((hC _ K).of_comp_right
    (by rwa [toUnit_unique (_ ≫ toUnit _) (toUnit _)])) _).1 sq).2

variable {α β} in
/-- Iterated loopings of a homotopy pullback over a homotopy pullback whose other corners have
weakly contractible loopings. -/
theorem isHomotopyPullback_iteratedLoopingMap_toPathFibration (f : X ⟶ hoPullbackFunctor α β)
    (g : B ⟶ hoPullbackFunctor α β) (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kB : ∀ K, SSet.KanComplex (B.obj K)) (kA : ∀ K, SSet.KanComplex (A.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (kS : ∀ K, SSet.KanComplex (S.obj K))
    (hA : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping k A x).obj K)))
    (hC : ∀ x K, IsWeakEquivalence (toUnit ((iteratedLooping k C x).obj K)))
    {x : NUpleSimplicialSpace.Obj (hoPullbackFunctor f g)}
    {p : NUpleSimplicialSpace.Obj (hoPullbackFunctor f (𝟙 (hoPullbackFunctor α β)))} {b : B.Obj}
    {s : S.Obj} (hp : objMap (toPathFibration f g) x = p)
    (hb : objMap (hoPullbackFunctor.snd f g) x = b)
    (hs : objMap (hoPullbackFunctor.snd f (𝟙 _) ≫ hoPullbackFunctor.snd α β) p = s)
    (hs' : objMap (g ≫ hoPullbackFunctor.snd α β) b = s) (K) :
    IsHomotopyPullback ((iteratedLoopingMap k (toPathFibration f g) hp).app K)
      ((iteratedLoopingMap k (hoPullbackFunctor.snd f g) hb).app K)
      ((iteratedLoopingMap k (hoPullbackFunctor.snd f (𝟙 _) ≫ hoPullbackFunctor.snd α β) hs).app K)
      ((iteratedLoopingMap k (g ≫ hoPullbackFunctor.snd α β) hs').app K) := by
  have kM (K) : SSet.KanComplex ((hoPullbackFunctor α β).obj K) :=
    have := kA K; have := kC K; have := kS K; kanComplex_hoPullback _ _
  have kP (K) : SSet.KanComplex ((hoPullbackFunctor f (𝟙 (hoPullbackFunctor α β))).obj K) :=
    have := kX K; have := kM K; kanComplex_hoPullback _ _
  have kF (K) : SSet.KanComplex ((hoPullbackFunctor f g).obj K) :=
    have := kX K; have := kM K; have := kB K; kanComplex_hoPullback _ _
  have w : toPathFibration f g ≫ hoPullbackFunctor.snd f (𝟙 _) = hoPullbackFunctor.snd f g ≫ g :=
    hoPullbackFunctor_map_comp_snd _ _
  have hm : objMap g b = objMap (hoPullbackFunctor.snd f (𝟙 _)) p :=
    hb ▸ hp ▸ (congrArg (fun t => objMap t x) w).symm
  have sq := isHomotopyPullback_iteratedLoopingMap_app k (isHomotopyPullback_toPathFibration_app f g
    kX kM kB) kF kP kB kM hp hb rfl hm K
  have hw := isWeakEquivalence_iteratedLoopingMap_snd k α β kA kC kS hA hC (x := objMap _ p) hs K
  have e₁ := NatTrans.congr_app (iteratedLoopingMap_comp k (hoPullbackFunctor.snd f (𝟙 _))
    (hoPullbackFunctor.snd α β) rfl hs hs) K
  have e₂ := NatTrans.congr_app
    (iteratedLoopingMap_comp k g (hoPullbackFunctor.snd α β) hm hs hs') K
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) hw (by simp) (by simp)
    (e₁.symm.trans (Category.id_comp _).symm) (e₂.symm.trans (Category.id_comp _).symm)
    sq.w ?_).1 sq
  rw [e₁, e₂]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) sq.w)).trans (Category.assoc _ _ _)

end HigherCat

end
