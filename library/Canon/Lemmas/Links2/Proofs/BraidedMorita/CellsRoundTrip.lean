/-
The cells of a sub-4-category of the proofs that are recovered from the official one.
-/
import Canon.Lemmas.Links2.Proofs.BraidedMorita.SubcategoryRoundTrip

/-!
# Sub-4-categories of the proofs and official ones

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. The official sub-4-category of a
sub-4-category `S` of the proofs consists of the official cells that belong to `S` with their
sources and targets. Its sub-4-category of the proofs has the same objects as `S`, and a 1-, 2- or
3-morphism belongs to it exactly when it belongs to `S` with its source and its target. So the two
notions differ only in the cells of the proofs whose source or target is missing.

## Main statements

* `Published2.Links.BraidedMorita.algebra_subBrTens_iff`: the 1-morphisms.
* `Published2.Links.BraidedMorita.bimodule_subBrTens_iff`: the 2-morphisms.
* `Published2.Links.BraidedMorita.functor_subBrTens_iff`: the 3-morphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k] {S : Canon.BraidedMoritaSubcategory k}

section Identity

variable {A B : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B} {s : _}

/-- The identity bimodule of a central algebra belongs to a sub-4-category also after its target is
replaced by an isomorphic central algebra. -/
theorem bimodule_target_identity (e : CentralStructureIso (alg C).central s)
    (hA : S.object (br A)) (hB : S.object (br B)) (hC : S.algebra (alg C)) :
    S.bimodule (e.target (alg C).identityBimodule) :=
  have hR : S.algebra (alg (PrTensor.CentralAlg.regular A)) :=
    algebra_of_centralStructureIso S (regularIso A) hA hA (S.isClosed.id_algebra _ hA)
  (S.isClosed.bimodule_hcomp hA hA hB _ _ hR hC hR hC _ _ (S.isClosed.id_bimodule hA hA _ hR)
    (S.isClosed.id_bimodule hA hB _ hC)).2 _ ⟨horizontalTarget e (hcompositeForward
      (PrTensorLemmas.hcompositeRegular (compositeEquiv.symm (unitComposition C))))⟩

/-- The identity bimodule of a central algebra belongs to a sub-4-category also after its source is
replaced by an isomorphic central algebra. -/
theorem bimodule_source_identity (e : CentralStructureIso (alg C).central s)
    (hA : S.object (br A)) (hB : S.object (br B)) (hC : S.algebra (alg C)) :
    S.bimodule (e.source (alg C).identityBimodule) :=
  have hR : S.algebra (alg (PrTensor.CentralAlg.regular A)) :=
    algebra_of_centralStructureIso S (regularIso A) hA hA (S.isClosed.id_algebra _ hA)
  (S.isClosed.bimodule_hcomp hA hA hB _ _ hR hC hR hC _ _ (S.isClosed.id_bimodule hA hA _ hR)
    (S.isClosed.id_bimodule hA hB _ hC)).2 _ ⟨horizontalSource e (hcompositeForward
      (PrTensorLemmas.hcompositeRegular (compositeEquiv.symm (unitComposition C))))⟩

end Identity

section Change

variable {A B : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {Z : Canon.CentralAlgebra (br A) (br B)} {s : _}

/-- Centred bimodule categories of a sub-4-category stay there when the source is replaced by an
isomorphic central algebra. -/
theorem bimodule_source_iff (e : CentralStructureIso (alg C).central s) (hA : S.object (br A))
    (hB : S.object (br B)) (hC : S.algebra (alg C)) (hZ : S.algebra Z)
    {U : Canon.CenteredBimodule (alg C) Z} (hU : (alg C).identityBimodule.IsComposite U U) :
    S.bimodule (e.source U) ↔ S.bimodule U :=
  have hs := algebra_of_centralStructureIso S e hA hB hC
  ⟨fun h => (S.isClosed.bimodule_comp hA hB hC hs hZ _ _ (bimodule_target_identity e hA hB hC)
      h).2 _ (e.isComposite_middle hU),
    fun h => (S.isClosed.bimodule_comp hA hB hs hC hZ _ _ (bimodule_source_identity e hA hB hC)
      h).2 _ (e.isComposite_source hU)⟩

/-- Centred bimodule categories of a sub-4-category stay there when the target is replaced by an
isomorphic central algebra. -/
theorem bimodule_target_iff (e : CentralStructureIso (alg C).central s) (hA : S.object (br A))
    (hB : S.object (br B)) (hC : S.algebra (alg C)) (hZ : S.algebra Z)
    {U : Canon.CenteredBimodule Z (alg C)} (hU : U.IsComposite (alg C).identityBimodule U) :
    S.bimodule (e.target U) ↔ S.bimodule U :=
  have hs := algebra_of_centralStructureIso S e hA hB hC
  ⟨fun h => (S.isClosed.bimodule_comp hA hB hZ hs hC _ _ h (bimodule_source_identity e hA hB
      hC)).2 _ (e.isComposite_middle hU),
    fun h => (S.isClosed.bimodule_comp hA hB hZ hC hs _ _ h (bimodule_target_identity e hA hB
      hC)).2 _ (e.isComposite_target hU)⟩

end Change

section Move

variable {A B : PrTensor.BrTensCat k} {Z W : Canon.CentralAlgebra (br A) (br B)}

/-- A centred bimodule category between central algebras of the proofs is the composite with an
identity, after it is moved to the corresponding official central algebras. -/
theorem isComposite_move (U : Canon.CenteredBimodule Z W) :
    (alg (algBack Z)).identityBimodule.IsComposite (move U) (move U) ∧
      (move U).IsComposite (alg (algBack W)).identityBimodule (move U) := by
  obtain ⟨M, hM⟩ := (officialEquiv _ _).symm.surjective (move U)
  rw [← hM]
  exact ⟨isComposite_centered (PrTensor.CenteredBimod.Composite.ofLeftAction M),
    isComposite_centered (PrTensor.CenteredBimod.Composite.ofRightAction M)⟩

/-- A centred bimodule category belongs to a sub-4-category exactly when it does so after it is
moved to the corresponding official central algebras. -/
theorem bimodule_move_iff (hA : S.object (br A)) (hB : S.object (br B)) (hZ : S.algebra Z)
    (hW : S.algebra W) (U : Canon.CenteredBimodule Z W) :
    S.bimodule (move U) ↔ S.bimodule U := by
  have hC := algebra_of_centralStructureIso S (algBackIso Z).symm hA hB hZ
  have hD := algebra_of_centralStructureIso S (algBackIso W).symm hA hB hW
  have h := (targetEquiv (algBackIso W).symm (alg (algBack Z))).symm_apply_apply
    ((algBackIso Z).symm.source U)
  have h' := (sourceEquiv (algBackIso Z).symm W).symm_apply_apply U
  have h₁ := bimodule_target_iff (S := S) (algBackIso W) hA hB hD hC (isComposite_move U).2
  have h₂ := bimodule_source_iff (S := S) (algBackIso Z) hA hB hC hW
    (U := (algBackIso W).target (move U)) ((algBackIso W).isComposite_target (isComposite_move U).1)
  exact h₁.symm.trans (h₂.symm.trans (iff_of_eq
    (congrArg (fun X => S.bimodule X) ((congrArg (algBackIso Z).source h).trans h'))))

end Move

section Functor

variable {A B : PrTensor.BrTensCat k} {Z W : Canon.CentralAlgebra (br A) (br B)}

/-- Membership of a functor depends only on its source, its target and the underlying bimodule
functor. -/
theorem functor_congr {M M' N N' : Canon.CenteredBimodule Z W} (hM : M = M') (hN : N = N')
    {F : Canon.CenteredBimodule.Hom M N} {G : Canon.CenteredBimodule.Hom M' N'}
    (h : HEq F.functor G.functor) : S.functor F ↔ S.functor G := by
  subst hM hN
  obtain ⟨F, _, _, _⟩ := F
  obtain ⟨G, _, _, _⟩ := G
  obtain rfl : F = G := eq_of_heq h
  rfl

/-- The identity functor of a centred bimodule category of a sub-4-category belongs to it. -/
theorem functor_of_eq_id (hA : S.object (br A)) (hB : S.object (br B)) (hZ : S.algebra Z)
    (hW : S.algebra W) {M : Canon.CenteredBimodule Z W} (hM : S.bimodule M)
    {F : Canon.CenteredBimodule.Hom M M}
    (hF : F.functor = Canon.BimoduleFunctor.id k Z.carrier W.carrier M.carrier) : S.functor F := by
  obtain ⟨H, hH, h⟩ := S.isClosed.id_functor hA hB hZ hW M hM
  exact (functor_congr rfl rfl (heq_of_eq (hF.trans hH.symm))).2 h

variable {C : PrTensor.CentralAlg A B} {s : _}

/-- Functors of a sub-4-category stay there when the source of their centred bimodule categories is
replaced by an isomorphic central algebra. -/
theorem functor_source_iff (e : CentralStructureIso (alg C).central s) (hA : S.object (br A))
    (hB : S.object (br B)) (hC : S.algebra (alg C)) (hZ : S.algebra Z)
    {U U' : Canon.CenteredBimodule (alg C) Z} (hU : S.bimodule U) (hU' : S.bimodule U')
    (V : Canon.VerticalComposition (alg C).identityBimodule U U)
    (V' : Canon.VerticalComposition (alg C).identityBimodule U' U')
    {F : Canon.CenteredBimodule.Hom U U'}
    (φ : Canon.IsVerticallyInduced V.toBimoduleBalancedFunctor V'.toBimoduleBalancedFunctor
      (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C))) F F) :
    S.functor (homSourceEquiv e U U' F) ↔ S.functor F := by
  have hs := algebra_of_centralStructureIso S e hA hB hC
  have hV : (alg C).identityBimodule.IsComposite U U := ⟨V.1, V.2, V.3, V.4⟩
  have hV' : (alg C).identityBimodule.IsComposite U' U' := ⟨V'.1, V'.2, V'.3, V'.4⟩
  have ht := bimodule_target_identity e hA hB hC
  have hr := bimodule_source_identity e hA hB hC
  have hi : S.functor (homTargetEquiv e _ _ (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C)))) :=
    functor_of_eq_id hA hB hC hs ht rfl
  have hj : S.functor (homSourceEquiv e _ _ (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C)))) :=
    functor_of_eq_id hA hB hs hC hr rfl
  let T := verticalMiddle e V
  let T' := verticalMiddle e V'
  let Q := verticalSource e V
  let Q' := verticalSource e V'
  refine ⟨fun h => (S.isClosed.functor_vcomp hA hB hC hs hZ T.1 T'.1 T.2 T.3 T.4 T'.2 T'.3 T'.4 ht
      ((bimodule_source_iff e hA hB hC hZ hV).2 hU) ht ((bimodule_source_iff e hA hB hC hZ hV').2
      hU') _ _ hi h).2 _ (φ.map fun φ =>
        ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩),
    fun h => (S.isClosed.functor_vcomp hA hB hs hC hZ Q.1 Q'.1 Q.2 Q.3 Q.4 Q'.2 Q'.3 Q'.4 hr hU hr
      hU' _ _ hj h).2 _ (φ.map fun φ =>
        ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)⟩

/-- Functors of a sub-4-category stay there when the target of their centred bimodule categories is
replaced by an isomorphic central algebra. -/
theorem functor_target_iff (e : CentralStructureIso (alg C).central s) (hA : S.object (br A))
    (hB : S.object (br B)) (hC : S.algebra (alg C)) (hZ : S.algebra Z)
    {U U' : Canon.CenteredBimodule Z (alg C)} (hU : S.bimodule U) (hU' : S.bimodule U')
    (V : Canon.VerticalComposition U (alg C).identityBimodule U)
    (V' : Canon.VerticalComposition U' (alg C).identityBimodule U')
    {F : Canon.CenteredBimodule.Hom U U'}
    (φ : Canon.IsVerticallyInduced V.toBimoduleBalancedFunctor V'.toBimoduleBalancedFunctor
      F (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C))) F) :
    S.functor (homTargetEquiv e U U' F) ↔ S.functor F := by
  have hs := algebra_of_centralStructureIso S e hA hB hC
  have hV : U.IsComposite (alg C).identityBimodule U := ⟨V.1, V.2, V.3, V.4⟩
  have hV' : U'.IsComposite (alg C).identityBimodule U' := ⟨V'.1, V'.2, V'.3, V'.4⟩
  have ht := bimodule_target_identity e hA hB hC
  have hr := bimodule_source_identity e hA hB hC
  have hi : S.functor (homTargetEquiv e _ _ (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C)))) :=
    functor_of_eq_id hA hB hC hs ht rfl
  have hj : S.functor (homSourceEquiv e _ _ (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C)))) :=
    functor_of_eq_id hA hB hs hC hr rfl
  let T := verticalMiddle e V
  let T' := verticalMiddle e V'
  let Q := verticalTarget e V
  let Q' := verticalTarget e V'
  refine ⟨fun h => (S.isClosed.functor_vcomp hA hB hZ hs hC T.1 T'.1 T.2 T.3 T.4 T'.2 T'.3 T'.4
      ((bimodule_target_iff e hA hB hC hZ hV).2 hU) hr ((bimodule_target_iff e hA hB hC hZ hV').2
      hU') hr _ _ h hj).2 _ (φ.map fun φ =>
        ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩),
    fun h => (S.isClosed.functor_vcomp hA hB hZ hC hs Q.1 Q'.1 Q.2 Q.3 Q.4 Q'.2 Q'.3 Q'.4 hU ht hU'
      ht _ _ h hi).2 _ (φ.map fun φ =>
        ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)⟩

/-- A functor of centred bimodule categories belongs to a sub-4-category exactly when it does so
after it is translated to an official one and back. -/
theorem functor_move_iff (hA : S.object (br A)) (hB : S.object (br B)) (hZ : S.algebra Z)
    (hW : S.algebra W) {U U' : Canon.CenteredBimodule Z W} (hU : S.bimodule U)
    (hU' : S.bimodule U') (F : Canon.CenteredBimodule.Hom U U') :
    S.functor (centeredHom (homBack (moveHom F))) ↔ S.functor F := by
  have hC := algebra_of_centralStructureIso S (algBackIso Z).symm hA hB hZ
  have hD := algebra_of_centralStructureIso S (algBackIso W).symm hA hB hW
  let f := homBack (moveHom F)
  have e₀ : ∀ U : Canon.CenteredBimodule Z W, centered (centeredBack (move U)) = move U := fun U =>
    centered_centeredBack _
  have e₁ : ∀ U : Canon.CenteredBimodule Z W, (algBackIso W).target (centered (centeredBack
      (move U))) = (algBackIso Z).symm.source U := fun U => (congrArg _ (e₀ U)).trans
    ((targetEquiv (algBackIso W).symm (alg (algBack Z))).symm_apply_apply _)
  have e₂ : ∀ U : Canon.CenteredBimodule Z W, (algBackIso Z).source ((algBackIso W).target (centered
      (centeredBack (move U)))) = U := fun U => (congrArg _ (e₁ U)).trans
    ((sourceEquiv (algBackIso Z).symm W).symm_apply_apply U)
  have h₀ : ∀ U : Canon.CenteredBimodule Z W, S.bimodule U →
      S.bimodule (centered (centeredBack (move U))) := fun U hU =>
    (congrArg (fun X => S.bimodule X) (e₀ U)).mpr ((bimodule_move_iff hA hB hZ hW U).2 hU)
  have h₁ : ∀ U : Canon.CenteredBimodule Z W, S.bimodule U →
      S.bimodule ((algBackIso W).target (centered (centeredBack (move U)))) := fun U hU =>
    (bimodule_target_iff (algBackIso W) hA hB hD hC
      (isComposite_centered (PrTensor.CenteredBimod.Composite.ofRightAction _))).2 (h₀ U hU)
  have i₁ := functor_target_iff (algBackIso W) hA hB hD hC (h₀ U hU) (h₀ U' hU')
    (verticalOf (PrTensor.CenteredBimod.Composite.ofRightAction _))
    (verticalOf (PrTensor.CenteredBimod.Composite.ofRightAction _))
    (isVerticallyInduced_ofRightAction f)
  let V := verticalOf (PrTensor.CenteredBimod.Composite.ofLeftAction (centeredBack (move U)))
  let V' := verticalOf (PrTensor.CenteredBimod.Composite.ofLeftAction (centeredBack (move U')))
  have i₂ := functor_source_iff (algBackIso Z) hA hB hC hW (h₁ U hU) (h₁ U' hU')
    (verticalTarget (algBackIso W) V) (verticalTarget (algBackIso W) V')
    (F := homTargetEquiv (algBackIso W) _ _ (centeredHom f))
    ((isVerticallyInduced_ofLeftAction f).map fun φ =>
      ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)
  exact i₁.symm.trans (i₂.symm.trans (functor_congr (e₂ U) (e₂ U') HEq.rfl))

end Functor

/-! ### The sub-4-category of the proofs of the official one -/

variable (S) {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}

/-- **Objects.** The objects are those of `S`. -/
theorem object_subBrTens_iff : (moritaSubcategory (subBrTens S)).object A ↔ S.object A :=
  Iff.rfl

/-- **1-morphisms.** A central algebra belongs to the sub-4-category of the proofs of the official
one exactly when it belongs to `S` with its source and its target. -/
theorem algebra_subBrTens_iff (Z : Canon.CentralAlgebra A B) :
    (moritaSubcategory (subBrTens S)).algebra Z ↔ (S.object A ∧ S.object B) ∧ S.algebra Z :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, algebra_of_centralStructureIso S
      (algBackIso (A := brBack A) (B := brBack B) Z) h.1 h.2.1 h.2.2⟩,
    fun h => ⟨h.1.1, h.1.2, algebra_of_centralStructureIso S
      (algBackIso (A := brBack A) (B := brBack B) Z).symm h.1.1 h.1.2 h.2⟩⟩

/-- **2-morphisms.** A centred bimodule category belongs to the sub-4-category of the proofs of the
official one exactly when it belongs to `S` with its source and its target. -/
theorem bimodule_subBrTens_iff {Z W : Canon.CentralAlgebra A B} (U : Canon.CenteredBimodule Z W) :
    (moritaSubcategory (subBrTens S)).bimodule U ↔
      (S.object A ∧ S.object B) ∧ (S.algebra Z ∧ S.algebra W) ∧ S.bimodule U := by
  have hZ := algebra_subBrTens_iff S Z
  have hW := algebra_subBrTens_iff S W
  have hU := (congrArg (fun X => S.bimodule X)
    (centered_centeredBack (move (A := brBack A) (B := brBack B) U))).to_iff
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hZ := hZ.1 h.1
    have hW := hW.1 h.2.1
    exact ⟨hZ.1, ⟨hZ.2, hW.2⟩, (bimodule_move_iff (A := brBack A) (B := brBack B) hZ.1.1 hZ.1.2 hZ.2
      hW.2 U).1 (hU.1 h.2.2)⟩
  · exact ⟨hZ.2 ⟨h.1, h.2.1.1⟩, hW.2 ⟨h.1, h.2.1.2⟩, hU.2 ((bimodule_move_iff (A := brBack A)
      (B := brBack B) h.1.1 h.1.2 h.2.1.1 h.2.1.2 U).2 h.2.2)⟩

/-- **3-morphisms.** A functor of centred bimodule categories belongs to the sub-4-category of the
proofs of the official one exactly when it belongs to `S` with its source and its target. -/
theorem functor_subBrTens_iff {Z W : Canon.CentralAlgebra A B} {U U' : Canon.CenteredBimodule Z W}
    (F : Canon.CenteredBimodule.Hom U U') :
    (moritaSubcategory (subBrTens S)).functor F ↔ (S.object A ∧ S.object B) ∧
      (S.algebra Z ∧ S.algebra W) ∧ (S.bimodule U ∧ S.bimodule U') ∧ S.functor F := by
  have hU := bimodule_subBrTens_iff S U
  have hU' := bimodule_subBrTens_iff S U'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hU := hU.1 h.1
    have hU' := hU'.1 h.2.1
    exact ⟨hU.1, hU.2.1, ⟨hU.2.2, hU'.2.2⟩, (functor_move_iff (A := brBack A) (B := brBack B) hU.1.1
      hU.1.2 hU.2.1.1 hU.2.1.2 hU.2.2 hU'.2.2 F).1 h.2.2⟩
  · exact ⟨hU.2 ⟨h.1, h.2.1, h.2.2.1.1⟩, hU'.2 ⟨h.1, h.2.1, h.2.2.1.2⟩,
      (functor_move_iff (A := brBack A) (B := brBack B) h.1.1 h.1.2 h.2.1.1 h.2.1.2 h.2.2.1.1
        h.2.2.1.2 F).2 h.2.2.2⟩

end Published2.Links.BraidedMorita
