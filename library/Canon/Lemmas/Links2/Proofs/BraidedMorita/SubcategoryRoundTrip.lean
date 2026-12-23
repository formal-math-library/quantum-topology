/-
Official sub-4-categories of the Morita 4-category of braided tensor categories and those of the
proofs.
-/
import Canon.Lemmas.Links2.Proofs.BraidedMorita.OfSubBrTens
import Canon.Lemmas.Links2.Proofs.BraidedMorita.SubBrTens
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.HCompositeScalar
import Canon.Lemmas.TensorCat.InducedFunctorBasic

/-!
# Official sub-4-categories and those of the proofs

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. Each sub-4-category of the proofs,
`Canon.BraidedMoritaSubcategory k`, has an official one, `PrTensor.SubBrTens k`: the official cells
that belong to it with their sources and targets. Each official one has a sub-4-category of the
proofs: the cells whose translations belong to it. Every official sub-4-category is the one of its
sub-4-category of the proofs.

The translations of an official cell to the proofs and back replaces the central functor on pairs of
a central algebra by the tensor product of its two restrictions, an isomorphic functor. A closed
class of cells contains with a cell also the one whose central functors are replaced by isomorphic
ones, since these are composites with the identity cells.

## Main statements

* `Published2.Links.BraidedMorita.subBrTens_moritaSubcategory`: the official sub-4-category of the
  sub-4-category of the proofs of `S` is `S`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

section Change

variable {A B : Canon.BraidedTensorCat.{u, u, u + 1} k} {T : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier} (e : CentralStructureIso s t)
  {Z W V : Canon.CentralAlgebra A B}

/-- A vertical composite stays one when the central structure of its source is replaced by an
isomorphic one. -/
noncomputable def verticalSource
    {M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) W}
    {N : Canon.CenteredBimodule W V}
    {P : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) V}
    (h : Canon.VerticalComposition M N P) :
    Canon.VerticalComposition (e.source M) N (e.source P) where
  toBimoduleBalancedFunctor := h.toBimoduleBalancedFunctor
  universal := h.universal
  centeredLeft := CenteredTransport.carriesCentering_mapSource e.leftIso h.centeredLeft
  centeredRight := CenteredTransport.carriesCentering_mapSource e.rightIso h.centeredRight

/-- A vertical composite stays one when the central structure of its target is replaced by an
isomorphic one. -/
noncomputable def verticalTarget {M : Canon.CenteredBimodule Z W}
    {N : Canon.CenteredBimodule W (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {P : Canon.CenteredBimodule Z (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    (h : Canon.VerticalComposition M N P) :
    Canon.VerticalComposition M (e.target N) (e.target P) where
  toBimoduleBalancedFunctor := h.toBimoduleBalancedFunctor
  universal := h.universal
  centeredLeft := CenteredTransport.carriesCentering_mapTarget e.leftIso h.centeredLeft
  centeredRight := CenteredTransport.carriesCentering_mapTarget e.rightIso h.centeredRight

/-- A vertical composite stays one when the central structure of the middle algebra is replaced by
an isomorphic one. -/
noncomputable def verticalMiddle
    {M : Canon.CenteredBimodule Z (⟨T, s⟩ : Canon.CentralAlgebra A B)}
    {N : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) V}
    {P : Canon.CenteredBimodule Z V} (h : Canon.VerticalComposition M N P) :
    Canon.VerticalComposition (e.target M) (e.source N) P where
  toBimoduleBalancedFunctor := h.toBimoduleBalancedFunctor
  universal := h.universal
  centeredLeft := CenteredTransport.carriesCentering_middle e.leftIso h.centeredLeft
  centeredRight := CenteredTransport.carriesCentering_middle e.rightIso h.centeredRight

end Change

variable {S : PrTensor.SubBrTens k} {A B : PrTensor.BrTensCat k}

section Vertical

variable {C D E : PrTensor.CentralAlg A B}

/-- A vertical composite of the proofs of official centred bimodule categories, as an official
one. -/
noncomputable def compositeOf {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
    {Q : PrTensor.CenteredBimod C E}
    (T : Canon.VerticalComposition (centered M) (centered N) (centered Q)) :
    PrTensor.CenteredBimod.Composite M N Q :=
  ⟨bimodCompositeBack T.toBimoduleBalancedFunctor T.universal,
    (eq_ofBimodComposite_iff _ _).2 ⟨T.centeredLeft, T.centeredRight⟩⟩

/-- An official vertical composite as one of the proofs. -/
noncomputable def verticalOf {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
    {Q : PrTensor.CenteredBimod C E} (c : PrTensor.CenteredBimod.Composite M N Q) :
    Canon.VerticalComposition (centered M) (centered N) (centered Q) where
  toBimoduleBalancedFunctor := bimodComposite c.toComposite
  universal := isBalancedDeligneKellyProduct_bimodComposite c.toComposite
  centeredLeft := (carriesCentering_bimodComposite c).1
  centeredRight := (carriesCentering_bimodComposite c).2

variable {M M' : Canon.CenteredBimodule (alg C) (alg D)}
  {N N' : Canon.CenteredBimodule (alg D) (alg E)} {P P' : Canon.CenteredBimodule (alg C) (alg E)}

/-- An official sub-4-category is closed under the vertical composites of the proofs. -/
theorem two_verticalComposition (T : Canon.VerticalComposition M N P) (hM : S.two (centeredBack M))
    (hN : S.two (centeredBack N)) : S.two (centeredBack P) := by
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨P, rfl⟩ := (officialEquiv _ _).symm.surjective P
  exact (two_centered_iff S P).2 (S.two_composite (compositeOf T) ((two_centered_iff S M).1 hM)
    ((two_centered_iff S N).1 hN))

/-- An official sub-4-category is closed under the functors that are induced on vertical composites
in the sense of the proofs. -/
theorem three_verticalComposition {T : Canon.VerticalComposition M N P}
    {T' : Canon.VerticalComposition M' N' P'} {F : Canon.CenteredBimodule.Hom M M'}
    {G : Canon.CenteredBimodule.Hom N N'} {H : Canon.CenteredBimodule.Hom P P'}
    (φ : Canon.IsVerticallyInduced T.toBimoduleBalancedFunctor T'.toBimoduleBalancedFunctor F G H)
    (hF : S.three (homBack F)) (hG : S.three (homBack G)) : S.three (homBack H) := by
  obtain ⟨M, rfl⟩ := (officialEquiv _ _).symm.surjective M
  obtain ⟨N, rfl⟩ := (officialEquiv _ _).symm.surjective N
  obtain ⟨P, rfl⟩ := (officialEquiv _ _).symm.surjective P
  obtain ⟨M', rfl⟩ := (officialEquiv _ _).symm.surjective M'
  obtain ⟨N', rfl⟩ := (officialEquiv _ _).symm.surjective N'
  obtain ⟨P', rfl⟩ := (officialEquiv _ _).symm.surjective P'
  exact (three_homBack_iff S H).2 (S.three_induced (compositeOf T) (compositeOf T')
    ((isInducedFunctor_iff (compositeOf T) (compositeOf T') (centeredHomBack F) (centeredHomBack G)
      (centeredHomBack H)).2 φ) ((three_homBack_iff S F).1 hF) ((three_homBack_iff S G).1 hG))

end Vertical

section Identity

variable (C : PrTensor.CentralAlg A B)

/-- A central algebra as the composite of a regular algebra and itself. -/
noncomputable def unitComposition :
    Canon.CentralAlgebraComposition (alg (PrTensor.CentralAlg.regular A)) (alg C) (alg C) :=
  (regularIso A).compositionFst (Canon.CentralAlgebraComposition.leftUnit (alg C))

/-- A central algebra belongs to an official sub-4-category exactly when the one that is translated
forth and back does. -/
theorem one_algBack_alg_iff : S.one (algBack (alg C)) ↔ S.one C :=
  ⟨fun h => S.one_composite (compositeEquiv.symm ((algBackIso (alg C)).symm.compositionSnd
      (unitComposition C))) (S.one_regular (S.obj_source h)) h,
    fun h => S.one_composite (compositeEquiv.symm ((algBackIso (alg C)).symm.compositionTarget
      (unitComposition C))) (S.one_regular (S.obj_source h)) h⟩

/-- The identity bimodule of a central algebra of an official sub-4-category belongs to it also as
a bimodule to the central algebra that is translated forth and back. -/
theorem two_target_identity (h : S.one C) :
    S.two (centeredBack ((algBackIso (alg C)).symm.target (alg C).identityBimodule)) :=
  two_horizontal (horizontalTarget (algBackIso (alg C)).symm (hcompositeForward
      (PrTensorLemmas.hcompositeRegular (compositeEquiv.symm (unitComposition C)))))
    ((two_centered_iff S _).2 (S.two_regular (S.one_regular (S.obj_source h))))
      ((two_centered_iff S _).2 (S.two_regular h))

/-- The identity bimodule of a central algebra of an official sub-4-category belongs to it also as
a bimodule from the central algebra that is translated forth and back. -/
theorem two_source_identity (h : S.one C) :
    S.two (centeredBack ((algBackIso (alg C)).symm.source (alg C).identityBimodule)) :=
  two_horizontal (horizontalSource (algBackIso (alg C)).symm (hcompositeForward
      (PrTensorLemmas.hcompositeRegular (compositeEquiv.symm (unitComposition C)))))
    ((two_centered_iff S _).2 (S.two_regular (S.one_regular (S.obj_source h))))
      ((two_centered_iff S _).2 (S.two_regular h))

end Identity

section Bimodule

variable {C D : PrTensor.CentralAlg A B}

/-- A centred bimodule category belongs to an official sub-4-category exactly when the one with the
source translated forth and back does. -/
theorem two_source_iff (M : PrTensor.CenteredBimod C D) :
    S.two (centeredBack ((algBackIso (alg C)).symm.source (centered M))) ↔ S.two M := by
  let V := verticalOf (PrTensor.CenteredBimod.Composite.ofLeftAction M)
  refine ⟨fun h => (two_centered_iff S M).1 ?_, fun h => ?_⟩
  · exact two_verticalComposition (verticalMiddle (algBackIso (alg C)).symm V)
      (two_target_identity C ((one_algBack_alg_iff C).1 (S.one_source h))) h
  · exact two_verticalComposition (verticalSource (algBackIso (alg C)).symm V)
      (two_source_identity C (S.one_source h)) ((two_centered_iff S M).2 h)

/-- A centred bimodule category belongs to an official sub-4-category exactly when the one with the
target translated forth and back does. -/
theorem two_target_iff (M : PrTensor.CenteredBimod C D) :
    S.two (centeredBack ((algBackIso (alg D)).symm.target (centered M))) ↔ S.two M := by
  let V := verticalOf (PrTensor.CenteredBimod.Composite.ofRightAction M)
  refine ⟨fun h => (two_centered_iff S M).1 ?_, fun h => ?_⟩
  · exact two_verticalComposition (verticalMiddle (algBackIso (alg D)).symm V) h
      (two_source_identity D ((one_algBack_alg_iff D).1 (S.one_target h)))
  · exact two_verticalComposition (verticalTarget (algBackIso (alg D)).symm V)
      ((two_centered_iff S M).2 h) (two_target_identity D (S.one_target h))

/-- A centred bimodule category belongs to an official sub-4-category exactly when the one that is
translated forth and back does. -/
theorem two_move_iff (M : PrTensor.CenteredBimod C D) :
    S.two (centeredBack (move (centered M))) ↔ S.two M := by
  refine Iff.trans ?_ (two_source_iff M)
  have h := two_target_iff (S := S) (centeredBack ((algBackIso (alg C)).symm.source (centered M)))
  rw [centered_centeredBack] at h
  exact h

variable {M N : PrTensor.CenteredBimod C D} (f : M ⟶ N)

/-- A functor of centred bimodule categories is induced by an identity and itself on the composites
with an identity on the left. -/
theorem isVerticallyInduced_ofLeftAction :
    Canon.IsVerticallyInduced
      (bimodComposite (PrTensor.CenteredBimod.Composite.ofLeftAction M).toComposite)
      (bimodComposite (PrTensor.CenteredBimod.Composite.ofLeftAction N).toComposite)
      (centeredHom (𝟙 (PrTensor.CenteredBimod.regular C))) (centeredHom f) (centeredHom f) :=
  (isInducedFunctor_iff _ _ _ _ _).1
    (TensorCat.isInducedFunctor_ofLeftAction _ _ f.toHom.toBimoduleFunctor)

/-- A functor of centred bimodule categories is induced by itself and an identity on the composites
with an identity on the right. -/
theorem isVerticallyInduced_ofRightAction :
    Canon.IsVerticallyInduced
      (bimodComposite (PrTensor.CenteredBimod.Composite.ofRightAction M).toComposite)
      (bimodComposite (PrTensor.CenteredBimod.Composite.ofRightAction N).toComposite)
      (centeredHom f) (centeredHom (𝟙 (PrTensor.CenteredBimod.regular D))) (centeredHom f) :=
  (isInducedFunctor_iff _ _ _ _ _).1
    (TensorCat.isInducedFunctor_ofRightAction _ _ f.toHom.toBimoduleFunctor)

/-- A functor of centred bimodule categories belongs to an official sub-4-category exactly when the
one with the source translated forth and back does. -/
theorem three_source_iff :
    S.three (homBack (homSourceEquiv (algBackIso (alg C)).symm _ _ (centeredHom f))) ↔
      S.three f := by
  let e := (algBackIso (alg C)).symm
  let V := verticalOf (PrTensor.CenteredBimod.Composite.ofLeftAction M)
  let V' := verticalOf (PrTensor.CenteredBimod.Composite.ofLeftAction N)
  let i := centeredHom (𝟙 (PrTensor.CenteredBimod.regular C))
  have φ := isVerticallyInduced_ofLeftAction f
  refine ⟨fun h => (three_homBack_iff S (centeredHom f)).1 ?_, fun h => ?_⟩
  · exact three_verticalComposition (T := verticalMiddle e V) (T' := verticalMiddle e V')
      (F := homTargetEquiv e _ _ i)
      (φ.map fun φ => ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)
      (S.three_id (two_target_identity C
        ((one_algBack_alg_iff C).1 (S.one_source (S.two_source h))))) h
  · exact three_verticalComposition (T := verticalSource e V) (T' := verticalSource e V')
      (F := homSourceEquiv e _ _ i)
      (φ.map fun φ => ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)
      (S.three_id (two_source_identity C (S.one_source (S.two_source h))))
      ((three_homBack_iff S (centeredHom f)).2 h)

/-- A functor of centred bimodule categories belongs to an official sub-4-category exactly when the
one with the target translated forth and back does. -/
theorem three_target_iff :
    S.three (homBack (homTargetEquiv (algBackIso (alg D)).symm _ _ (centeredHom f))) ↔
      S.three f := by
  let e := (algBackIso (alg D)).symm
  let V := verticalOf (PrTensor.CenteredBimod.Composite.ofRightAction M)
  let V' := verticalOf (PrTensor.CenteredBimod.Composite.ofRightAction N)
  let i := centeredHom (𝟙 (PrTensor.CenteredBimod.regular D))
  have φ := isVerticallyInduced_ofRightAction f
  refine ⟨fun h => (three_homBack_iff S (centeredHom f)).1 ?_, fun h => ?_⟩
  · exact three_verticalComposition (T := verticalMiddle e V) (T' := verticalMiddle e V')
      (G := homSourceEquiv e _ _ i)
      (φ.map fun φ => ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩) h
      (S.three_id (two_source_identity D
        ((one_algBack_alg_iff D).1 (S.one_target (S.two_source h)))))
  · exact three_verticalComposition (T := verticalTarget e V) (T' := verticalTarget e V')
      (G := homTargetEquiv e _ _ i)
      (φ.map fun φ => ⟨φ.iso, φ.naturality, φ.balance, φ.leftAction, φ.rightAction⟩)
      ((three_homBack_iff S (centeredHom f)).2 h)
      (S.three_id (two_target_identity D (S.one_target (S.two_source h))))

/-- A functor of centred bimodule categories belongs to an official sub-4-category exactly when the
one that is translated forth and back does. -/
theorem three_move_iff : S.three (homBack (moveHom (centeredHom f))) ↔ S.three f := by
  refine Iff.trans ?_ (three_source_iff f)
  refine Iff.trans ?_ (three_target_iff
    (homBack (homSourceEquiv (algBackIso (alg C)).symm _ _ (centeredHom f))))
  refine three_congr S ?_ ?_ HEq.rfl
  · rw [centered_centeredBack]
  · rw [centered_centeredBack]

end Bimodule

/-- Official sub-4-categories with the same cells are equal. -/
theorem subBrTens_ext {S S' : PrTensor.SubBrTens k} (h₀ : ∀ A, S.obj A ↔ S'.obj A)
    (h₁ : ∀ {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B), S.one C ↔ S'.one C)
    (h₂ : ∀ {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
      (M : PrTensor.CenteredBimod C D), S.two M ↔ S'.two M)
    (h₃ : ∀ {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
      {M N : PrTensor.CenteredBimod C D} (f : M ⟶ N), S.three f ↔ S'.three f) : S = S' := by
  obtain ⟨o, a, b, f, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨o', a', b', f', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := S'
  obtain rfl : o = o' := funext fun A => propext (h₀ A)
  obtain rfl : @a = @a' := by
    funext A B C
    exact propext (h₁ C)
  obtain rfl : @b = @b' := by
    funext A B C D M
    exact propext (h₂ M)
  obtain rfl : @f = @f' := by
    funext A B C D M N f
    exact propext (h₃ f)
  rfl

/-- **Sub-4-categories of the Morita 4-category of braided tensor categories.** Every official
sub-4-category `S` comes from one of the proofs: the official cells that belong to the
sub-4-category of the proofs of `S` are those of `S`. -/
theorem subBrTens_moritaSubcategory (S : PrTensor.SubBrTens k) :
    subBrTens (moritaSubcategory S) = S := by
  have h₁ : ∀ {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B),
      IsOne (moritaSubcategory S) C ↔ S.one C := fun C =>
    ⟨fun h => (one_algBack_alg_iff C).1 h.2.2, fun h =>
      ⟨S.obj_source h, S.obj_target h, (one_algBack_alg_iff C).2 h⟩⟩
  have h₂ : ∀ {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
      (M : PrTensor.CenteredBimod C D), IsTwo (moritaSubcategory S) M ↔ S.two M := fun M =>
    ⟨fun h => (two_move_iff M).1 h.2.2, fun h =>
      ⟨(h₁ _).2 (S.one_source h), (h₁ _).2 (S.one_target h), (two_move_iff M).2 h⟩⟩
  have h₃ : ∀ {A B : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
      {M N : PrTensor.CenteredBimod C D} (f : M ⟶ N), IsThree (moritaSubcategory S) f ↔ S.three f :=
    fun f => ⟨fun h => (three_move_iff f).1 h.2.2, fun h =>
      ⟨(h₂ _).2 (S.two_source h), (h₂ _).2 (S.two_target h), (three_move_iff f).2 h⟩⟩
  exact subBrTens_ext (fun _ => Iff.rfl) h₁ h₂ h₃

end Published2.Links.BraidedMorita
