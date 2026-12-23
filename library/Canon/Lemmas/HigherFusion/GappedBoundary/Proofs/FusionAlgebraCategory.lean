/-
The algebra of a fusion category is that category with its tensor product.
-/
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.EndOfRegular
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.SplitsOverFus
import Canon.Lemmas.FurtherTheory.FusionLoops.RegularEndValue
import Canon.Lemmas.FurtherNotions.FusTheories.UnderlyingLabel
import Canon.Lemmas.FurtherNotions.FusionAlgebraExample.IdentityMonad
import Canon.Lemmas.FurtherNotions.Proofs.EndAlgebra
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# The algebra of a fusion category is the category

The algebra of a fusion category `Φ`, inside an embedding of `Fus` in a symmetric monoidal
3-category, is the monad of an adjunction whose left adjoint is `Φ` as a module over itself. Here
that monad is identified with the category `Φ`: its arrow is `Φ` with vector spaces acting on both
sides, and its product is that of the endomorphisms of a 1-morphism whose endomorphisms, with their
composition, are `Φ` with its tensor product.

## Main results

* `HigherFusion.SplitColimits.π₀_monadArrow_eq`: the arrow of the monad of a homotopy coherent
  adjunction is the composite of the left adjoint and any right adjoint of it.
* `HigherFusion.FusEmbedding.IsFusionAlgebra.isArrowValue`: the arrow of the algebra of `Φ` is every
  `Vect`–`Vect` bimodule category linearly equivalent to `Φ`.
* `HigherFusion.FusEmbedding.IsFusionAlgebra.exists_isEndCategory`: the algebra of `Φ` is the monad
  of an adjunction whose left adjoint `f` starts at a unit and has `Φ` as its monoidal category of
  endomorphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
  BraidedDualizability.Reading FusionFieldTheory.Dualizable MonoidalCategory

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion

/-- The arrow of the walking monad. -/
abbrev monadArrow : (moduleCells {1}).obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :=
  ⟨FurtherNotions.FusionAlgebraExample.monadLetter, fun _ => rfl⟩

/-- Linearly equivalent bimodule categories over vector spaces label equivalent 1-morphisms. -/
theorem isEquivalentObj_one_of_isEquivalence {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {M N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)}
    (F : M.carrier ⥤ N.carrier) [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    IsEquivalentObj _ (P.one M) (P.one N) := by
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) M.carrier := M.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) M.carrier := M.bimodule
  let : MonoidalLeftAction (FGModuleCat.{0} ℂ) N.carrier := N.leftAction
  let : MonoidalRightAction (FGModuleCat.{0} ℂ) N.carrier := N.rightAction
  let : BimoduleCategory (FGModuleCat.{0} ℂ) (FGModuleCat.{0} ℂ) N.carrier := N.bimodule
  obtain ⟨χ, hχ⟩ := FiniteModules.exists_bimoduleFunctor_of_isRightExactLinear
    (M := M.carrier) (N := N.carrier) M.leftAction_bilinear N.leftAction_bilinear
    M.rightAction_bilinear N.rightAction_bilinear
    (F := F) ⟨inferInstance, inferInstance, inferInstance⟩
  let a : M ⟶ N := χ
  have : a.toFunctor.IsEquivalence := (congrArg Functor.IsEquivalence hχ).mpr inferInstance
  obtain ⟨b, ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence a this
  exact P.one_equiv_iff.2 ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

namespace SplitColimits

open AdjunctionCells (one two)

/-- The letter of a strict adjunction is the composite of its two arrows. -/
theorem homMk_leftArrow_comp_rightArrow {X : NUpleSimplicialSpace.{0} 3}
    (a : adjunctionShape ⟶ X) {u z : X.Obj} (hu : objMap a one = u) (hz : objMap a two = z) :
    hoCat.homMk (leftArrow a hu hz) ≫ hoCat.homMk (rightArrow a hu hz) =
      hoCat.homMk (letterArrow a hu) := by
  have h := hoCat.homMk_comp (letterWitness a hu hz)
  have h₁ := compFirst_triWitness a 0 1 2 (by decide) (by decide) hu hz hu
  have h₂ := compSecond_triWitness a 0 1 2 (by decide) (by decide) hu hz hu
  have h₃ := compComposite_triWitness a 0 1 2 (by decide) (by decide) hu hz hu
  exact (congrArg₂ (· ≫ ·) (congrArg hoCat.homMk h₁.symm) (congrArg hoCat.homMk h₂.symm)).trans
    (h.trans (congrArg hoCat.homMk h₃))

variable {Y : NUpleSimplicialSpace.{0} 3} (hY : IsCompleteNFoldSegal Y)

include hY in
/-- A homotopy coherent adjunction has a strict model with the same values up to paths. -/
theorem exists_strict_values (b : CoherentMap adjunctionShape Y) :
    ∃ a : adjunctionShape ⟶ fibrantModel Y, ∀ (K : (Fin 3 → SimplexCategory)ᵒᵖ)
      (c : adjunctionCells.obj K), SSet.π₀.mk ((a.app K).app (op ⦋0⦌) c) =
        SSet.mapπ₀ ((toFibrantModel Y).app K) (SSet.π₀.mk (cellValue b K c)) := by
  obtain ⟨a, ha⟩ := exists_π₀_mk_ofNatTrans_eq hY b
  refine ⟨a, fun K c => ?_⟩
  have h := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := adjunctionShape)
    (G := fibrantModel Y) K c)) ha
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact (congrArg SSet.π₀.mk (coherentNat.evalAt_ofNatTrans a K c).symm).trans (h.trans
    (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) b)
      (coherentNat.postcomp_evalAt (toFibrantModel Y) K c))))

/-- **The arrow of the monad of a coherent adjunction** with left arrow `f` is the composite of `f`
and any right adjoint of `f`. -/
theorem π₀_monadArrow_eq (b : CoherentMap adjunctionShape Y) {x y : Y.Obj}
    {f : (Y.homSpace x y).Obj} {r : (Y.homSpace y x).Obj} {w : (Y.homSpace x x).Obj}
    (hf : SSet.π₀.mk (cellValue b (op (CobordismProgram.arrowIndex 2))
      FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk (objMap (homSpaceArrow Y x y) f))
    (h : IsAdjointPair (n := 1) hY (hoCat.homMk f) (hoCat.homMk r))
    (hw : hoCat.homMk f ≫ hoCat.homMk r = hoCat.homMk w) :
    SSet.π₀.mk (cellValue b (op (CobordismProgram.arrowIndex 2))
        ((monadToAdjunction.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) monadArrow)) =
      SSet.π₀.mk (objMap (homSpaceArrow Y x x) w) := by
  obtain ⟨a, ha⟩ := exists_strict_values hY b
  have hF := isCompleteNFoldSegal_fibrantModel hY
  let q := toFibrantModel Y
  have onArrow : ∀ {x y : Y.Obj} (g : (Y.homSpace x y).Obj),
      SSet.mapπ₀ (q.app (op (CobordismProgram.arrowIndex 2)))
          (SSet.π₀.mk (objMap (homSpaceArrow _ x y) g)) =
        SSet.π₀.mk (objMap (homSpaceArrow _ (objMap q x) (objMap q y))
          (objMap (homSpaceMap q x y) g)) := fun g =>
    (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
      (congrArg (fun t => objMap t g) (homSpaceMap_comp_homSpaceArrow q _ _)).symm)
  obtain ⟨i, j, hij⟩ := exists_iso_leftArrow hF a (u := objMap a one) (z := objMap a two)
    rfl rfl (objMap (homSpaceMap q x y) f)
    ((ha _ _).trans ((congrArg (SSet.mapπ₀ _) hf).trans (onArrow f)))
  have hR : hoCat.homMk (rightArrow a (u := objMap a one) (z := objMap a two) rfl rfl) =
      j.symm.hom ≫ hoCat.homMk (objMap (homSpaceMap q y x) r) ≫ i.symm.hom := by
    have h₁ : IsAdjointPair (n := 1) hF (hoCat.homMk (objMap (homSpaceMap q x y) f))
        (hoCat.homMk (objMap (homSpaceMap q y x) r)) :=
      isAdjointPair_congr (hoCat.map_map_homMk q f).symm (hoCat.map_map_homMk q r).symm
        (isAdjointPair_map hY hF q h)
    have h' := h₁.conj i j.symm
    rw [Iso.symm_inv, ← hij] at h'
    exact (isAdjointPair_arrows hF a rfl rfl).unique h'
  have hL : hoCat.homMk (letterArrow a (u := objMap a one) rfl) =
      i.hom ≫ hoCat.homMk (objMap (homSpaceMap q x x) w) ≫ i.inv := by
    have hqw : hoCat.homMk (objMap (homSpaceMap q x x) w) =
        hoCat.homMk (objMap (homSpaceMap q x y) f) ≫ hoCat.homMk (objMap (homSpaceMap q y x) r) :=
      (hoCat.map_map_homMk q w).symm.trans ((congrArg (hoCat.map q).map hw.symm).trans
        (((hoCat.map q).map_comp _ _).trans
          (congrArg₂ (· ≫ ·) (hoCat.map_map_homMk q f) (hoCat.map_map_homMk q r))))
    refine (homMk_leftArrow_comp_rightArrow a (u := objMap a one) (z := objMap a two)
      rfl rfl).symm.trans ?_
    rw [hij, hR, hqw]
    simp
  refine ((isWeakEquivalence_toFibrantModel Y) _).bijective_mapπ₀.1
    ((ha _ _).symm.trans (Eq.trans ?_ (onArrow w).symm))
  have e : objMap (homSpaceArrow _ _ _) (letterArrow a (u := objMap a one) rfl) =
      (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
        ((monadToAdjunction.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) monadArrow) :=
    (homCell_arrowAt _ _).trans
      (congrArg ((a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌))
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))
  refine (congrArg SSet.π₀.mk e).symm.trans ((arrowClass_homMk hF _).symm.trans ?_)
  rw [hL, arrowClass_comp_left, arrowClass_comp_right]
  exact arrowClass_homMk hF _

end SplitColimits

namespace FusEmbedding

open SplitColimits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {Φ : FinTensorCat.{0, 0, 1} ℂ} {α : CoherentMap monadShape (C.obj (1 : ℕ))}

/-- Two equivalences of a category of 2-morphisms that preserve multiples differ by a linear
functor. -/
theorem additive_and_linear_inv_comp (E : FusEmbedding C) {x y : (E.part.obj (1 : ℕ)).Obj}
    {f f' : ((E.part.obj (1 : ℕ)).homSpace x y).Obj}
    {B B' : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [Limits.HasBinaryBiproducts B]
    [Category* B'] [Preadditive B'] [Linear ℂ B']
    {G : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B} [G.IsEquivalence]
    {G' : hoCat (((E.part.obj (1 : ℕ)).homSpace x y).homSpace f f') ⥤ B'} [G'.IsEquivalence]
    (hG : E.PreservesScalarMultiples G) (hG' : E.PreservesScalarMultiples G') :
    (G.inv ⋙ G').Additive ∧ (G.inv ⋙ G').Linear ℂ := by
  have hsmul : ∀ (z : ℂ) {X Y : B} (m : X ⟶ Y),
      (G.inv ⋙ G').map (z • m) = z • (G.inv ⋙ G').map m := fun z X Y m => by
    obtain ⟨θ, hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z (G.inv.map m)
    have e : θ = G.inv.map (z • m) := G.map_injective ((hG z _ θ hθ).trans (by
      rw [G.fun_inv_map, G.fun_inv_map, Linear.smul_comp, Linear.comp_smul]; rfl))
    rw [Functor.comp_map, Functor.comp_map, ← e]
    exact hG' z _ θ hθ
  have : (G.inv ⋙ G').PreservesZeroMorphisms :=
    ⟨fun X Y => by simpa using hsmul 0 (0 : X ⟶ Y)⟩
  have : Limits.PreservesBinaryBiproducts (G.inv ⋙ G') :=
    Limits.preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact ⟨Functor.additive_of_preservesBinaryBiproducts _, ⟨fun m z => hsmul z m⟩⟩

/-- The left adjoint of the algebra of `Φ` as a 1-morphism out of a chosen unit of the model. -/
theorem exists_leftAdjoint_model {a : CoherentMap adjunctionShape (E.model.obj (1 : ℕ))}
    (hu : IsUnitObj E.model (cellValue a (op (zeroIndex 3)) FreeAdjunctionCell.leftAdjointSource)) :
    ∃ (e : (E.model.obj (0 : ℕ)).Obj) (y : (E.model.obj (1 : ℕ)).Obj)
      (l : ((E.model.obj (1 : ℕ)).homSpace
        (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e) y).Obj),
      SSet.π₀.mk (cellValue a (op (CobordismProgram.arrowIndex 2))
        FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk (objMap (homSpaceArrow _ _ _) l) := by
  have hX := E.model_complete.2 (1 : ℕ)
  obtain ⟨-, e, he⟩ := hu
  let c := cellValue a (op (CobordismProgram.arrowIndex 2)) FreeAdjunctionCell.leftAdjoint
  obtain ⟨g, hg⟩ := exists_homSpaceArrow_eq_of_ends (E.model.obj (1 : ℕ)) c
    (fun _ => SimplexCategory.const _ _ 0)
    (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) fun _ => SimplexCategory.const _ _ 0) rfl rfl
  have hs : SSet.π₀.mk (((E.model.obj (1 : ℕ)).map (show zeroIndex 3 ⟶
      CobordismProgram.arrowIndex 2 from fun _ => SimplexCategory.const _ _ 0).op).app (op ⦋0⦌) c) =
        SSet.π₀.mk (cellValue a (op (zeroIndex 3)) FreeAdjunctionCell.leftAdjointSource) :=
    (coherentNat.π₀_mk_evalAt_map a (show zeroIndex 3 ⟶ CobordismProgram.arrowIndex 2 from
      fun _ => SimplexCategory.const _ _ 0).op FreeAdjunctionCell.leftAdjoint).symm.trans
        (congrArg (fun w => SSet.π₀.mk (cellValue a _ w))
          (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)))
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).2
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 he).trans hs.symm))
  obtain ⟨l, hl⟩ := hoCat.exists_homMk_eq hX.1.isSegalSpace_zeroSlice (i.hom ≫ hoCat.homMk g)
  refine ⟨e, _, l, ?_⟩
  refine (congrArg SSet.π₀.mk hg).symm.trans ((arrowClass_homMk hX g).symm.trans
    (Eq.trans ?_ (arrowClass_homMk hX l)))
  rw [hl, arrowClass_comp_left]

/-- The image of an arrow in the space of all arrows. -/
theorem homSpaceArrow_homSpaceMap {Z Z' : NUpleSimplicialSpace.{0} 3} (g : Z ⟶ Z') {x y : Z.Obj}
    (p : (Z.homSpace x y).Obj) :
    objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap g x y) p) =
      (g.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) (objMap (homSpaceArrow _ x y) p) :=
  congrArg (fun t => objMap t p) (homSpaceMap_comp_homSpaceArrow g x y)

/-- An arrow of the model over a regular module of the fusion category `Φ` has `Φ` as its
endomorphisms in the part. -/
theorem isEndCategory_of_isRegularLabel [IsMultifusion ℂ Φ.carrier]
    {c : ((E.model.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (hc : IsRegularLabel (X := (E.tc.obj (1 : ℕ)).curry _⦋1⦌)
      (fun M => objMap (homSpaceArrow _ (E.pres.obj (FinTensorCat.vect ℂ)) (E.pres.obj Φ))
        (E.pres.one M)) (objMap ((curryMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app
          (op ⦋1⦌)) c))
    {x y : (E.model.obj (1 : ℕ)).Obj} {l : ((E.model.obj (1 : ℕ)).homSpace x y).Obj}
    (hl : SSet.π₀.mk c = SSet.π₀.mk (objMap (homSpaceArrow _ x y) l)) :
    E.IsEndCategory Φ.carrier (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) l) := by
  obtain ⟨M, hM, hc⟩ := hc
  refine E.isEndCategory_of_isArrowValue_regular _ ⟨c,
    isEquivalentObj_trans_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows E.pres.complete) hc
      (IsEquivalentObj.map _ (FurtherTheory.isEquivalentObj_one_regularFromVect E.pres hM)),
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))) _ _).2 ?_⟩
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
    ((E.incl.app (1 : ℕ) ≫ E.partι.app (1 : ℕ)).app (op (CobordismProgram.arrowIndex 2)))) hl).trans
      (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk
        ((homSpaceArrow_homSpaceMap (E.partι.app (1 : ℕ)) _).trans
          (congrArg _ (homSpaceArrow_homSpaceMap (E.incl.app (1 : ℕ)) l))).symm)

/-- Units of the model of `Fus` go to units of the part. -/
theorem isUnitObj_incl {x : (E.model.obj (1 : ℕ)).Obj} (h : IsUnitObj E.model x) :
    IsUnitObj E.part (objMap (E.incl.app (1 : ℕ)) x) := by
  obtain ⟨-, e, he⟩ := h
  exact ⟨E.part_complete.1, objMap (E.incl.app (0 : ℕ)) e,
    (congrArg (fun t => objMap t e) (E.incl.naturality (SegalGamma.unitHom (1 : ℕ)))) ▸
      IsEquivalentObj.map (E.incl.app (1 : ℕ)) he⟩

/-- The values of the image of a homotopy coherent adjunction of the model. -/
theorem cellValue_incl (a : CoherentMap adjunctionShape (E.model.obj (1 : ℕ)))
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) (c : adjunctionCells.obj K) :
    cellValue ((coherentNat.postcomp adjunctionShape (E.incl.app (1 : ℕ))).app (op ⦋0⦌) a) K c =
      ((E.incl.app (1 : ℕ)).app K).app (op ⦋0⦌) (cellValue a K c) :=
  congrArg (fun t => t.app (op ⦋0⦌) a) (coherentNat.postcomp_evalAt (E.incl.app (1 : ℕ)) K c)

/-- The left adjoint of the image of a homotopy coherent adjunction of the model. -/
theorem π₀_cellValue_incl_leftAdjoint {a : CoherentMap adjunctionShape (E.model.obj (1 : ℕ))}
    {x y : (E.model.obj (1 : ℕ)).Obj} {l : ((E.model.obj (1 : ℕ)).homSpace x y).Obj}
    (h : SSet.π₀.mk (cellValue a (op (CobordismProgram.arrowIndex 2))
      FreeAdjunctionCell.leftAdjoint) = SSet.π₀.mk (objMap (homSpaceArrow _ x y) l)) :
    SSet.π₀.mk (cellValue ((coherentNat.postcomp adjunctionShape (E.incl.app (1 : ℕ))).app
        (op ⦋0⦌) a) (op (CobordismProgram.arrowIndex 2)) FreeAdjunctionCell.leftAdjoint) =
      SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) l)) :=
  (congrArg SSet.π₀.mk (cellValue_incl a _ _)).trans ((SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ ((E.incl.app (1 : ℕ)).app _)) h).trans ((SSet.mapπ₀_mk _ _).trans
      (congrArg SSet.π₀.mk (homSpaceArrow_homSpaceMap (E.incl.app (1 : ℕ)) l).symm))))

/-- **The algebra of the fusion category `Φ` is an endomorphism algebra**: it is the monad of an
adjunction whose left adjoint `f` starts at a unit, and the endomorphisms of `f`, with composition
as the tensor product, are the monoidal category `Φ`. -/
theorem IsFusionAlgebra.exists_isEndCategory (h : E.IsFusionAlgebra Φ α) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      IsUnitObj E.part a ∧ E.IsEndCategory Φ.carrier f ∧
      IsMonadOfUnit E.partι (fun c => SSet.π₀.mk (cellValue c
        (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) FreeAdjunctionCell.leftAdjoint) =
          SSet.π₀.mk (objMap (homSpaceArrow _ a b) f)) α := by
  obtain ⟨hΦ, a, hu, hl, hα⟩ := h
  have := hΦ.1
  obtain ⟨e, y, l, hal⟩ := exists_leftAdjoint_model hu
  refine ⟨_, _, objMap (homSpaceMap (E.incl.app (1 : ℕ)) _ _) l, ?_,
    isEndCategory_of_isRegularLabel hl hal,
    (coherentNat.postcomp adjunctionShape (E.incl.app (1 : ℕ))).app (op ⦋0⦌) a, ?_, ?_, ?_⟩
  · exact isUnitObj_incl ⟨E.model_complete.1, e, IsEquivalentObj.refl _ _⟩
  · exact (cellValue_incl a (op (zeroIndex 3)) FreeAdjunctionCell.leftAdjointSource).symm ▸
      isUnitObj_incl hu
  · exact π₀_cellValue_incl_leftAdjoint hal
  · refine hα.trans (congrArg SSet.π₀.mk ?_)
    refine (congrArg (fun t => t.app (op ⦋0⦌)
      ((coherentNat.precomp monadToAdjunction (E.model.obj (1 : ℕ))).app (op ⦋0⦌) a))
      (coherentNat.postcomp_comp monadShape (E.incl.app (1 : ℕ)) (E.partι.app (1 : ℕ)))).trans ?_
    exact congrArg ((coherentNat.postcomp monadShape (E.partι.app (1 : ℕ))).app (op ⦋0⦌))
      (congrArg (fun t => t.app (op ⦋0⦌) a)
        (coherentNat.precomp_postcomp monadToAdjunction (E.incl.app (1 : ℕ))))

/-- An adjoint pair of classes and a composite, as an adjunction of 1-morphisms. -/
theorem exists_adjunction_of_isAdjointPair {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {a b : X.Obj} {f : (X.homSpace a b).Obj}
    {r : (X.homSpace b a).Obj} {w : (X.homSpace a a).Obj}
    (h : IsAdjointPair (n := n + 1) hX (hoCat.homMk f) (hoCat.homMk r))
    (hw : hoCat.homMk f ≫ hoCat.homMk r = hoCat.homMk w) :
    ∃ (_ : Bicategory.Adjunction ((arrowHom hX a b).obj (hoCat.mk f))
        ((arrowHom hX b a).obj (hoCat.mk r)))
      (_ : (arrowHom hX a a).obj (hoCat.mk (X.idHom a)) ≅ 𝟙 _),
      Nonempty ((arrowHom hX a a).obj (hoCat.mk w) ≅
        (arrowHom hX a b).obj (hoCat.mk f) ≫ (arrowHom hX b a).obj (hoCat.mk r)) := by
  obtain ⟨f', r', hf, hr, ⟨A⟩⟩ := h
  obtain ⟨i₁⟩ := nonempty_iso_of_homMk_eq (n := n + 1) hX hf
  obtain ⟨i₂⟩ := nonempty_iso_of_homMk_eq (n := n + 1) hX hr
  obtain ⟨j⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX a
  obtain ⟨ψ⟩ := nonempty_markedHom_comp_iso (n := n + 1) hX hw
  exact ⟨(A.ofIsoLeft ((arrowHom hX a b).mapIso i₁)).ofIsoRight ((arrowHom hX b a).mapIso i₂), j,
    ⟨ψ.symm⟩⟩

/-- The category of endomorphisms of `f` is, linearly, that of the points of the composite of `f`
and a right adjoint of `f`. -/
theorem exists_points_of_isEndCategory {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    {a b : (E.part.obj (1 : ℕ)).Obj} {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj}
    (hf : E.IsEndCategory B f) {r : ((E.part.obj (1 : ℕ)).homSpace b a).Obj}
    (hr : IsAdjointPair (n := 1) (E.part_complete.2 (1 : ℕ)) (hoCat.homMk f) (hoCat.homMk r))
    {w : ((E.part.obj (1 : ℕ)).homSpace a a).Obj}
    (hw : hoCat.homMk f ≫ hoCat.homMk r = hoCat.homMk w) :
    ∃ G : hoCat (((E.part.obj (1 : ℕ)).homSpace a a).homSpace ((E.part.obj (1 : ℕ)).idHom a) w) ⥤ B,
      G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  obtain ⟨adj, i, ⟨ψ⟩⟩ := exists_adjunction_of_isAdjointPair (n := 0)
    (FurtherNotions.EndAlgebra.complete_part E) hr hw
  obtain ⟨G, hG, hlin⟩ := FurtherNotions.EndAlgebra.exists_isPointsComparison E hf adj i ψ
  exact ⟨G, hG.1, hlin⟩

/-- Every arrow of the model has a right adjoint in the model, for the adjunctions of the part. -/
theorem exists_isAdjointPair_incl {x y : (E.model.obj (1 : ℕ)).Obj}
    (l : ((E.model.obj (1 : ℕ)).homSpace x y).Obj) :
    ∃ r : ((E.model.obj (1 : ℕ)).homSpace y x).Obj,
      IsAdjointPair (n := 1) (E.part_complete.2 (1 : ℕ))
        (hoCat.homMk (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) l))
        (hoCat.homMk (objMap (homSpaceMap (E.incl.app (1 : ℕ)) y x) r)) := by
  obtain ⟨r', ⟨adj⟩⟩ := FurtherNotions.EndAlgebra.exists_rightAdjoint E
    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) l)
  obtain ⟨r, hr⟩ := (E.embedding.fullyFaithful y x).1 r'
  exact ⟨r, _, r', rfl, (hoCat.homMk_eq_of_isEquivalentObj hr).symm, ⟨adj⟩⟩

/-- The arrow of the algebra of `Φ` comes from a 1-morphism `k` of the model, from a unit to itself,
whose points are linearly the category `Φ`. -/
theorem IsFusionAlgebra.exists_points (h : E.IsFusionAlgebra Φ α) :
    ∃ (e : (E.model.obj (0 : ℕ)).Obj)
      (k : ((E.model.obj (1 : ℕ)).homSpace (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)
        (objMap (E.model.map (SegalGamma.unitHom (1 : ℕ))) e)).Obj)
      (G : hoCat (((E.part.obj (1 : ℕ)).homSpace _ _).homSpace ((E.part.obj (1 : ℕ)).idHom _)
        (objMap (homSpaceMap (E.incl.app (1 : ℕ)) _ _) k)) ⥤ Φ.carrier),
      SSet.π₀.mk (objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌))
        (objMap (homSpaceArrow _ _ _) k)) = SSet.π₀.mk (cellValue α _ monadArrow) ∧
      G.IsEquivalence ∧ E.PreservesScalarMultiples G := by
  obtain ⟨hΦ, a, hu, hl, hα⟩ := h
  have := hΦ.1
  obtain ⟨e, y, l, hal⟩ := exists_leftAdjoint_model hu
  obtain ⟨r, hr⟩ := exists_isAdjointPair_incl l
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq (E.model_complete.2 (1 : ℕ)).1.isSegalSpace_zeroSlice
    (hoCat.homMk l ≫ hoCat.homMk r)
  let ι := E.incl.app (1 : ℕ)
  have hk' : hoCat.homMk (objMap (homSpaceMap ι _ _) l) ≫
      hoCat.homMk (objMap (homSpaceMap ι _ _) r) = hoCat.homMk (objMap (homSpaceMap ι _ _) k) :=
    (congrArg₂ (· ≫ ·) (hoCat.map_map_homMk ι l).symm (hoCat.map_map_homMk ι r).symm).trans
      (((hoCat.map ι).map_comp _ _).symm.trans ((congrArg (hoCat.map ι).map hk.symm).trans
        (hoCat.map_map_homMk ι k)))
  obtain ⟨G, hG, hlin⟩ := exists_points_of_isEndCategory (isEndCategory_of_isRegularLabel hl hal)
    hr hk'
  refine ⟨e, k, G, ?_, hG, hlin⟩
  have key := π₀_monadArrow_eq (E.part_complete.2 (1 : ℕ)) _ (π₀_cellValue_incl_leftAdjoint hal)
    hr hk'
  have hα' := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := monadShape) (G := C.obj (1 : ℕ))
    (op (CobordismProgram.arrowIndex 2)) monadArrow)) hα
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hα'
  refine Eq.trans ?_ hα'.symm
  have hm := (congrArg (fun z => z.app (op ⦋0⦌)
      ((coherentNat.precomp monadToAdjunction (E.model.obj (1 : ℕ))).app (op ⦋0⦌) a))
      (coherentNat.postcomp_evalAt ((E.incl ≫ E.partι).app (1 : ℕ)) _ monadArrow)).trans
        (congrArg ((((E.incl ≫ E.partι).app (1 : ℕ)).app _).app (op ⦋0⦌))
          (congrArg (fun z => z.app (op ⦋0⦌) a)
            (coherentNat.precomp_evalAt monadToAdjunction _ monadArrow)))
  refine Eq.trans ?_ (congrArg SSet.π₀.mk hm).symm
  let π := (E.partι.app (1 : ℕ)).app (op (CobordismProgram.arrowIndex 2))
  exact ((congrArg (fun c => SSet.π₀.mk (π.app (op ⦋0⦌) c))
    (homSpaceArrow_homSpaceMap ι k)).symm.trans (SSet.mapπ₀_mk π _).symm).trans
      ((congrArg (SSet.mapπ₀ π) key.symm).trans ((SSet.mapπ₀_mk π _).trans
        (congrArg (fun c => SSet.π₀.mk (π.app (op ⦋0⦌) c)) (cellValue_incl a _ _))))

/-- **The arrow of the algebra of a fusion category is that category**, with vector spaces acting
on both sides. -/
theorem IsFusionAlgebra.isArrowValue (h : E.IsFusionAlgebra Φ α)
    {N : FinBimodCat ℂ (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)} (F : N.carrier ⥤ Φ.carrier)
    [F.IsEquivalence] [F.Additive] [F.Linear ℂ] : E.IsArrowValue N (cellValue α _ monadArrow) := by
  obtain ⟨e, k, G, hk, hG, hlin⟩ := h.exists_points
  obtain ⟨M, -, hl, G', hG', hlin'⟩ :=
    FurtherTheory.FusionLoops.HigherFusion.FusEmbedding.exists_linearComparison_modelUnit E e k
  have := Limits.HasFiniteBiproducts.of_hasFiniteProducts (C := Φ.carrier)
  have := Limits.hasBinaryBiproducts_of_finite_biproducts Φ.carrier
  obtain ⟨_, _⟩ := additive_and_linear_inv_comp E hlin hlin'
  have e := isEquivalentObj_one_of_isEquivalence E.pres (F ⋙ G.inv ⋙ G')
  have hT := isCompleteNFoldSegal_firstArrows E.pres.complete
  have hC := isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ))
  refine ⟨objMap (homSpaceArrow _ _ _) k, (isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).2 ?_,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hC _ _).2 hk⟩
  exact ((congrArg SSet.π₀.mk (homSpaceArrow_homSpaceMap
    ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) k)).symm.trans hl).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hT _ _).1 (IsEquivalentObj.map _ e)).symm

end FusEmbedding

end HigherFusion
