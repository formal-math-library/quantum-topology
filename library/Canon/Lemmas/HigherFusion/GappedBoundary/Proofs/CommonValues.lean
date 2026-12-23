import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.HomBijection
import Canon.HigherFusion.GappedBoundary.Proofs.ValueArrows
import Canon.Lemmas.HigherCat.FullyDualizablePart
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective

/-!
# Categories with a common image under an embedding of `Fus`

An embedding of `Fus` in a 3-category identifies no more than the 3-category of finite tensor
categories does. Two fusion categories have a common image exactly when they are Morita equivalent.
Two bimodule categories have a common image exactly when invertible bimodule categories between
their sources and between their targets carry one to the other.

## Main results

* `FusionFieldTheory.nonempty_composite_iff`: composites of bimodule categories, in a presentation.
* `HigherFusion.FusEmbedding.isObjValue_iff_of_isObjValue`
* `HigherFusion.FusEmbedding.isArrowValue_iff_of_isArrowValue`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

open CobordismLow FusionFieldTheory.Dualizable
open TensorCat.FinBimodCat (Composite regular)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FusionFieldTheory

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {B C D : FinTensorCat.{w, w, w + 1} k}

/-- A bimodule category is a composite of two others exactly when its class is the composite of
theirs. -/
theorem nonempty_composite_iff {M : FinBimodCat k B C} {N : FinBimodCat k C D}
    {Q : FinBimodCat k B D} :
    Nonempty (Composite M N Q) ↔ oneClass P M ≫ oneClass P N = oneClass P Q := by
  refine ⟨fun ⟨c⟩ => (oneClass_comp P c).symm, fun h => ?_⟩
  obtain ⟨Q', ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨e⟩ := (oneClass_eq_iff P).1 ((oneClass_comp P c).trans h)
  exact ⟨c.postcomp e.hom (FinBimodCat.isEquivalence_of_equivalence e)⟩

/-- The classes of two bimodule categories `M` and `N` are isomorphic arrows exactly when there are
invertible bimodule categories `U` between their sources and `V` between their targets with
`U ⊠ N ≃ M ⊠ V`. -/
theorem nonempty_arrowIso_oneClass_iff {B' C' : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k B C} {N : FinBimodCat k B' C'} :
    Nonempty (Arrow.mk (oneClass P M) ≅ Arrow.mk (oneClass P N)) ↔
      ∃ (U : FinBimodCat k B B') (U' : FinBimodCat k B' B) (V : FinBimodCat k C C')
        (V' : FinBimodCat k C' C) (Q : FinBimodCat k B C'),
        (Nonempty (Composite U U' (regular B)) ∧ Nonempty (Composite U' U (regular B'))) ∧
          (Nonempty (Composite V V' (regular C)) ∧ Nonempty (Composite V' V (regular C'))) ∧
            Nonempty (Composite U N Q) ∧ Nonempty (Composite M V Q) := by
  simp only [nonempty_composite_iff P, oneClass_regular]
  constructor
  · rintro ⟨i⟩
    obtain ⟨U, hU⟩ := exists_oneClass_eq P i.hom.left
    obtain ⟨U', hU'⟩ := exists_oneClass_eq P i.inv.left
    obtain ⟨V, hV⟩ := exists_oneClass_eq P i.hom.right
    obtain ⟨V', hV'⟩ := exists_oneClass_eq P i.inv.right
    obtain ⟨Q, hQ⟩ := exists_oneClass_eq P (oneClass P M ≫ oneClass P V)
    refine ⟨U, U', V, V', Q, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hQ.symm⟩
    · rw [hU, hU']
      exact congrArg CommaMorphism.left i.hom_inv_id
    · rw [hU, hU']
      exact congrArg CommaMorphism.left i.inv_hom_id
    · rw [hV, hV']
      exact congrArg CommaMorphism.right i.hom_inv_id
    · rw [hV, hV']
      exact congrArg CommaMorphism.right i.inv_hom_id
    · rw [hQ, hU, hV]
      exact i.hom.w
  · rintro ⟨U, U', V, V', Q, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h, h'⟩
    exact ⟨Arrow.isoMk ⟨oneClass P U, oneClass P U', h₁, h₂⟩ ⟨oneClass P V, oneClass P V', h₃, h₄⟩
      (h.trans h'.symm)⟩

end FusionFieldTheory

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An embedding of `Fus` in the fully dualizable part is bijective on the morphisms of the homotopy
categories. -/
theorem bijective_map_incl (x y : hoCat (E.model.obj (1 : ℕ))) :
    Function.Bijective ((hoCat.map (E.incl.app (1 : ℕ))).map : (x ⟶ y) → _) :=
  have hD := E.isPart.2.1.2.1.2 (1 : ℕ)
  SplitColimits.bijective_hoCat_map_map (E.model_complete.2 (1 : ℕ)).1 hD.1
    (fun K => hD.2.1 K.unop) _ (E.fullyFaithful x.as y.as)

instance : (hoCat.map (E.incl.app (1 : ℕ))).Full :=
  ⟨fun {x y} => (E.bijective_map_incl x y).2⟩

instance : (hoCat.map (E.incl.app (1 : ℕ))).Faithful :=
  ⟨fun {x y} => @(E.bijective_map_incl x y).1⟩

/-- Objects of the model of `Fus` with images in one path component lie in one path component. -/
theorem π₀_mk_eq_of_toAmbient {x y : (E.model.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk (objMap (E.embedding.toAmbient.app (1 : ℕ)) x) =
      SSet.π₀.mk (objMap (E.embedding.toAmbient.app (1 : ℕ)) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨i⟩ := nonempty_hoCat_iso_of_π₀_mk_eq (E.isPart.2.1.π₀_mk_eq E.isPart.1 h)
  have hM := E.model_complete.2 (1 : ℕ)
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal hM _ _).1
    (isEquivalentObj_of_hoCat_iso hM ((hoCat.map (E.incl.app (1 : ℕ))).preimageIso i))

/-- 1-morphisms of the model of `Fus` with images in one path component lie in one path
component. -/
theorem π₀_mk_arrow_eq_of_toAmbient {a b : ((E.model.obj (1 : ℕ)).curry _⦋1⦌).Obj}
    (h : SSet.π₀.mk (objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌)) a) =
      SSet.π₀.mk (objMap ((curryMap (E.embedding.toAmbient.app (1 : ℕ))).app (op ⦋1⦌)) b)) :
    SSet.π₀.mk a = SSet.π₀.mk b := by
  obtain ⟨x, y, f, rfl⟩ := exists_homSpaceArrow_eq (E.model.obj (1 : ℕ)) a
  obtain ⟨x', y', g, rfl⟩ := exists_homSpaceArrow_eq (E.model.obj (1 : ℕ)) b
  have hm {u v : (E.model.obj (1 : ℕ)).Obj} (g : ((E.model.obj (1 : ℕ)).homSpace u v).Obj) :
      objMap ((curryMap (E.incl.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ u v) g) =
        objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (E.incl.app (1 : ℕ)) u v) g) :=
    (congrArg (fun t => t.app (op ⦋0⦌) g)
      (homSpaceMap_app_comp_fst (E.incl.app (1 : ℕ)) u v (op (zeroIndex 2)))).symm
  have h' := E.isPart.2.1.π₀_mk_eq E.isPart.1 h
  let F := hoCat.map (E.incl.app (1 : ℕ))
  have hF {u v : (E.model.obj (1 : ℕ)).Obj} (g : ((E.model.obj (1 : ℕ)).homSpace u v).Obj) :
      Arrow.mk (F.map (hoCat.homMk g)) = Arrow.mk (hoCat.homMk _) :=
    congrArg Arrow.mk (hoCat.map_map_homMk (E.incl.app (1 : ℕ)) g)
  obtain ⟨j⟩ := nonempty_arrowIso_of_π₀_mk_eq
    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f)
    (objMap (homSpaceMap (E.incl.app (1 : ℕ)) x' y') g)
    ((congrArg SSet.π₀.mk (hm f)).symm.trans (h'.trans (congrArg SSet.π₀.mk (hm g))))
  let i := eqToIso (hF f) ≪≫ j ≪≫ eqToIso (hF g).symm
  have hM := E.model_complete.2 (1 : ℕ)
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_firstArrows hM) _ _).1
    ((isEquivalentObj_homSpaceArrow_iff hM f g).2 ⟨Arrow.isoMk
      (F.preimageIso (Arrow.leftFunc.mapIso i)) (F.preimageIso (Arrow.rightFunc.mapIso i))
        (F.map_injective ?_)⟩)
  refine (F.map_comp _ _).trans (Eq.trans ?_ (F.map_comp _ _).symm)
  exact (congrArg (· ≫ F.map (hoCat.homMk g)) (F.map_preimage _)).trans
    (i.hom.w.trans (congrArg (F.map (hoCat.homMk f) ≫ ·) (F.map_preimage _)).symm)

variable {Φ Ψ Φ' Ψ' : FinTensorCat.{0, 0, 1} ℂ}

/-- **Fusion categories with a common image are Morita equivalent**: an image of `Φ` is also one of
`Ψ` exactly when two bimodule categories between `Φ` and `Ψ` compose to the regular ones. -/
theorem isObjValue_iff_of_isObjValue {x : (C.obj (1 : ℕ)).Obj} (h : E.IsObjValue Φ x) :
    E.IsObjValue Ψ x ↔ ∃ (M : FinBimodCat ℂ Φ Ψ) (N : FinBimodCat ℂ Ψ Φ),
      Nonempty (Composite M N (regular Φ)) ∧ Nonempty (Composite N M (regular Ψ)) := by
  rw [← E.pres.obj_equiv_iff]
  have hT := isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete
  have hC := isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ))
  obtain ⟨y, hy, hx⟩ := h
  refine ⟨fun ⟨z, hz, hx'⟩ => (hT _ _).2 ?_, fun e =>
    ⟨y, (hT _ _).2 (((hT _ _).1 hy).trans ((hT _ _).1 e)), hx⟩⟩
  exact ((hT _ _).1 hy).symm.trans ((congrArg (SSet.mapπ₀
    (((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)).app (op (zeroIndex 3))))
      (E.π₀_mk_eq_of_toAmbient (((hC _ _).1 hx).trans ((hC _ _).1 hx').symm))).trans
        ((hT _ _).1 hz))

/-- **Bimodule categories with a common image are Morita equivalent**: an image of `M` is also one
of `N` exactly when there are invertible bimodule categories `U` between their sources and `V`
between their targets with `U ⊠ N ≃ M ⊠ V`. -/
theorem isArrowValue_iff_of_isArrowValue {M : FinBimodCat ℂ Φ Ψ} {N : FinBimodCat ℂ Φ' Ψ'}
    {f : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : E.IsArrowValue M f) :
    E.IsArrowValue N f ↔ ∃ (U : FinBimodCat ℂ Φ Φ') (U' : FinBimodCat ℂ Φ' Φ)
      (V : FinBimodCat ℂ Ψ Ψ') (V' : FinBimodCat ℂ Ψ' Ψ) (Q : FinBimodCat ℂ Φ Ψ'),
      (Nonempty (Composite U U' (regular Φ)) ∧ Nonempty (Composite U' U (regular Φ'))) ∧
        (Nonempty (Composite V V' (regular Ψ)) ∧ Nonempty (Composite V' V (regular Ψ'))) ∧
          Nonempty (Composite U N Q) ∧ Nonempty (Composite M V Q) := by
  rw [← FusionFieldTheory.nonempty_arrowIso_oneClass_iff E.pres]
  have hT := isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows E.pres.complete)
  have hC := isEquivalentObj_iff_of_isCompleteNFoldSegal
    (isCompleteNFoldSegal_firstArrows (E.isPart.1.2 (1 : ℕ)))
  refine Iff.trans ?_ (isEquivalentObj_homSpaceArrow_iff E.pres.complete _ _)
  obtain ⟨y, hy, hx⟩ := h
  refine ⟨fun ⟨z, hz, hx'⟩ => (hT _ _).2 ?_, fun e =>
    ⟨y, (hT _ _).2 (((hT _ _).1 hy).trans ((hT _ _).1 e)), hx⟩⟩
  exact ((hT _ _).1 hy).symm.trans ((congrArg (SSet.mapπ₀ ((curryMap
    ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ))).app (op ⦋1⦌) |>.app (op (zeroIndex 2))))
      (E.π₀_mk_arrow_eq_of_toAmbient (((hC _ _).1 hx).trans ((hC _ _).1 hx').symm))).trans
        ((hT _ _).1 hz))

end HigherFusion.FusEmbedding
