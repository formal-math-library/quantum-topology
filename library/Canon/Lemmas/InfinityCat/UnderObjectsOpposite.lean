import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.OppositeTransformations
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.UnderObjectsCorrespondence

/-!
# Objects under a vertex as the opposite of a slice

The objects under a vertex `x` are, turned round, the objects of the opposite over `x`.  This
identification carries the map of slices induced by a map `F` to composition with `F`.

## Main results

* `InfinityCat.altSliceOver.exists_map`: the map of slices over vertices induced by a map.
* `InfinityCat.isIso_oppositeToUnder`, `InfinityCat.opFunctor_map_comp_oppositeToUnder`: the
  identification and its naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {M B W W' : SSet.{u}}

/-- The start of a family turned round is its end, turned round. -/
theorem ι₀_flipCylinder_eq (h : M ⊗ Δ[1] ⟶ B) :
    ι₀ ≫ flipCylinder h = opFunctor.map (ι₁ ≫ h) := by
  ext m x
  refine congrArg opObjEquiv.symm (congrArg (h.app m) (Prod.ext rfl ?_))
  exact SSet.stdSimplex.ext _ _ fun j => rfl

/-- Turning round commutes with composition. -/
theorem flipCylinder_comp (h : M ⊗ Δ[1] ⟶ B) {B' : SSet.{u}} (F : B ⟶ B') :
    flipCylinder (h ≫ F) = flipCylinder h ≫ opFunctor.map F := rfl

/-- Turning round commutes with restriction. -/
theorem flipCylinder_whiskerRight {M' : SSet.{u}} (f : M' ⟶ M) (h : M ⊗ Δ[1] ⟶ B) :
    flipCylinder ((f ▷ Δ[1]) ≫ h) = (opFunctor.map f ▷ Δ[1]) ≫ flipCylinder h := rfl

/-- Turning back commutes with composition. -/
theorem unflipCylinder_comp (g : M.op ⊗ Δ[1] ⟶ B.op) {B' : SSet.{u}} (F : B ⟶ B') :
    unflipCylinder (g ≫ opFunctor.map F) = unflipCylinder g ≫ F := rfl

/-- Turning back commutes with restriction. -/
theorem unflipCylinder_whiskerRight {M' : SSet.{u}} (f : M' ⟶ M) (g : M.op ⊗ Δ[1] ⟶ B.op) :
    unflipCylinder ((opFunctor.map f ▷ Δ[1]) ≫ g) = (f ▷ Δ[1]) ≫ unflipCylinder g := rfl

/-- Turning round twice a family on the opposite of the opposite. -/
theorem unflipCylinder_iso_flipCylinder (h : M ⊗ Δ[1] ⟶ B) :
    unflipCylinder ((opFunctorCompOpFunctorIso.hom.app M.op ▷ Δ[1]) ≫ flipCylinder h) =
      (opFunctorCompOpFunctorIso.hom.app M ▷ Δ[1]) ≫ h := by
  rw [show opFunctorCompOpFunctorIso.hom.app M.op =
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app M) from rfl,
    ← flipCylinder_whiskerRight, unflipCylinder_flipCylinder]

namespace altSliceOver

variable {x : W _⦋0⦌}

/-- The map to the slice over a vertex given by a cocone at it. -/
def ofCocone (c : M ⊗ Δ[1] ⟶ W) (hc : ι₁ ≫ c = SSet.const x) :
    M ⟶ altSliceOver (yonedaEquiv.symm x) :=
  lift ((fst M Δ[0] ▷ Δ[1]) ≫ c) (ι₀ ≫ c) (ι₀_comp_assoc _ _)
    (by rw [ι₁_comp_assoc, hc, comp_const, SSet.yonedaEquiv_symm_zero, comp_const])

/-- The cocone of the map given by a cocone. -/
theorem ofCocone_cocone (c : M ⊗ Δ[1] ⟶ W) (hc : ι₁ ≫ c = SSet.const x) :
    (ofCocone c hc ▷ Δ[1]) ≫ cocone x = c := by
  have h := whiskerRight_comp_cocone (ofCocone c hc)
  rw [ofCocone, lift_eval] at h
  rw [ofCocone]
  let r : M ⟶ M ⊗ Δ[0] := CartesianMonoidalCategory.lift (𝟙 M) (SSet.stdSimplex.isTerminalObj₀.from M)
  have hr : r ≫ fst M Δ[0] = 𝟙 M := lift_fst _ _
  have h' := congrArg ((r ▷ Δ[1]) ≫ ·) h
  simp only [← comp_whiskerRight_assoc, hr, MonoidalCategory.id_whiskerRight,
    Category.id_comp] at h'
  exact h'

/-- A map induces a map of slices over vertices that takes the vertex of an edge to that of its
image. -/
theorem exists_map (F : W ⟶ W') {x' : W' _⦋0⦌} (hx : F.app _ x = x') :
    ∃ G : altSliceOver (yonedaEquiv.symm x) ⟶ altSliceOver (yonedaEquiv.symm x'),
      (G ▷ Δ[1]) ≫ cocone x' = cocone x ≫ F ∧
      G ≫ forget (yonedaEquiv.symm x') = forget (yonedaEquiv.symm x) ≫ F ∧
      ∀ (ε : W _⦋1⦌) (hε : W.δ 0 ε = x),
        G.app _ (coneVertex x ε hε) = coneVertex x' (F.app _ ε)
          (by rw [← hx, ← hε]; exact (NatTrans.naturality_apply F _ ε).symm) := by
  let G := ofCocone (x := x') (cocone x ≫ F) (by rw [← Category.assoc, ι₁_cocone, const_comp, hx])
  have hG : (G ▷ Δ[1]) ≫ cocone x' = cocone x ≫ F := ofCocone_cocone _ _
  refine ⟨G, hG, ?_, fun ε hε => ?_⟩
  · have h := congrArg (ι₀ ≫ ·) hG
    simp only [ι₀_comp_assoc, ι₀_cocone] at h
    rw [h, ← Category.assoc, ι₀_cocone]
  · obtain ⟨h, hv⟩ := exists_eq_coneVertex x' (G.app _ (coneVertex x ε hε))
    rw [hv]
    refine coneVertex_congr ?_ _ _
    have e := congrArg (fun φ => φ.app (op ⦋1⦌)
      ((((altSliceOver (yonedaEquiv.symm x)).σ 0 (coneVertex x ε hε)),
        yonedaEquiv (𝟙 Δ[1])) : (altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1]) _⦋1⦌)) hG
    refine Eq.trans (Eq.trans ?_ e) (congrArg (F.app _) (cocone_app_coneVertex x ε hε))
    exact congrArg (fun z => (cocone x').app (op ⦋1⦌) (z, yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
      (NatTrans.naturality_apply G (SimplexCategory.σ 0).op _).symm

end altSliceOver

variable {S : SSet.{u}} (x : S _⦋0⦌)

/-- The cocone of the slice of the opposite over `x`, on the slice turned round twice. -/
def oppositeCocone :
    (altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : S.op _⦋0⦌))).op.op ⊗ Δ[1] ⟶ S.op :=
  (opFunctorCompOpFunctorIso.hom.app
      (altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : S.op _⦋0⦌))) ▷ Δ[1]) ≫
    altSliceOver.cocone (opObjEquiv.symm x : S.op _⦋0⦌)

/-- The slice of the opposite over `x`, turned round, maps to the objects under `x`. -/
def oppositeToUnder :
    (altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : S.op _⦋0⦌))).op ⟶
      underObjects (𝟙 S) x :=
  underObjects.mk (ι₁ ≫ unflipCylinder (oppositeCocone x)) (unflipCylinder (oppositeCocone x))
    (ι₀_unflipCylinder (by rw [oppositeCocone, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]))
    (Category.comp_id _).symm

/-- The family of arrows of the identification. -/
theorem homotopy_oppositeToUnder :
    underObjects.homotopy (oppositeToUnder x) = unflipCylinder (oppositeCocone x) :=
  underObjects.homotopy_mk _ _ _ _

/-- A map to the objects under a vertex is determined by its family of arrows. -/
theorem underObjects.hom_ext_homotopy {c : S _⦋0⦌} {f f' : M ⟶ underObjects (𝟙 S) c}
    (h : underObjects.homotopy f = underObjects.homotopy f') : f = f' := by
  refine underObjects.hom_ext ?_ h
  rw [← Category.comp_id (f ≫ _), ← (underObjects.homotopy_ends f).2, h,
    (underObjects.homotopy_ends f').2, Category.comp_id]

/-- The identification is an isomorphism. -/
theorem isIso_oppositeToUnder : IsIso (oppositeToUnder x) := by
  let O := altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : S.op _⦋0⦌))
  let U := underObjects (𝟙 S) x
  let θ : U.op ⟶ O := altSliceOver.ofCocone
    (flipCylinder (underObjects.homotopy (𝟙 U)))
    (ι₁_flipCylinder (underObjects.homotopy_ends (𝟙 U)).1)
  let j := opFunctorCompOpFunctorIso.inv.app U
  refine ⟨j ≫ opFunctor.map θ, ?_, ?_⟩
  · have hθ : opFunctor.map (oppositeToUnder x) ≫ θ = opFunctorCompOpFunctorIso.hom.app O := by
      refine altSliceOver.hom_ext_cocone ?_
      rw [comp_whiskerRight_assoc, altSliceOver.ofCocone_cocone, ← flipCylinder_whiskerRight,
        ← underObjects.homotopy_comp, Category.comp_id, homotopy_oppositeToUnder,
        flipCylinder_unflipCylinder, oppositeCocone]
    have e : opFunctorCompOpFunctorIso.inv.app O.op ≫
        opFunctor.map (opFunctorCompOpFunctorIso.hom.app O) = 𝟙 _ := rfl
    rw [← hθ, CategoryTheory.Functor.map_comp] at e
    exact e
  · have hj : opFunctor.map θ ≫ oppositeToUnder x = opFunctorCompOpFunctorIso.hom.app U := by
      refine underObjects.hom_ext_homotopy ?_
      rw [underObjects.homotopy_comp, homotopy_oppositeToUnder, ← unflipCylinder_whiskerRight,
        oppositeCocone, ← comp_whiskerRight_assoc]
      have : opFunctor.map (opFunctor.map θ) ≫ opFunctorCompOpFunctorIso.hom.app O =
          opFunctorCompOpFunctorIso.hom.app U.op ≫ θ :=
        opFunctorCompOpFunctorIso.hom.naturality θ
      rw [this, comp_whiskerRight_assoc, altSliceOver.ofCocone_cocone]
      refine (unflipCylinder_iso_flipCylinder _).trans ?_
      exact (underObjects.homotopy_comp _ _).symm.trans
        (congrArg underObjects.homotopy (Category.comp_id _))
    rw [Category.assoc, hj, Iso.inv_hom_id_app]
    rfl

/-- The identification turns the map of slices induced by `F` into composition with `F`. -/
theorem opFunctor_map_comp_oppositeToUnder {T : SSet.{u}} (F : S ⟶ T) {y : T _⦋0⦌}
    (hy : F.app _ x = y)
    (G : altSliceOver (yonedaEquiv.symm (opObjEquiv.symm x : S.op _⦋0⦌)) ⟶
      altSliceOver (yonedaEquiv.symm (opObjEquiv.symm y : T.op _⦋0⦌)))
    (hG : (G ▷ Δ[1]) ≫ altSliceOver.cocone _ = altSliceOver.cocone _ ≫ opFunctor.map F) :
    opFunctor.map G ≫ oppositeToUnder y =
      oppositeToUnder x ≫ underObjects.postcompTo F hy := by
  refine underObjects.hom_ext_homotopy ?_
  rw [underObjects.homotopy_comp, homotopy_oppositeToUnder, underObjects.homotopy_comp_postcompTo,
    homotopy_oppositeToUnder, ← unflipCylinder_whiskerRight, oppositeCocone,
    ← comp_whiskerRight_assoc,
    show opFunctor.map (opFunctor.map G) ≫ opFunctorCompOpFunctorIso.hom.app _ =
      opFunctorCompOpFunctorIso.hom.app _ ≫ G from opFunctorCompOpFunctorIso.hom.naturality G,
    ]
  refine (congrArg unflipCylinder
    ((comp_whiskerRight_assoc _ _ _ _).trans (congrArg (_ ≫ ·) hG))).trans ?_
  exact (congrArg unflipCylinder (Category.assoc _ _ _).symm).trans (unflipCylinder_comp _ _)

end InfinityCat
