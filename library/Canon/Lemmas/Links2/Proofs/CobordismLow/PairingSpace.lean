/-
The space of pairings as the space of maps out of the diagram of a pairing.
-/
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Natural
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PairingSquare
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.Links2.Proofs.CobordismLow.PairingMap

/-!
# The space of pairings as a space of maps

The proofs describe the pairings of a diagram `G` by maps from a diagram `dualBase`, made of a pair
of objects, a point of the unit and an arrow from the tensor product of the pair to the unit.  For
an injectively fibrant diagram `G`, this gives the homotopy pullback that is the official space of
pairings.

## Main definitions

* `Published2.Links.CobordismLow.toPairingSpace G`: the official pairing of a map from `dualBase`.

## Main results

* `Published2.Links.CobordismLow.isWeakEquivalence_toPairingSpace`
* `Published2.Links.CobordismLow.pairingClass_toPairingSpace`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionOne Published2.NondegeneratePairing

namespace Published2.Links.CobordismLow

variable (G : Diagram)

/-- The map that takes a pairing to its pair of objects and its point over `⟨0⟩`. -/
noncomputable def pairObjects : Canon.mapSpace dualBase G ⟶
    G.obj (Index.mk 2 0) ⊗ G.obj (Index.mk 0 0) :=
  lift (Canon.mapSpace.precomp dualBase.points G ≫ (Canon.mapSpace.evalCorep _ G).hom)
    (Canon.mapSpace.precomp dualBase.unit G ≫ (Canon.mapSpace.evalCorep _ G).hom)

/-- The pairings are the pullback of the arrows along the tensor products of the pairs of objects
and the units. -/
theorem isPullback_arrowsMap :
    IsPullback (arrowsMap G) (pairObjects G) (edgeEnds G)
      (G.map foldTwo ≫ G.map (objectsLevel 1) ⊗ₘ G.map unitArrow ≫ G.map (objectsLevel 1)) := by
  refine (isPullback_pairingSquare G).of_iso (Iso.refl _) (Iso.refl _)
    (asIso (G.map (objectsLevel 2)) ⊗ᵢ asIso (G.map (objectsLevel 0))).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.id_comp, Iso.comp_inv_eq]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [objectsMap, lift_fst, pairObjects, tensorIso_hom, asIso_hom, lift_map]
      exact (Category.assoc _ _ _).symm
    · simp only [objectsMap, lift_snd, pairObjects, tensorIso_hom, asIso_hom, lift_map]
      exact (Category.assoc _ _ _).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
    rw [tensorIso_hom, asIso_hom, asIso_hom, tensorHom_comp_tensorHom, ← G.map_comp, ← G.map_comp,
      ← G.map_comp, ← G.map_comp, ← objectsLevel_comp_labelLevel, ← objectsLevel_comp_labelLevel]
    rfl

/-- The pairings are the strict pullback of the maps whose homotopy pullback is the official space
of pairings. -/
theorem isPullback_pairingSpace :
    IsPullback (arrowsMap G) (pairObjects G)
      ((ArrowEnds.endpoints ((levelsOf G).obj (1 : ℕ))).app (op (zeroIndex 0)))
      (((levelsOf G).map (SegalGamma.ofFun ![1, 1])).app (op (zeroIndex 1)) ≫
        ((levelsOf G).obj (1 : ℕ)).map (toZero _).op ⊗ₘ
      ((levelsOf G).map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1)) ≫
        ((levelsOf G).obj (1 : ℕ)).map (toZero _).op) := by
  have h := isPullback_arrowsMap G
  rw [show unitArrow = (SegalGamma.unitHom (1 : ℕ), 𝟙 _) from
    Prod.ext (SegalGamma.hom_zero_ext _ _) rfl] at h
  exact h

/-- The map from the maps out of `dualBase` to the official space of pairings. -/
noncomputable def toPairingSpace :
    Canon.mapSpace dualBase G ⟶ pairingSpace (levelsOf G) :=
  hoPullback.lift (isPullback_pairingSpace G).w

/-- For an injectively fibrant diagram the maps out of `dualBase` form the official space of
pairings. -/
theorem isWeakEquivalence_toPairingSpace (hG : Canon.IsInjectivelyFibrant G) :
    IsWeakEquivalence (toPairingSpace G) :=
  @isWeakEquivalence_hoPullback_lift_of_fibration_fst _ _ _ _ _ _ _ _ (fibration_edgeEnds hG)
    (isPullback_pairingSpace G)

section

universe u

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {z : Δ[0] ⟶ Z}

/-- A point of a strict pullback, seen in the homotopy fibre, is its first coordinate with the
constant path. -/
theorem toFibre_lift (w : a ≫ f = b ≫ g) (p : W _⦋0⦌)
    (h : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) ((hoPullback.lift w).app _ p)) = z)
    (h' : SSet.const (a.app (op ⦋0⦌) p) ≫ f = 𝟙 Δ[0] ≫ z) :
    hoPullback.toFibre ((hoPullback.lift w).app _ p) h =
      SSet.yonedaEquiv (hoPullback.lift (a := SSet.const (a.app (op ⦋0⦌) p)) (b := 𝟙 Δ[0]) h') := by
  refine congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_)
  · rw [hoPullback.mk_fst, hoPullback.lift_fst, ← NatTrans.comp_app_apply, hoPullback.lift_fst]
  · rw [hoPullback.mk_snd, hoPullback.lift_snd]
  · rw [hoPullback.mk_path, hoPullback.lift_path, ← NatTrans.comp_app_apply, hoPullback.lift_path,
      SSet.const_comp, NatTrans.comp_app_apply]

end

variable {G}

/-- The pair of objects and the point over `⟨0⟩` of the official pairing. -/
theorem snd_toPairingSpace (p : (Canon.mapSpace dualBase G) _⦋0⦌) :
    (hoPullback.snd _ _).app (op ⦋0⦌) ((toPairingSpace G).app (op ⦋0⦌) p) =
      (pairingPoints p, pairingUnit p) :=
  congrArg (fun k => k.app (op ⦋0⦌) p) (hoPullback.lift_snd (isPullback_pairingSpace G).w)

/-- The pair of objects of the official pairing. -/
theorem pairOf_toPairingSpace (p : (Canon.mapSpace dualBase G) _⦋0⦌) :
    pairOf ((toPairingSpace G).app (op ⦋0⦌) p) = pairingPoints p :=
  congrArg Prod.fst (snd_toPairingSpace p)

/-- The point over `⟨0⟩` of the official pairing. -/
theorem pointOf_toPairingSpace (p : (Canon.mapSpace dualBase G) _⦋0⦌) :
    pointOf ((toPairingSpace G).app (op ⦋0⦌) p) = pairingUnit p :=
  congrArg Prod.snd (snd_toPairingSpace p)

/-- The arrow of the official pairing in the homotopy category is that of the map out of
`dualBase`. -/
theorem pairingClass_toPairingSpace (p : (Canon.mapSpace dualBase G) _⦋0⦌) :
    pairingClass ((toPairingSpace G).app (op ⦋0⦌) p) =
      (hoCat.map ((levelsOf G).map (SegalGamma.ofFun ![1, 1]))).map
          (eqToHom (congrArg hoCat.mk (pairOf_toPairingSpace p))) ≫
        pairingHom p ≫ eqToHom (congrArg hoCat.mk (by
          rw [pointOf_toPairingSpace, show SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun ![] from
            SegalGamma.hom_zero_ext _ _])) := by
  have hx : objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1]))
      (pairOf ((toPairingSpace G).app (op ⦋0⦌) p)) =
        objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![1, 1])) (pairingPoints p) := by
    rw [pairOf_toPairingSpace]
  have hy : objMap ((levelsOf G).map (SegalGamma.unitHom (1 : ℕ)))
      (pointOf ((toPairingSpace G).app (op ⦋0⦌) p)) =
        objMap ((levelsOf G).map (SegalGamma.ofFun (m' := 1) ![])) (pairingUnit p) := by
    rw [pointOf_toPairingSpace, show SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun ![] from
            SegalGamma.hom_zero_ext _ _]
  have hs := (vertex_levelEdge (pairingArrow p) 1 0 rfl).trans
    (congrArg _ ((map_endArrow_one_pairingArrow p).trans hx.symm))
  have ht := (vertex_levelEdge (pairingArrow p) 0 1 rfl).trans
    (congrArg _ ((map_endArrow_zero_pairingArrow p).trans hy.symm))
  rw [eqToHom_map]
  refine Eq.trans (congrArg hoCat.homMk (toFibre_lift _ p rfl ?_))
    (homOfEdge_eq_eqToHom_comp_of_eq (X := (levelsOf G).obj (1 : ℕ)) rfl hx hy.symm _ _ hs ht)
  refine (SSet.const_comp _ _).trans (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact congrArg SSet.const hs
  · exact congrArg SSet.const ht

end Published2.Links.CobordismLow
