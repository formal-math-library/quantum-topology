import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherCat.HomSpace
import Canon.HigherCat.Pointed
import Canon.Lemmas.HigherCat.CoherentStrictFamily
import Canon.Lemmas.HigherCat.HomotopyFibreMap

/-!
# Invariance of the spaces of endomorphisms

The space of `k`-endomorphisms of an object, together with the `k`-morphisms under them, depends
only on the weak homotopy type of the n-uple simplicial space and on the component of the object.

## Main definitions and results

* `HigherCat.constantFamily P C`: the degenerate images of the objects.
* `HigherCat.exists_kEnd_map`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- The degenerate images of the points of the level of objects, one for each element of a diagram
of sets. -/
def constantFamily (P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u) (C : NUpleSimplicialSpace.{u} N) :
    NaturalFamily P (C.obj (op (zeroIndex N))) C where
  map {d} _ := C.map (toZero d.unop).op
  map_map {d d'} a _ := by
    rw [← C.map_comp]
    exact congrArg (fun t : d'.unop ⟶ zeroIndex N => C.map t.op)
      (funext fun _ => Subsingleton.elim _ _)

/-- At an object the family is the constant map. -/
theorem toCoherentNat_constantFamily (P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) :
    (constantFamily P C).toCoherentNat.app (op ⦋0⦌) x =
      coherentNat.ofNatTrans (NUpleSimplicialSpace.constAt (P ⋙ discrete) x) :=
  (constantFamily P C).toCoherentNat_app_zero x _ fun d _ =>
    (((C.obj d).map_id_apply _ _).symm.trans (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (C.obj d).map g.op
      ((C.map (toZero d.unop).op).app (op ⦋0⦌) x)) (Subsingleton.elim _ _)))

variable {C D : NUpleSimplicialSpace.{u} N}

/-- The constant maps are natural in the n-uple simplicial space. -/
theorem constantFamily_postcomp (P : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u) (φ : C ⟶ D) :
    (constantFamily P C).toCoherentNat ≫ coherentNat.postcomp _ φ =
      φ.app (op (zeroIndex N)) ≫ (constantFamily P D).toCoherentNat := by
  rw [NaturalFamily.toCoherentNat_postcomp, NaturalFamily.comp_toCoherentNat]
  exact congrArg NaturalFamily.toCoherentNat (NaturalFamily.ext fun _ => φ.naturality _)

/-- **Invariance of the endomorphisms**: a levelwise weak equivalence gives a weak equivalence from
the `k`-endomorphisms of an object to those of any object in the component of its image, compatible
with the `k`-morphisms under them. -/
theorem exists_kEnd_map (hC : ∀ d, SSet.KanComplex (C.obj d)) (hD : ∀ d, SSet.KanComplex (D.obj d))
    {φ : C ⟶ D} (hφ : ∀ d, IsWeakEquivalence (φ.app d)) (k : ℕ) {x : C.Obj} {y : D.Obj}
    (h : SSet.π₀.mk (NUpleSimplicialSpace.objMap φ x) = SSet.π₀.mk y) :
    ∃ e : kEnd k C x ⟶ kEnd k D y, IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ kEnd.toCell k D y) =
        HomotopyClass.mk (kEnd.toCell k C x ≫ φ.app (op (cellIndex N k))) := by
  have := Bridge.kanComplex_coherentNat (representable.{u} (cellIndex N k)) hC
  have := Bridge.kanComplex_coherentNat (representable.{u} (cellIndex N k)) hD
  have := Bridge.kanComplex_coherentNat (representableBoundary.{u} (cellIndex N k)) hC
  have := Bridge.kanComplex_coherentNat (representableBoundary.{u} (cellIndex N k)) hD
  obtain ⟨e, he, hf⟩ := exists_hoPullback_map
    (Bridge.isWeakEquivalence_postcomp (representable.{u} (cellIndex N k)) hφ hC hD)
    (Bridge.isWeakEquivalence_postcomp (representableBoundary.{u} (cellIndex N k)) hφ hC hD)
    (coherentNat.precomp_postcomp (representableBoundaryι.{u} (cellIndex N k)) φ).symm
    (y := SSet.const (coherentNat.ofNatTrans ((representableBoundary.{u} _).constAt x)))
    (y' := SSet.const (coherentNat.ofNatTrans ((representableBoundary.{u} _).constAt y))) (by
      have hP := toCoherentNat_constantFamily
        (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor (C := C) x
      have hQ := toCoherentNat_constantFamily
        (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor (C := D) y
      have hn := constantFamily_postcomp
        (representableBoundaryPresheaf.{u} (cellIndex N k)).toFunctor φ
      rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      refine (congrArg SSet.π₀.mk ((congrArg _ hP.symm).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app hn (op ⦋0⦌)) x))).trans ((congrArg (SSet.mapπ₀ _) h).trans
          (congrArg SSet.π₀.mk hQ)))
  let v := coherentNat.evalAt (F := representable.{u} (cellIndex N k)) (G := D)
    (op (cellIndex N k)) (ULift.up (𝟙 (cellIndex N k)))
  refine ⟨e, he, (HomotopyClass.mk_comp_congr_left hf v).trans (congrArg HomotopyClass.mk ?_)⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (coherentNat.postcomp_evalAt φ _ _)).trans
    (Category.assoc _ _ _).symm)

end HigherCat
