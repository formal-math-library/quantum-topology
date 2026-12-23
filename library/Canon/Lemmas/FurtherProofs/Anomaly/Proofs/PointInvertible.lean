import Canon.CobordismProgram.Excision.Proofs.ConstantDuals
import Canon.CobordismProgram.InvertibleTheories.Proofs.Picard.Groupoid
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Uniqueness

/-!
# A framed field theory with an invertible value at the point is invertible

The objects of the maximal Picard subgroupoid of a symmetric monoidal `(∞, n)`-category `C` form
a group-like `Γ`-space. As a constant diagram it has duals, so by the cobordism hypothesis every
invertible object is the value at the point of a framed theory that factors through the Picard
subgroupoid. A framed theory is determined by its value at the point, so it is invertible when
that value is.

## Main results

* `FurtherProofs.isInvertibleTheory_of_isInvertibleObj_evalPoint`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismProgram
open HigherCat.NUpleSimplicialSpace

universe u

noncomputable section

namespace FurtherProofs

section Transfer

variable {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Theories in one path component are invertible together. -/
theorem isInvertibleTheory_congr_of_π₀_mk_eq (hC : IsSymmetricMonoidalComplete C)
    {Z Z' : (symmMonoidalFun A C).Obj}
    (h : SSet.π₀.mk (X := (symmMonoidalFun A C).core) Z = SSet.π₀.mk Z')
    (hZ : symmMonoidalFun.IsInvertibleTheory Z) : symmMonoidalFun.IsInvertibleTheory Z' := by
  have key : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌),
      SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z) =
        SSet.π₀.mk ((symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) Z') := fun k p =>
    (SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h).trans (SSet.mapπ₀_mk _ _))
  exact ⟨fun x => (isInvertibleObj_congr_of_π₀_mk_eq (hC.1.1 _) (key _ x)).1 (hZ.1 x),
    fun j hj hjn f =>
      (isInvertible_cellLine_congr_of_π₀_mk_eq (hC.2 _) j (key _ f)).1 (hZ.2 j hj hjn f)⟩

end Transfer

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The `Γ`-space of the objects of the maximal Picard subgroupoid. -/
abbrev picardObjects (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) : SegalGamma ⥤ SSet.{0} :=
  picardSubgroupoid C ⋙ (evaluation _ _).obj (op (zeroIndex n))

/-- As a constant diagram it maps to the maximal Picard subgroupoid. -/
def picardObjectsMap (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    constantTarget n (picardObjects C) ⟶ picardSubgroupoid C where
  app k := ((picardSubgroupoid C).obj k).constCoreMap
  naturality _ _ φ := NatTrans.ext (funext fun m =>
    (((picardSubgroupoid C).map φ).naturality (toZero m.unop).op).symm)

/-- The objects of the maximal Picard subgroupoid form a special `Γ`-space. -/
theorem isSegalSpecial_picardObjects (hC : IsSymmetricMonoidalComplete C) :
    IsSegalSpecial (picardObjects C) :=
  ⟨fun k => kanComplex_picardSubgroupoid hC k _, fun m =>
    (isSymmetricMonoidalComplete_picardSubgroupoid hC).1.2 m _⟩

/-- All objects of this `Γ`-space are invertible. -/
theorem isInvertibleObj_picardObjects (hC : IsSymmetricMonoidalComplete C)
    (x : ((constantTarget 1 (picardObjects C)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (constantTarget 1 (picardObjects C)) x := by
  have hP := isHigherPicardGroupoid_picardSubgroupoid hC
  have hK := isSymmetricMonoidalComplete_constantTarget (isSegalSpecial_picardObjects hC) 1
  obtain ⟨y, p, e, h₀, h₁, h₂⟩ := hP.2.1 x
  have key : ∀ {a b : ((picardSubgroupoid C).obj (1 : ℕ)).Obj},
      IsEquivalentObj ((picardSubgroupoid C).obj (1 : ℕ)) a b →
        IsEquivalentObj ((constantTarget 1 (picardObjects C)).obj (1 : ℕ)) a b := fun h =>
    (isEquivalentObj_iff_π₀ hK _ _).2 ((isEquivalentObj_iff_π₀ hP.1 _ _).1 h)
  exact ⟨y, p, e, key h₀, key h₁, key h₂⟩

/-- Every invertible object is the value at the point of an invertible framed field theory, up to
a path. -/
theorem exists_isInvertibleTheory_of_isInvertibleObj (hC : IsSymmetricMonoidalComplete C)
    {x : (C.obj (1 : ℕ)).Obj} (h : IsInvertibleObj C x) :
    ∃ Z : (symmMonoidalFun (PBordFrGamma n n) C).Obj, symmMonoidalFun.IsInvertibleTheory Z ∧
      SSet.π₀.mk ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) Z) = SSet.π₀.mk x := by
  have hD := isSegalSpecial_picardObjects hC
  obtain ⟨x', rfl⟩ := mem_range_inclusion_obj hC (k := 1) x fun β => by
    obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [show SegalGamma.segalMorphism 1 0 = 𝟙 _ from
      SegalGamma.hom_ext fun j => by fin_cases j <;> rfl, C.map_id]
    exact h
  obtain ⟨c, hc⟩ := ((cobordism_hypothesis_framed_proved n _
    (isSymmetricMonoidalComplete_constantTarget hD n)).2
      (hasDuals_constantTarget hD (isInvertibleObj_picardObjects hC) n)).2.bijective_mapπ₀.2
        (SSet.π₀.mk x')
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  let W' : (symmMonoidalFun (PBordFrGamma n n) (picardSubgroupoid C)).Obj :=
    (coherentNat.postcomp _ (Functor.uncurry.map (picardObjectsMap C)) :
      (symmMonoidalFun (PBordFrGamma n n) (constantTarget n (picardObjects C))).core ⟶
        (symmMonoidalFun (PBordFrGamma n n) (picardSubgroupoid C)).core).app (op ⦋0⦌) W
  refine ⟨_, Picard.isInvertibleTheory_postcomp_inclusion C W', ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (BraidedDualizability.FFTEngine.postcomp_evalObj (P := PBordFrGamma n n)
      (picardSubgroupoid.inclusion C) (PBordFrGamma.point n)) (op ⦋0⦌)) W'
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (BraidedDualizability.FFTEngine.postcomp_evalObj (P := PBordFrGamma n n)
      (picardObjectsMap C) (PBordFrGamma.point n)) (op ⦋0⦌)) W
  refine (congrArg SSet.π₀.mk (h₁.trans (congrArg
    ((((picardSubgroupoid.inclusion C).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌))
      h₂))).trans ?_
  have h₃ := congrArg (SSet.mapπ₀ (((picardObjectsMap C).app (1 : ℕ)).app (op (zeroIndex n)) ≫
    ((picardSubgroupoid.inclusion C).app (1 : ℕ)).app (op (zeroIndex n))))
      ((SSet.mapπ₀_mk _ _).symm.trans hc)
  refine (SSet.mapπ₀_mk _ _).symm.trans (h₃.trans ((SSet.mapπ₀_mk _ _).trans ?_))
  refine congrArg (fun t => SSet.π₀.mk
    ((((picardSubgroupoid.inclusion C).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) t)) ?_
  have h₄ : toZero (zeroIndex n) = 𝟙 _ :=
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  exact (congrArg (fun t : zeroIndex n ⟶ zeroIndex n =>
      (((picardSubgroupoid C).obj (1 : ℕ)).map t.op).app (op ⦋0⦌) x') h₄).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((picardSubgroupoid C).obj (1 : ℕ)).map_id (op (zeroIndex n))) (op ⦋0⦌)) x')

/-- **A framed field theory with an invertible value at the point is invertible.** -/
theorem isInvertibleTheory_of_isInvertibleObj_evalPoint (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) (Z : (symmMonoidalFun (PBordFrGamma n n) C).Obj)
    (h : IsInvertibleObj C ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) Z)) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  obtain ⟨W, hW, hp⟩ := exists_isInvertibleTheory_of_isInvertibleObj hC h
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 (1 : ℕ)).2.1 (zeroIndex n)
  obtain ⟨e⟩ := BraidedDualizability.FFTEngine.nonempty_edge_of_evalPoint hn hC W Z
    (nonempty_edge_of_π₀_mk_eq _ hp)
  exact isInvertibleTheory_congr_of_π₀_mk_eq hC (SSet.π₀.sound e) hW

end FurtherProofs
