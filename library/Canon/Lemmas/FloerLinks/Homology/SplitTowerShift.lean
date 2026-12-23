/-
The components of a shifted split tower.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ShiftClass
import Canon.Lemmas.FloerLinks.Homology.SplitTowerMaps

/-!
# The components of a shifted split tower

Shifting a split tower by `n` shifts its components, through the commutation of shifts, up to the
sign `(-1) ^ n`.

## Main results

* `FloerLinks.SplitTower.map_shift_component`
-/

universe w v u

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace FloerLinks.SplitTower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] {ι : Type}
  [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)

/-- A shifted map of complexes, carried through the commutation of shifts. -/
theorem shift_map_commShift {A A' : CochainComplex C ℤ} (g : A ⟶ A') (n : ℤ) :
    (Q.commShiftIso n).inv.app A ≫ Q.map (g⟦n⟧' ) =
      (Q.map g)⟦n⟧' ≫ (Q.commShiftIso n).inv.app A' :=
  ((Q.commShiftIso n).inv.naturality g).symm

/-- A multiple inside a composite. -/
theorem comp_units_smul_comp {D : Type*} [Category* D] [Preadditive D] 
    {A₀ A₁ B₁ B₂ B₃ A₂ A₃ A₄ : D} (k : ℤˣ) (a : A₀ ⟶ A₁) (c₁ : A₁ ⟶ B₁) (c₂ : B₁ ⟶ B₂)
    (c₃ : B₂ ⟶ B₃) (c₄ : B₃ ⟶ A₂) (p : A₂ ⟶ A₃) (q : A₃ ⟶ A₄) :
    a ≫ ((k • (c₁ ≫ c₂ ≫ c₃ ≫ c₄)) ≫ p) ≫ q =
      (k : ℤ) • (a ≫ c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ p ≫ q) := by
  simp [Units.smul_def]

/-- **The components of a shifted tower.** -/
theorem map_shift_component (n : ℤ)
    (hG : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact →
      (S.map (shiftFunctor (CochainComplex C ℤ) n)).ShortExact) (x y : ι) :
    (T.map (shiftFunctor (CochainComplex C ℤ) n) hG).component x y =
      (n.negOnePow : ℤ) • ((Q.commShiftIso n).hom.app (T.piece x) ≫ (T.component x y)⟦n⟧' ≫
        (shiftFunctorComm (DerivedCategory C) (1 : ℤ) n).hom.app (Q.obj (T.piece y)) ≫
          ((Q.commShiftIso n).inv.app (T.piece y))⟦(1 : ℤ)⟧' ) := by
  have hS := T.shortExact (ht x) (ht x + 1) rfl
  have hd := triangleOfSESδ_shift hS n (hG _ hS)
  have hi := (Q.commShiftIso n).hom.naturality (T.inj x (ht x))
  simp only [Functor.comp_map] at hi
  have hc₁ := (shiftFunctorComm (DerivedCategory C) (1 : ℤ) n).hom.naturality
    (Q.map (T.proj (ht x + 1)))
  have hc₂ := (shiftFunctorComm (DerivedCategory C) (1 : ℤ) n).hom.naturality
    (Q.map (T.prj y (ht x + 1)))
  simp only [Functor.comp_map] at hc₁ hc₂
  have hp {A A' : CochainComplex C ℤ} (g : A ⟶ A') :
      ((Q.commShiftIso n).inv.app A)⟦(1 : ℤ)⟧' ≫ (Q.map (g⟦n⟧' ))⟦(1 : ℤ)⟧' =
        ((Q.map g)⟦n⟧' )⟦(1 : ℤ)⟧' ≫ ((Q.commShiftIso n).inv.app A')⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, shift_map_commShift]
  show Q.map ((T.inj x (ht x))⟦n⟧' ) ≫ (triangleOfSESδ (hG _ hS) ≫
      (Q.map ((T.proj (ht x + 1))⟦n⟧' ))⟦(1 : ℤ)⟧' ) ≫
        (Q.map ((T.prj y (ht x + 1))⟦n⟧' ))⟦(1 : ℤ)⟧' = _
  rw [hd]
  refine (comp_units_smul_comp _ _ _ _ _ _ _ _).trans (congrArg ((n.negOnePow : ℤ) • ·) ?_)
  simp only [component, connecting, Functor.map_comp, assoc]
  rw [reassoc_of% hi]
  refine congrArg ((Q.commShiftIso n).hom.app _ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  rw [reassoc_of% hc₂, reassoc_of% hc₁]
  refine congrArg ((shiftFunctorComm _ (1 : ℤ) n).hom.app _ ≫ ·) ?_
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hp (T.proj (ht x + 1)))).trans
    ((assoc _ _ _).trans (congrArg (_ ≫ ·) (hp (T.prj y (ht x + 1))))))

end FloerLinks.SplitTower

end
