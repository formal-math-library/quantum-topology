/-
Isomorphisms onto complexes that begin in degree zero.
-/
import Canon.Lemmas.FoamCategories.Invariance.ExtendedColumns
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Isomorphisms onto complexes that begin in degree zero

A complex without terms in negative degrees is the complex of its terms and differentials in
degrees `q ≥ 0` (`FoamCat.natComplexIso`).  The cone of a map out of one object in degree zero is
the shifted complex with this object in front (`FoamCat.nonempty_coneFromFirst_iso`), and
isomorphic maps have isomorphic cones (`FoamCat.coneIsoOfIso`).

## Main definitions

* `FoamCat.natComplexIso`, `FoamCat.coneIsoOfIso`, `FoamCat.consTerm`, `FoamCat.consDiff`.
-/

open CategoryTheory Limits HomologicalComplex CochainComplex

noncomputable section

namespace FoamCat

variable {V : Type*} [Category V] [Preadditive V] {Z : V} (hZ : IsZero Z) {Y : ℕ → V}
  (dY : ∀ q, Y q ⟶ Y (q + 1)) (hY : ∀ q, dY q ≫ dY (q + 1) = 0)

/-- A complex without terms in negative degrees is the complex of its other terms. -/
def natComplexIso (K : CochainComplex V ℤ) (hK : ∀ n : ℕ, IsZero (K.X (Int.negSucc n)))
    (e : ∀ q : ℕ, K.X q ≅ Y q)
    (comm : ∀ q : ℕ, (e q).hom ≫ dY q = K.d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫ (e (q + 1)).hom) :
    K ≅ natComplex Z dY hY :=
  Hom.isoOfComponents
    (fun p => match p with
      | .ofNat q => e q
      | .negSucc n => (hK n).iso hZ)
    fun p p' hp => by
      obtain rfl : p + 1 = p' := hp
      rw [natComplex_d]
      cases p with
      | ofNat q => exact comm q
      | negSucc n => exact (hK n).eq_of_src _ _

section Cone

variable [HasBinaryBiproducts V] {A A' B B' : CochainComplex V ℤ}

/-- Isomorphic maps have isomorphic cones. -/
def coneIsoOfIso (φ : A ⟶ B) (φ' : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (comm : φ ≫ b.hom = a.hom ≫ φ') : mappingCone φ ≅ mappingCone φ' where
  hom := mappingCone.map φ φ' a.hom b.hom comm
  inv := mappingCone.map φ' φ a.inv b.inv (by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← comm, Category.assoc, Iso.hom_inv_id,
      Category.comp_id])
  hom_inv_id := by
    rw [← mappingCone.map_comp]
    simp [mappingCone.map_id]
  inv_hom_id := by
    rw [← mappingCone.map_comp]
    simp [mappingCone.map_id]

/-- A term of a cone without a term of the source is the term of the target. -/
def coneXIsoTarget (φ : A ⟶ B) (p : ℤ) (hA : IsZero (A.X (p + 1))) :
    (mappingCone φ).X p ≅ B.X p where
  hom := (mappingCone.snd φ).v p p (add_zero p)
  inv := (mappingCone.inr φ).f p
  hom_inv_id := mappingCone.ext_from φ (p + 1) p rfl (hA.eq_of_src _ _) (by simp)
  inv_hom_id := mappingCone.inr_f_snd_v _ _

/-- A term of a cone without a term of the target is the term of the source. -/
def coneXIsoSource (φ : A ⟶ B) (p q : ℤ) (hq : p + 1 = q) (hB : IsZero (B.X p)) :
    (mappingCone φ).X p ≅ A.X q where
  hom := (mappingCone.fst φ).1.v p q hq
  inv := (mappingCone.inl φ).v q p (by omega)
  hom_inv_id := mappingCone.ext_from φ q p hq (by simp) (hB.eq_of_src _ _)
  inv_hom_id := mappingCone.inl_v_fst_v _ _ _ _

variable [HasZeroObject V] {E : V} (dE : E ⟶ Y 0) (hE : dE ≫ dY 0 = 0)

variable (E Y) in
/-- The terms with one more object in front. -/
def consTerm : ℕ → V
  | 0 => E
  | q + 1 => Y q

/-- The differentials with one more in front. -/
def consDiff : ∀ q, consTerm Y E q ⟶ consTerm Y E (q + 1)
  | 0 => dE
  | q + 1 => dY q

include hY hE in
omit [HasBinaryBiproducts V] [HasZeroObject V] in
/-- With one more in front the differentials still compose to zero. -/
theorem consDiff_comp : ∀ q, consDiff dY dE q ≫ consDiff dY dE (q + 1) = 0
  | 0 => hE
  | q + 1 => hY q

include hZ in
/-- **The cone of a map out of one object is the shifted complex with it in front.** -/
theorem nonempty_coneFromFirst_iso :
    Nonempty (mappingCone (natFromFirst (Z := Z) dY hY dE hE) ≅
      (natComplex Z (consDiff dY dE) (consDiff_comp dY hY dE hE))⟦(1 : ℤ)⟧) := by
  set φ := natFromFirst (Z := Z) dY hY dE hE with hφ
  have hA : ∀ p : ℤ, p + 1 ≠ 0 →
      IsZero (((single V (ComplexShape.up ℤ) 0).obj E).X (p + 1)) :=
    fun p hp => isZero_single_obj_X _ _ _ _ hp
  let T := natComplex Z (consDiff dY dE) (consDiff_comp dY hY dE hE)
  have hT : ∀ p, (T⟦(1 : ℤ)⟧).X p = natTerm Z (consTerm Y E) (p + 1) := fun p => rfl
  let c : ∀ p : ℤ, (mappingCone φ).X p ≅ natTerm Z (consTerm Y E) (p + 1) := fun p =>
    match p with
    | .ofNat q =>
      let i : Y q ≅ Y q :=
        { hom := ((-1 : ℤ) ^ (q + 1)) • 𝟙 _
          inv := ((-1 : ℤ) ^ (q + 1)) • 𝟙 _
          hom_inv_id := by
            simp only [Preadditive.comp_zsmul, Category.comp_id, smul_smul, ← mul_pow]
            simp
          inv_hom_id := by
            simp only [Preadditive.comp_zsmul, Category.comp_id, smul_smul, ← mul_pow]
            simp }
      coneXIsoTarget φ (Int.ofNat q) (hA _ (by simp; omega)) ≪≫ i
    | .negSucc 0 =>
      coneXIsoSource φ (Int.negSucc 0) 0 rfl hZ ≪≫ singleObjXSelf (ComplexShape.up ℤ) 0 E
    | .negSucc (n + 1) =>
      coneXIsoTarget φ (Int.negSucc (n + 1)) (hA _ (by omega)) ≪≫ hZ.iso hZ
  refine ⟨Hom.isoOfComponents c fun p p' hp => ?_⟩
  obtain rfl : p + 1 = p' := hp
  have hd : (T⟦(1 : ℤ)⟧).d p (p + 1) = -natDiff Z (consDiff dY dE) (p + 1) := by
    simp only [T, shiftFunctor_obj_d', Int.negOnePow_one, natComplex_d]
    exact (Units.neg_smul _ _).trans (congrArg Neg.neg (one_smul _ _))
  rw [hd]
  match p with
  | .negSucc (n + 2) =>
    exact (IsZero.of_iso hZ (coneXIsoTarget φ _ (hA _ (by omega)))).eq_of_src _ _
  | .negSucc 1 =>
    exact (IsZero.of_iso hZ (coneXIsoTarget φ _ (hA _ (by omega)))).eq_of_src _ _
  | .negSucc 0 =>
    refine mappingCone.ext_from φ 0 (Int.negSucc 0) rfl ?_ (hZ.eq_of_src _ _)
    have h1 : φ.f 0 = ((singleObjXSelf (ComplexShape.up ℤ) 0 E).hom ≫ dE :
        ((single V (ComplexShape.up ℤ) 0).obj E).X 0 ⟶ Y 0) := natFromFirst_f _ _ _ _
    have h2 := mappingCone.inl_v_d_assoc φ 0 (Int.negSucc 0) 1 (by omega) (by omega)
      ((c (Int.negSucc 0 + 1)).hom)
    refine Eq.trans ?_ h2.symm
    rw [single_obj_d, zero_comp, sub_zero, h1]
    change (mappingCone.inl φ).v 0 _ _ ≫ ((mappingCone.fst φ).1.v (Int.negSucc 0) 0 _ ≫
        (singleObjXSelf (ComplexShape.up ℤ) 0 E).hom) ≫ (-dE) =
      (((singleObjXSelf (ComplexShape.up ℤ) 0 E).hom ≫ dE :
        ((single V (ComplexShape.up ℤ) 0).obj E).X 0 ⟶ (natComplex Z dY hY).X 0) ≫
          (mappingCone.inr φ).f 0) ≫
        (mappingCone.snd φ).v 0 0 (add_zero 0) ≫ (((-1 : ℤ) ^ (0 + 1)) • 𝟙 (Y 0) :
          (natComplex Z dY hY).X 0 ⟶ Y 0)
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((mappingCone.inl_v_fst_v_assoc φ 0 (Int.negSucc 0) rfl _).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (mappingCone.inr_f_snd_v_assoc φ 0 _))).symm))
    change ((singleObjXSelf (ComplexShape.up ℤ) 0 E).hom ≫ (-dE) :
        ((single V (ComplexShape.up ℤ) 0).obj E).X 0 ⟶ Y 0) =
      ((singleObjXSelf (ComplexShape.up ℤ) 0 E).hom ≫ dE) ≫
        (((-1 : ℤ) ^ (0 + 1)) • 𝟙 (Y 0))
    rw [zero_add, pow_one, neg_smul, one_smul, Preadditive.comp_neg, Preadditive.comp_neg,
      Category.comp_id]
  | .ofNat q =>
    refine mappingCone.ext_from φ (Int.ofNat q + 1) (Int.ofNat q) rfl
      ((hA _ (by simp; omega)).eq_of_src _ _) ?_
    have h2 := mappingCone.inr_f_d_assoc φ (Int.ofNat q) (Int.ofNat q + 1)
      ((c (Int.ofNat q + 1)).hom)
    refine Eq.trans ?_ h2.symm
    rw [natComplex_d]
    change (mappingCone.inr φ).f (Int.ofNat q) ≫
        ((mappingCone.snd φ).v (Int.ofNat q) (Int.ofNat q) (add_zero _) ≫
          (((-1 : ℤ) ^ (q + 1)) • 𝟙 (Y q) : (natComplex Z dY hY).X (Int.ofNat q) ⟶ Y q)) ≫
            (-dY q) =
      (dY q : (natComplex Z dY hY).X (Int.ofNat q) ⟶ (natComplex Z dY hY).X (Int.ofNat (q + 1))) ≫
        (mappingCone.inr φ).f (Int.ofNat (q + 1)) ≫
          (mappingCone.snd φ).v (Int.ofNat (q + 1)) (Int.ofNat (q + 1)) (add_zero _) ≫
            (((-1 : ℤ) ^ (q + 1 + 1)) • 𝟙 (Y (q + 1)) :
              (natComplex Z dY hY).X (Int.ofNat (q + 1)) ⟶ Y (q + 1))
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      ((mappingCone.inr_f_snd_v_assoc φ _ _).trans (Eq.trans ?_
        (congrArg (fun x => (dY q : (natComplex Z dY hY).X (Int.ofNat q) ⟶
            (natComplex Z dY hY).X (Int.ofNat (q + 1))) ≫ x)
          (mappingCone.inr_f_snd_v_assoc φ _ _)).symm))
    change (((-1 : ℤ) ^ (q + 1)) • 𝟙 (Y q)) ≫ (-dY q) =
      dY q ≫ (((-1 : ℤ) ^ (q + 1 + 1)) • 𝟙 (Y (q + 1)))
    rw [pow_succ ((-1 : ℤ)) (q + 1), mul_neg_one, neg_smul, Preadditive.zsmul_comp,
      Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.comp_zsmul, smul_neg]
    exact congrArg Neg.neg (congrArg _ ((Category.id_comp _).trans (Category.comp_id _).symm))

end Cone

variable {X : ℕ → V} {dX : ∀ q, X q ⟶ X (q + 1)} {hX : ∀ q, dX q ≫ dX (q + 1) = 0}

omit hY in
/-- A map out of the object in front followed by a map of complexes. -/
theorem natFromFirst_comp_natMap [HasZeroObject V] {hY : ∀ q, dY q ≫ dY (q + 1) = 0} {E : V}
    (dE : E ⟶ X 0) (hE : dE ≫ dX 0 = 0) (f : ∀ q, X q ⟶ Y q)
    (comm : ∀ q, f q ≫ dY q = dX q ≫ f (q + 1)) :
    natFromFirst (Z := Z) dX hX dE hE ≫ natMap hZ dX hX (hY := hY) f comm =
      natFromFirst dY hY (dE ≫ f 0)
        (by rw [Category.assoc, comm, ← Category.assoc, hE, zero_comp]) := by
  refine from_single_hom_ext ?_
  rw [comp_f, natFromFirst_f, natFromFirst_f]
  exact Category.assoc _ _ _

end FoamCat

end
