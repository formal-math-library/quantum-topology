import Canon.Lemmas.Algebra.Homology.TotalSplitting
import Canon.Lemmas.ClassicalLanglands.DModule.ExternalTensorFree
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
import Mathlib.Data.Int.Interval

/-!
# The tensor product of complexes of D-modules as a total complex

The tensor product over `k` of two complexes of D-modules bounded above is the total complex of the
tensor products of their terms.

## Main results

* `ClassicalLanglands.ExternalSplitting.externalSplitting`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex MonoidalCategory CochainComplex.HomComplex

namespace ClassicalLanglands.ExternalSplitting

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {K L K' L' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ} {n m : ℤ}

section Tensors

variable {U : Opens X.left}

/-- The tensors of sections generate the tensor product. -/
theorem externalSections_induction {P : (externalSections K L U).X n → Prop}
    (htmul : ∀ (p q : ℤ) (h : p + q = n) (x : (K.X p).val.obj (op U)) (y : (L.X q).val.obj (op U)),
      P (externalTmul K L h x y))
    (hadd : ∀ z w, P z → P w → P (z + w)) (z : (externalSections K L U).X n) : P z := by
  let S : Submodule k ((externalSections K L U).X n) := Submodule.span k
    {z | ∃ (p q : ℤ) (h : p + q = n) (x : (K.X p).val.obj (op U)) (y : (L.X q).val.obj (op U)),
      z = externalTmul K L h x y}
  have hS : z ∈ S := (Submodule.Quotient.mk_eq_zero S).1 (DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (externalSections_ext (f := ModuleCat.ofHom S.mkQ) (g := 0)
      fun p q h x y => (Submodule.Quotient.mk_eq_zero S).2
        (Submodule.subset_span ⟨p, q, h, x, y, rfl⟩))) z)
  have h0 : P 0 := (congrArg P ((congrArg _ (TensorProduct.tmul_zero _ _)).trans (map_zero _))).mp
    (htmul 0 n (zero_add n) 0 0)
  induction hS using Submodule.closure_induction with
  | zero => exact h0
  | add z w _ _ hz hw => exact hadd z w hz hw
  | smul_mem c z hz =>
    obtain ⟨p, q, h, x, y, rfl⟩ := hz
    rw [← externalTmul_smul]
    exact htmul _ _ _ _ _

/-- The section `x ⊗ y`. -/
def tmulSection {p q : ℤ} (h : p + q = n) (x : (K.X p).val.obj (op U))
    (y : (L.X q).val.obj (op U)) : (((externalFunctor X).obj (K, L)).X n).obj (op U) :=
  externalTmul K L h x y

/-- Maps out of the tensor product agree if they agree on tensors of sections. -/
theorem tmulSection_ext {G : PresheafOfModules.{u} (biOperatorPresheaf X)}
    {f g : ((externalFunctor X).obj (K, L)).X n ⟶ G}
    (h : ∀ (U : Opens X.left) (p q : ℤ) (hpq : p + q = n) (x : (K.X p).val.obj (op U))
      (y : (L.X q).val.obj (op U)),
      f.app (op U) (tmulSection hpq x y) = g.app (op U) (tmulSection hpq x y)) : f = g := by
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  exact externalSections_induction (P := fun z => f.app U z = g.app U z)
    (fun p q hpq x y => h U.unop p q hpq x y)
    (fun z w hz hw => (map_add (f.app U).hom z w).trans
      ((congrArg₂ (· + ·) hz hw).trans (map_add (g.app U).hom z w).symm)) z

theorem tmulSection_eq_zero {p q : ℤ} (h : p + q = n) (x : (K.X p).val.obj (op U))
    (y : (L.X q).val.obj (op U)) (hz : IsZero (K.X p) ∨ IsZero (L.X q)) :
    tmulSection h x y = 0 :=
  externalTmul_eq_zero h x y hz

theorem zero_tmulSection {p q : ℤ} (h : p + q = n) (y : (L.X q).val.obj (op U)) :
    tmulSection (K := K) h 0 y = 0 :=
  (congrArg _ (TensorProduct.zero_tmul _ _)).trans (map_zero _)

/-- The map of tensor products given by maps of complexes. -/
theorem externalFunctor_map_tmulSection (φ : K ⟶ K') (ψ : L ⟶ L') {p q : ℤ}
    (h : p + q = n) (x : (K.X p).val.obj (op U)) (y : (L.X q).val.obj (op U)) :
    (((externalFunctor X).map ((φ, ψ) : (K, L) ⟶ (K', L'))).f n).app (op U) (tmulSection h x y) =
      tmulSection h ((φ.f p).val.app (op U) x) ((ψ.f q).val.app (op U) y) :=
  externalMapSections_tmul φ ψ h x y

/-- The differential of a tensor. -/
theorem d_tmulSection {p q : ℤ} (h : p + q = n)
    (x : (K.X p).val.obj (op U)) (y : (L.X q).val.obj (op U)) :
    (((externalFunctor X).obj (K, L)).d n (n + 1)).app (op U) (tmulSection h x y) =
      tmulSection (show p + 1 + q = n + 1 by omega) ((K.d p (p + 1)).val.app (op U) x) y +
      (p.negOnePow : ℤ) • tmulSection (show p + (q + 1) = n + 1 by omega) x
        ((L.d q (q + 1)).val.app (op U) y) := by
  have h₁ : p + 1 + q = n + 1 := by omega
  have h₂ : p + (q + 1) = n + 1 := by omega
  have e : ιTensorObj (linearComplex K U) (linearComplex L U) p q n h ≫
      (externalSections K L U).d n (n + 1) =
      ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ •
        (((curriedTensor (ModuleCat.{u} k)).map ((linearComplex K U).d p (p + 1))).app
          ((linearComplex L U).X q) ≫ ιTensorObj _ _ (p + 1) q (n + 1) h₁) +
      ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⟨p, q⟩ •
        (((curriedTensor (ModuleCat.{u} k)).obj ((linearComplex K U).X p)).map
          ((linearComplex L U).d q (q + 1)) ≫ ιTensorObj _ _ p (q + 1) (n + 1) h₂) := by
    rw [← mapBifunctor.d₁_eq _ _ _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _ h₁,
      ← mapBifunctor.d₂_eq _ _ _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _ h₂,
      ← mapBifunctor.ι_D₁ _ _ _ _ n (n + 1) p q h, ← mapBifunctor.ι_D₂ _ _ _ _ n (n + 1) p q h,
      ← Preadditive.comp_add, ← mapBifunctor.d_eq]
  refine (congrArg (fun φ : _ ⟶ (externalSections K L U).X (n + 1) =>
    φ (TensorProduct.tmul k (show (linearComplex K U).X p from x)
      (show (linearComplex L U).X q from y))) e).trans ?_
  simp
  rfl

end Tensors

section Cochains

variable {a b : ℤ} (φ : Cochain K K' a) (ψ : Cochain L L' b) (h : n + (a + b) = m)

/-- The map of tensor products of sections given by two families of maps of the terms. -/
def cochainSections (U : Opens X.left) :
    (externalSections K L U).X n ⟶ (externalSections K' L' U).X m :=
  mapBifunctorDesc fun i j (hij : i + j = n) =>
    ((linearSections X U).map (φ.v i (i + a) rfl) ⊗ₘ (linearSections X U).map (ψ.v j (j + b) rfl)) ≫
      ιTensorObj (linearComplex K' U) (linearComplex L' U) (i + a) (j + b) m (by omega)

theorem cochainSections_tmul {U : Opens X.left} {i j i' j' : ℤ} (hij : i + j = n) (hi : i + a = i')
    (hj : j + b = j') (x : (K.X i).val.obj (op U)) (y : (L.X j).val.obj (op U)) :
    cochainSections φ ψ h U (externalTmul K L hij x y) = externalTmul K' L' (by omega)
      ((φ.v i i' hi).val.app (op U) x) ((ψ.v j j' hj).val.app (op U) y) := by
  subst hi hj
  have e := ι_mapBifunctorDesc (K₁ := linearComplex K U) (K₂ := linearComplex L U)
    (F := curriedTensor (ModuleCat.{u} k)) (c := ComplexShape.up ℤ) (fun i j (hij : i + j = n) =>
    ((linearSections X U).map (φ.v i (i + a) rfl) ⊗ₘ (linearSections X U).map (ψ.v j (j + b) rfl)) ≫
      ιTensorObj (linearComplex K' U) (linearComplex L' U) (i + a) (j + b) m (by omega)) i j hij
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e)
    (TensorProduct.tmul k (show (linearComplex K U).X i from x)
      (show (linearComplex L U).X j from y))

/-- The same map of presheaves of modules. -/
def cochainPresheafMap : externalObj K L n ⟶ externalObj K' L' m :=
  PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (cochainSections φ ψ h U.unop).hom.toAddMonoidHom
      naturality := fun _ V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z =>
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (externalSections_ext
          (f := (externalRestrict K L i.unop.le).f n ≫ cochainSections φ ψ h V.unop)
          (g := cochainSections φ ψ h _ ≫ (externalRestrict K' L' i.unop.le).f m)
          fun p q hpq x y =>
          ((congrArg (cochainSections φ ψ h V.unop) (externalRestrict_tmul i.unop.le hpq x y)).trans
            (cochainSections_tmul φ ψ h hpq rfl rfl _ _)).trans
            ((congrArg₂ (externalTmul K' L' _)
              (PresheafOfModules.naturality_apply (φ.v p _ rfl).val (homOfLE i.unop.le).op x)
              (PresheafOfModules.naturality_apply (ψ.v q _ rfl).val (homOfLE i.unop.le).op y)).trans
            ((congrArg ((externalRestrict K' L' i.unop.le).f m)
              (cochainSections_tmul φ ψ h hpq rfl rfl x y)).trans
              (externalRestrict_tmul i.unop.le _ _ _)).symm))) z) }
    fun U E z => action_comm (cochainSections φ ψ h U.unop) (fun P Q =>
      externalSections_ext fun p q hpq x y =>
        ((congrArg (cochainSections φ ψ h U.unop) (externalPair_tmul P Q hpq x y)).trans
          (cochainSections_tmul φ ψ h hpq rfl rfl _ _)).trans
        ((congrArg₂ (externalTmul K' L' _)
          (map_smul ((φ.v p _ rfl).val.app (op U.unop)).hom P x)
          (map_smul ((ψ.v q _ rfl).val.app (op U.unop)).hom Q y)).trans
        ((congrArg ((externalPair P Q).f m) (cochainSections_tmul φ ψ h hpq rfl rfl x y)).trans
          (externalPair_tmul P Q _ _ _)).symm)) E z

/-- The same map, between terms of the tensor products. -/
def cochainMap : ((externalFunctor X).obj (K, L)).X n ⟶ ((externalFunctor X).obj (K', L')).X m :=
  cochainPresheafMap φ ψ h

theorem cochainMap_tmulSection {U : Opens X.left} {i j i' j' : ℤ} (hij : i + j = n)
    (hi : i + a = i') (hj : j + b = j') (x : (K.X i).val.obj (op U)) (y : (L.X j).val.obj (op U)) :
    (cochainMap φ ψ h).app (op U) (tmulSection hij x y) = tmulSection (by omega)
      ((φ.v i i' hi).val.app (op U) x) ((ψ.v j j' hj).val.app (op U) y) :=
  cochainSections_tmul φ ψ h hij hi hj x y

end Cochains

section Pairs

variable {M N M' N' : SheafOfModules.{u} (differentialOperatorSheaf X)} {U : Opens X.left}

/-- The complex of a module in degree zero. -/
abbrev inDegreeZero :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ :=
  HomologicalComplex.single _ (ComplexShape.up ℤ) 0

/-- A section in degree zero. -/
def zeroSection (x : M.val.obj (op U)) : ((inDegreeZero.obj M).X 0).val.obj (op U) :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.val.app (op U) x

theorem zeroSection_surjective (x : ((inDegreeZero.obj M).X 0).val.obj (op U)) :
    zeroSection ((singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.val.app (op U) x) = x :=
  congrArg (fun f : (inDegreeZero.obj M).X 0 ⟶ (inDegreeZero.obj M).X 0 => f.val.app (op U) x)
    (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom_inv_id

theorem inDegreeZero_map_zeroSection (f : M ⟶ M') (x : M.val.obj (op U)) :
    ((inDegreeZero.map f).f 0).val.app (op U) (zeroSection x) =
      zeroSection (f.val.app (op U) x) := by
  have e : (singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ (inDegreeZero.map f).f 0 =
      f ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M').inv := by
    rw [single_map_f_self, Iso.inv_hom_id_assoc]
  exact congrArg (fun f : M ⟶ (inDegreeZero.obj M').X 0 => f.val.app (op U) x) e

/-- The section `x ⊗ y` of the tensor product of two modules. -/
def pairTmul (x : M.val.obj (op U)) (y : N.val.obj (op U)) :
    (((externalFunctor X).obj (inDegreeZero.obj M, inDegreeZero.obj N)).X 0).obj (op U) :=
  tmulSection (add_zero 0) (zeroSection x) (zeroSection y)

/-- Maps agree if they agree on these sections. -/
theorem pairTmul_ext {G : PresheafOfModules.{u} (biOperatorPresheaf X)}
    {f g : ((externalFunctor X).obj (inDegreeZero.obj M, inDegreeZero.obj N)).X 0 ⟶ G}
    (h : ∀ (U : Opens X.left) (x : M.val.obj (op U)) (y : N.val.obj (op U)),
      f.app (op U) (pairTmul x y) = g.app (op U) (pairTmul x y)) : f = g := by
  refine tmulSection_ext fun U p q hpq x y => ?_
  by_cases hp : p = 0
  · subst hp
    obtain rfl : q = 0 := by omega
    have e : tmulSection hpq x y =
        pairTmul ((singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.val.app (op U) x)
          ((singleObjXSelf (ComplexShape.up ℤ) 0 N).hom.val.app (op U) y) :=
      (congrArg₂ (tmulSection hpq) (zeroSection_surjective x) (zeroSection_surjective y)).symm
    rw [e]
    exact h U _ _
  · rw [tmulSection_eq_zero hpq x y (Or.inl (isZero_single_obj_X _ _ _ _ hp))]
    exact (map_zero (f.app (op U)).hom).trans (map_zero (g.app (op U)).hom).symm

/-- Maps of modules on tensors. -/
theorem externalFunctor_map_pairTmul (f : M ⟶ M') (g : N ⟶ N') (x : M.val.obj (op U))
    (y : N.val.obj (op U)) :
    (((externalFunctor X).map ((inDegreeZero.map f, inDegreeZero.map g) :
        (inDegreeZero.obj M, inDegreeZero.obj N) ⟶
          (inDegreeZero.obj M', inDegreeZero.obj N'))).f 0).app (op U) (pairTmul x y) =
      pairTmul (f.val.app (op U) x) (g.val.app (op U) y) :=
  (externalFunctor_map_tmulSection _ _ _ _ _).trans
    (congrArg₂ (tmulSection (add_zero 0)) (inDegreeZero_map_zeroSection f x)
      (inDegreeZero_map_zeroSection g y))

end Pairs

section Splitting

/-- The inclusion of a pair of terms. -/
def pairIncl {p q : ℤ} (h : p + q = n) :
    ((externalFunctor X).obj (inDegreeZero.obj (K.X p), inDegreeZero.obj (L.X q))).X 0 ⟶
      ((externalFunctor X).obj (K, L)).X n :=
  cochainMap (Cochain.single (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom p)
    (Cochain.single (singleObjXSelf (ComplexShape.up ℤ) 0 (L.X q)).hom q) (by omega)

/-- The projection to a pair of terms. -/
def pairProj {p q : ℤ} (h : p + q = n) :
    ((externalFunctor X).obj (K, L)).X n ⟶
      ((externalFunctor X).obj (inDegreeZero.obj (K.X p), inDegreeZero.obj (L.X q))).X 0 :=
  cochainMap (Cochain.single (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).inv (-p))
    (Cochain.single (singleObjXSelf (ComplexShape.up ℤ) 0 (L.X q)).inv (-q)) (by omega)

variable {U : Opens X.left}

theorem single_hom_zeroSection {p : ℤ} (x : (K.X p).val.obj (op U)) :
    ((Cochain.single (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).hom p).v 0 p
      (zero_add p)).val.app (op U) (zeroSection x) = x := by
  rw [Cochain.single_v]
  exact congrArg (fun f : K.X p ⟶ K.X p => f.val.app (op U) x)
    (singleObjXSelf (ComplexShape.up ℤ) 0 (K.X p)).inv_hom_id

theorem pairIncl_pairTmul {p q : ℤ} (h : p + q = n) (x : (K.X p).val.obj (op U))
    (y : (L.X q).val.obj (op U)) :
    (pairIncl (K := K) (L := L) h).app (op U) (pairTmul x y) = tmulSection h x y :=
  (cochainMap_tmulSection _ _ _ (add_zero 0) (zero_add p) (zero_add q) _ _).trans
    (congrArg₂ (tmulSection h) (single_hom_zeroSection x) (single_hom_zeroSection y))

theorem pairProj_tmulSection {p q : ℤ} (h : p + q = n) (x : (K.X p).val.obj (op U))
    (y : (L.X q).val.obj (op U)) :
    (pairProj (K := K) (L := L) h).app (op U) (tmulSection h x y) = pairTmul x y := by
  refine (cochainMap_tmulSection _ _ _ h (add_neg_cancel p) (add_neg_cancel q) x y).trans ?_
  rw [Cochain.single_v, Cochain.single_v]
  rfl

theorem pairProj_tmulSection_of_ne {p q p' q' : ℤ} (h : p + q = n) (h' : p' + q' = n)
    (hp : p ≠ p') (x : (K.X p).val.obj (op U)) (y : (L.X q).val.obj (op U)) :
    (pairProj (K := K) (L := L) h').app (op U) (tmulSection h x y) = 0 := by
  refine (cochainMap_tmulSection _ _ _ h rfl rfl x y).trans ?_
  rw [Cochain.single_v_eq_zero _ _ _ _ _ hp]
  exact zero_tmulSection _ _

theorem pairIncl_pairProj {p q : ℤ} (h : p + q = n) :
    pairIncl (K := K) (L := L) h ≫ pairProj h = 𝟙 _ :=
  pairTmul_ext fun U x y =>
    (congrArg ((pairProj h).app (op U)) (pairIncl_pairTmul h x y)).trans
      (pairProj_tmulSection h x y)

theorem pairIncl_pairProj_of_ne {p q p' q' : ℤ} (h : p + q = n) (h' : p' + q' = n) (hp : p ≠ p') :
    pairIncl (K := K) (L := L) h ≫ pairProj h' = 0 :=
  pairTmul_ext fun U x y =>
    (congrArg ((pairProj h').app (op U)) (pairIncl_pairTmul h x y)).trans
      (pairProj_tmulSection_of_ne h h' hp x y)

/-- The value at a section, additively. -/
def applyAt {G H : PresheafOfModules.{u} (biOperatorPresheaf X)} (z : G.obj (op U)) :
    (G ⟶ H) →+ H.obj (op U) :=
  AddMonoidHom.mk' (fun f => f.app (op U) z) fun _ _ => rfl

/-- The pairs of terms span the tensor product. -/
theorem sum_pairProj_pairIncl {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (hL : ∀ q, b' < q → IsZero (L.X q)) (n : ℤ) :
    ∑ p ∈ Finset.Icc (n - b') b, pairProj (K := K) (L := L) (add_sub_cancel p n) ≫
      pairIncl (add_sub_cancel p n) = 𝟙 (((externalFunctor X).obj (K, L)).X n) :=
  tmulSection_ext fun U p q h x y => by
    refine (map_sum (applyAt (H := ((externalFunctor X).obj (K, L)).X n) (tmulSection h x y))
      _ _).trans ?_
    by_cases hp : p ∈ Finset.Icc (n - b') b
    · obtain rfl : q = n - p := by omega
      refine (Finset.sum_eq_single p (fun p' _ hp' => ?_) fun hp' => (hp' hp).elim).trans ?_
      · exact (congrArg ((pairIncl (add_sub_cancel p' n)).app (op U))
          (pairProj_tmulSection_of_ne h (add_sub_cancel p' n) hp'.symm x y)).trans (map_zero _)
      · exact (congrArg ((pairIncl h).app (op U)) (pairProj_tmulSection h x y)).trans
          (pairIncl_pairTmul h x y)
    · rw [tmulSection_eq_zero h x y (by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
        exact hp.symm.imp (hK p) fun hp => hL q (by omega))]
      exact Finset.sum_eq_zero fun p' _ => map_zero
        ((pairProj (K := K) (L := L) (add_sub_cancel p' n) ≫
          pairIncl (add_sub_cancel p' n)).app (op U)).hom

theorem pairIncl_d {p q : ℤ} (h : p + q = n) :
    pairIncl (K := K) (L := L) h ≫ ((externalFunctor X).obj (K, L)).d n (n + 1) =
      ((externalFunctor X).map ((inDegreeZero.map (K.d p (p + 1)), inDegreeZero.map (𝟙 (L.X q))) :
        (inDegreeZero.obj (K.X p), inDegreeZero.obj (L.X q)) ⟶
          (inDegreeZero.obj (K.X (p + 1)), inDegreeZero.obj (L.X q)))).f 0 ≫ pairIncl (by omega) +
      p.negOnePow • ((externalFunctor X).map
        ((inDegreeZero.map (𝟙 (K.X p)), inDegreeZero.map (L.d q (q + 1))) :
          (inDegreeZero.obj (K.X p), inDegreeZero.obj (L.X q)) ⟶
            (inDegreeZero.obj (K.X p), inDegreeZero.obj (L.X (q + 1))))).f 0 ≫
              pairIncl (by omega) :=
  pairTmul_ext fun U x y => by
    refine Eq.trans ?_ (map_add (applyAt (H := ((externalFunctor X).obj (K, L)).X (n + 1))
      (pairTmul x y)) _ _).symm
    refine (congrArg ((((externalFunctor X).obj (K, L)).d n (n + 1)).app (op U))
      (pairIncl_pairTmul h x y)).trans ((d_tmulSection h x y).trans ?_)
    refine congrArg₂ (· + ·) ?_ ?_
    · exact ((congrArg ((pairIncl _).app (op U)) (externalFunctor_map_pairTmul (K.d p (p + 1))
        (𝟙 (L.X q)) x y)).trans (pairIncl_pairTmul _ _ _)).symm
    · rw [Units.smul_def]
      refine Eq.trans ?_ (map_zsmul (applyAt (H := ((externalFunctor X).obj (K, L)).X (n + 1))
        (pairTmul x y)) _ _).symm
      refine congrArg _ ?_
      exact ((congrArg ((pairIncl _).app (op U)) (externalFunctor_map_pairTmul (𝟙 (K.X p))
        (L.d q (q + 1)) x y)).trans (pairIncl_pairTmul _ _ _)).symm

variable (K L) in
/-- **The tensor product of two complexes bounded above is a total complex.** -/
def externalSplitting {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (hL : ∀ q, b' < q → IsZero (L.X q)) :
    CochainComplex.TotalSplitting
      (CochainComplex.TotalSplitting.degreeZeroFunctor inDegreeZero (externalFunctor X)) K L
        ((externalFunctor X).obj (K, L)) :=
  CochainComplex.TotalSplitting.ofFunctor pairIncl pairProj pairIncl_pairProj
    pairIncl_pairProj_of_ne (fun n => Finset.Icc (n - b') b) (sum_pairProj_pairIncl hK hL)
    pairIncl_d

end Splitting

end ClassicalLanglands.ExternalSplitting
