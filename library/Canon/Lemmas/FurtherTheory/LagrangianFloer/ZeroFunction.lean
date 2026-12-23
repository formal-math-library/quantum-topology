/-
Vanishing cycles of the zero function.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OpenVanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ZeroStalk
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Vanishing cycles of the zero function

If the function `f` vanishes everywhere, then its cover by logarithms is empty.  The nearby cycles
are zero, and the vanishing cycles of a complex are its shift.

## Main results

* `FurtherTheory.LagrangianFloer.nonempty_vanishingCycleFunctor_iso_of_eq_zero`
* `FurtherTheory.LagrangianFloer.quasiIso_vanishingCyclesMap_of_eq_zero`: pull back along every
  continuous map is a quasi-isomorphism.
* `FurtherTheory.LagrangianFloer.isStrictlyGE_vanishingCycleFunctor_of_eq_zero`: the vanishing
  cycles of a bounded below complex are bounded below.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

/-- The mapping cone of a map to zero is the shift of its source. -/
theorem isIso_mappingCone_triangle_mor₃ {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (φ : F ⟶ G) (hG : ∀ n, IsZero (G.X n)) :
    IsIso (CochainComplex.mappingCone.triangle φ).mor₃ := by
  have (n : ℤ) : IsIso ((CochainComplex.mappingCone.triangle φ).mor₃.f n) := by
    have hn : n + 1 + (-1) = n := by omega
    have : IsIso ((CochainComplex.mappingCone.inl φ).v (n + 1) n hn) :=
      ⟨(CochainComplex.mappingCone.fst φ).1.v n (n + 1) rfl,
        CochainComplex.mappingCone.inl_v_fst_v φ _ _ _,
        CochainComplex.mappingCone.ext_from φ (n + 1) n rfl (by simp) ((hG n).eq_of_src _ _)⟩
    have : IsIso ((CochainComplex.mappingCone.inl φ).v (n + 1) n hn ≫
        (CochainComplex.mappingCone.triangle φ).mor₃.f n) := by
      rw [CochainComplex.mappingCone.inl_v_triangle_mor₃_f φ (n + 1) n hn]
      exact ⟨-(F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom,
        (Preadditive.neg_comp_neg _ _).trans (Iso.inv_hom_id _),
        (Preadditive.neg_comp_neg _ _).trans (Iso.hom_inv_id _)⟩
    exact IsIso.of_isIso_comp_left ((CochainComplex.mappingCone.inl φ).v (n + 1) n hn) _
  exact HomologicalComplex.Hom.isIso_of_components _

variable {k : Type} [CommRing k]

variable {U U' P P' : TopCat.{0}} {f : U → ℂ}

/-- Direct images from an empty cover are zero. -/
theorem isZero_directImage_expProjection [IsEmpty (expCover f)] (C : SheafComplex k (expCover f)) :
    IsZero ((directImageFunctor k (expProjection f)).obj C) := by
  refine Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 ?_)
  ext n
  exact (isZero_sheaf_of_isEmpty (C.X n)).eq_of_src _ _

variable (h0 : ∀ u, f u = 0)
include h0

/-- **The vanishing cycles of the zero function** are the inverse image, shifted by one. -/
theorem nonempty_vanishingCycleFunctor_iso_of_eq_zero (i : P ⟶ U) (C : SheafComplex k U) :
    Nonempty ((vanishingCycleFunctor k f i).obj C ≅
      ((inverseImageFunctor k i).obj C)⟦(1 : ℤ)⟧) := by
  have : IsEmpty (expCover f) := ⟨fun p => Complex.exp_ne_zero _ (p.2.trans (h0 _))⟩
  exact ⟨@asIso _ _ _ _ _ (isIso_mappingCone_triangle_mor₃ ((toNearbyCycles k f i).app C) fun n =>
    (HomologicalComplex.eval _ _ n).map_isZero ((inverseImageFunctor k i).map_isZero
      (isZero_directImage_expProjection _)))⟩

/-- **Pull back of vanishing cycles of the zero function** is a quasi-isomorphism, along every
continuous map, if the coefficients are the inverse image of those on the target. -/
theorem quasiIso_vanishingCyclesMap_of_eq_zero {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
    {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f' : U' → ℂ} {l : C(expCover f', ℂ)}
    (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C')
    (hc : QuasiIso (((imageAdjunction k G).homEquiv _ _).symm c)) :
    QuasiIso (vanishingCyclesMap k h hl c) := by
  have hq {A B : SheafComplex k U'} (φ : A ⟶ B) (hA : IsZero A) (hB : IsZero B) : QuasiIso φ :=
    have := hA.isIso hB φ
    inferInstance
  have : IsEmpty (expCover f) := ⟨fun p => Complex.exp_ne_zero _ (p.2.trans (h0 _))⟩
  have : IsEmpty (expCover f') := ⟨fun p => Complex.exp_ne_zero _ ((hl p).trans (h0 _))⟩
  exact quasiIso_restrictCone h _ _ _ hc (hq _
    ((inverseImageFunctor k G).map_isZero (isZero_directImage_expProjection _))
    (isZero_directImage_expProjection _))

/-- The vanishing cycles of the zero function, with coefficients in a bounded below complex, are
bounded below. -/
theorem isStrictlyGE_vanishingCycleFunctor_of_eq_zero (i : P ⟶ U) (C : SheafComplex k U) (m : ℤ)
    [C.IsStrictlyGE m] : ((vanishingCycleFunctor k f i).obj C).IsStrictlyGE (m - 1) := by
  refine (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn => (IsZero.iff_id_eq_zero _).2 ?_
  have : IsEmpty (expCover f) := ⟨fun p => Complex.exp_ne_zero _ (p.2.trans (h0 _))⟩
  have h₁ : IsZero (((inverseImageFunctor k i).obj C).X (n + 1)) :=
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).map_isZero
      (C.isZero_of_isStrictlyGE m (n + 1) (by omega))
  have h₂ : IsZero (((nearbyCycles k f i).obj C).X n) :=
    (HomologicalComplex.eval _ _ n).map_isZero ((inverseImageFunctor k i).map_isZero
      (isZero_directImage_expProjection _))
  refine (CochainComplex.mappingCone.id_X ((toNearbyCycles k f i).app C) n (n + 1) rfl).symm.trans
    ?_
  rw [h₁.eq_of_tgt ((CochainComplex.mappingCone.fst ((toNearbyCycles k f i).app C)).1.v n (n + 1)
    rfl) 0, h₂.eq_of_tgt ((CochainComplex.mappingCone.snd ((toNearbyCycles k f i).app C)).v n n
    (add_zero n)) 0, zero_comp, zero_comp, add_zero]
  rfl

end FurtherTheory.LagrangianFloer

end
