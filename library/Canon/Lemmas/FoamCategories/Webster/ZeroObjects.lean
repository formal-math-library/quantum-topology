import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.Homology.ZeroDifferential
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Zero objects of the blocks of derived categories

The localisation at quasi-isomorphisms has the complex without nonzero terms as a zero object.
Shifts and derived tensor products send zero objects to zero objects, the ground field is not
zero, and tensoring with a bimodule without nonzero elements has the constant zero functor as
its derived functor.

## Main results

* `FoamCat.Webster.isZero_of_isDerivedTensor`: derived tensor products keep zero objects.
* `FoamCat.Webster.isDerivedTensor_zero`: the derived tensor product with a zero bimodule.
* `FoamCat.Webster.not_isZero_unitObj`: the ground field is not zero.
-/

universe u v

open CategoryTheory Limits

namespace FoamCat.Webster

open KLR KLR.CupCap QuantumGroup
open TensorProductAlgebra (regularZero)

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I)

/-- A complex all of whose terms are trivial has the zero map as identity. -/
theorem id_eq_zero_of_subsingleton (K : Cplx C Q D ls ν)
    (h : ∀ i, Subsingleton (K.obj.X i).obj.carrier) : 𝟙 K = 0 :=
  ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun _ => (h i).elim _ _)))

/-- The complex without nonzero terms. -/
noncomputable def zeroCplx : Cplx C Q D ls ν :=
  ⟨CochainComplex.zeroDiff fun _ => GradedModuleCatB.fdZero k _, 0, 0, fun _ _ _ => rfl⟩

/-- Its terms are trivial. -/
theorem subsingleton_zeroCplx (i : ℤ) :
    Subsingleton ((zeroCplx C Q D ls ν).obj.X i).obj.carrier :=
  ⟨fun _ _ => PUnit.ext _ _⟩

/-- The map of every object of a block to the zero complex. -/
noncomputable def toZero : 𝟭 (ScaledDerivedCategory C Q D ls ν) ⟶
    (Functor.const _).obj ((scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)) :=
  Localization.Construction.natTransExtension
    { app := fun L => (scaledQuasiIso C Q D ls ν).Q.map (0 : L ⟶ zeroCplx C Q D ls ν)
      naturality := fun L L' f => by
        show (scaledQuasiIso C Q D ls ν).Q.map f ≫ (scaledQuasiIso C Q D ls ν).Q.map 0 =
          (scaledQuasiIso C Q D ls ν).Q.map 0 ≫ 𝟙 _
        rw [← Functor.map_comp, comp_zero, Category.comp_id] }

/-- The map of the zero complex to every object of a block. -/
noncomputable def ofZero : (Functor.const _).obj ((scaledQuasiIso C Q D ls ν).Q.obj
    (zeroCplx C Q D ls ν)) ⟶ 𝟭 (ScaledDerivedCategory C Q D ls ν) :=
  Localization.Construction.natTransExtension
    { app := fun L => (scaledQuasiIso C Q D ls ν).Q.map (0 : zeroCplx C Q D ls ν ⟶ L)
      naturality := fun L L' f => by
        show 𝟙 _ ≫ (scaledQuasiIso C Q D ls ν).Q.map 0 =
          (scaledQuasiIso C Q D ls ν).Q.map 0 ≫ (scaledQuasiIso C Q D ls ν).Q.map f
        rw [← Functor.map_comp, zero_comp, Category.id_comp] }

/-- The endomorphism of every object that factors through zero. -/
noncomputable def zeroEnd : 𝟭 (ScaledDerivedCategory C Q D ls ν) ⟶ 𝟭 _ :=
  toZero C Q D ls ν ≫ ofZero C Q D ls ν

/-- On complexes it is the zero map. -/
theorem zeroEnd_Q (L : Cplx C Q D ls ν) :
    (zeroEnd C Q D ls ν).app ((scaledQuasiIso C Q D ls ν).Q.obj L) =
      (scaledQuasiIso C Q D ls ν).Q.map (0 : L ⟶ L) := by
  exact ((scaledQuasiIso C Q D ls ν).Q.map_comp (0 : L ⟶ zeroCplx C Q D ls ν)
    (0 : zeroCplx C Q D ls ν ⟶ L)).symm.trans (congrArg _ zero_comp)

/-- The complex without nonzero terms gives a zero object. -/
theorem isZero_zeroCplx :
    IsZero ((scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)) := by
  have h := id_eq_zero_of_subsingleton C Q D ls ν _ (subsingleton_zeroCplx C Q D ls ν)
  have hτ : (toZero C Q D ls ν).app ((scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)) =
      𝟙 _ := (congrArg (scaledQuasiIso C Q D ls ν).Q.map h.symm).trans
        ((scaledQuasiIso C Q D ls ν).Q.map_id _)
  have hσ : (ofZero C Q D ls ν).app ((scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)) =
      𝟙 _ := (congrArg (scaledQuasiIso C Q D ls ν).Q.map h.symm).trans
        ((scaledQuasiIso C Q D ls ν).Q.map_id _)
  refine ⟨fun A => ⟨⟨⟨(ofZero C Q D ls ν).app A⟩, fun f => ?_⟩⟩,
    fun A => ⟨⟨⟨(toZero C Q D ls ν).app A⟩, fun f => ?_⟩⟩⟩
  · have hn := (ofZero C Q D ls ν).naturality f
    rw [hσ] at hn
    exact (Category.id_comp f).symm.trans (hn.symm.trans (Category.id_comp _))
  · have hn := (toZero C Q D ls ν).naturality f
    rw [hτ] at hn
    exact (Category.comp_id f).symm.trans (hn.trans (Category.comp_id _))

/-- An object is zero exactly if its identity factors through zero. -/
theorem isZero_iff_zeroEnd (A : ScaledDerivedCategory C Q D ls ν) :
    IsZero A ↔ (zeroEnd C Q D ls ν).app A = 𝟙 A := by
  refine ⟨fun h => h.eq_of_src _ _, fun h => (isZero_zeroCplx C Q D ls ν).of_iso
    ⟨(toZero C Q D ls ν).app A, (ofZero C Q D ls ν).app A, h,
      (isZero_zeroCplx C Q D ls ν).eq_of_src _ _⟩⟩

/-- A complex with trivial terms gives a zero object. -/
theorem isZero_of_subsingleton (L : Cplx C Q D ls ν)
    (h : ∀ i, Subsingleton (L.obj.X i).obj.carrier) :
    IsZero ((scaledQuasiIso C Q D ls ν).Q.obj L) := by
  rw [isZero_iff_zeroEnd, zeroEnd_Q, ← id_eq_zero_of_subsingleton C Q D ls ν L h]
  exact (scaledQuasiIso C Q D ls ν).Q.map_id _

/-- The shifts send zero to zero. -/
theorem isZero_shift (a t : ℤ) {A : ScaledDerivedCategory C Q D ls ν} (hA : IsZero A) :
    IsZero ((shift C Q D ls ν a t).obj A) :=
  (isZero_of_subsingleton C Q D ls ν ((shiftComplex C Q D ls ν a t).obj (zeroCplx C Q D ls ν))
      fun i => subsingleton_zeroCplx C Q D ls ν (i + t)).of_iso
    ((shift C Q D ls ν a t).mapIso (hA.iso (isZero_zeroCplx C Q D ls ν)))

variable {C Q D ls ν}

/-- A derived tensor product sends zero to zero. -/
theorem isZero_of_isDerivedTensor {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor P K) {A : ScaledDerivedCategory C Q D ls ν} (hA : IsZero A) :
    IsZero (K.obj A) := by
  obtain ⟨_, α, hα⟩ := hK
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let γ : K ⟶ K :=
    { app := fun X => K.map ((zeroEnd C Q D ls ν).app X)
      naturality := fun X Y f => by
        rw [← K.map_comp, ← K.map_comp]
        exact congrArg K.map ((zeroEnd C Q D ls ν).naturality f) }
  let γ' : K ⟶ K :=
    { app := fun X => (zeroEnd C Q D ls' ν').app (K.obj X)
      naturality := fun X Y f => (zeroEnd C Q D ls' ν').naturality (K.map f) }
  have key : γ = γ' := by
    refine Functor.leftDerived_ext (LF := K) (α := α) (W := W) _ _ _ ?_
    ext L
    rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerLeft_app]
    show K.map ((zeroEnd C Q D ls ν).app (W.Q.obj L)) ≫ α.app L =
      (zeroEnd C Q D ls' ν').app (K.obj (W.Q.obj L)) ≫ α.app L
    rw [zeroEnd_Q]
    refine (α.naturality (0 : L ⟶ L)).trans (Eq.trans ?_
      ((zeroEnd C Q D ls' ν').naturality (α.app L)))
    refine congrArg (α.app L ≫ ·) (Eq.trans ?_ (zeroEnd_Q C Q D ls' ν' _).symm)
    exact congrArg W'.Q.map (ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
      (tensorWith P).map_zero (L.obj.X i) (L.obj.X i)))
  rw [isZero_iff_zeroEnd]
  have h := congrArg (fun t : K ⟶ K => t.app A) key
  exact h.symm.trans ((congrArg K.map ((isZero_iff_zeroEnd C Q D ls ν A).1 hA)).trans
    (K.map_id A))

variable (C Q D ls)

/-- The ground field in homological degree `0` is a complex of `C↑`. -/
theorem scaledComplexes_unit :
    scaledComplexes C Q D ls 0 (CochainComplex.zeroDiff fun i : ℤ =>
      if i = 0 then regularZero (form C D) (symmetrizer C D) Q ls
      else GradedModuleCatB.fdZero k _) := by
  refine ⟨-1, 1, fun i j h => ?_⟩
  show (if i = 0 then regularZero (form C D) (symmetrizer C D) Q ls
    else GradedModuleCatB.fdZero k _).obj.deg j = ⊥
  by_cases hi : i = 0
  · rw [if_pos hi]
    refine TensorProductAlgebra.regularZero_deg_of_ne _ _ Q ls ?_
    subst hi
    omega
  · rw [if_neg hi]
    rfl

/-- The family of the complexes without nonzero terms. -/
noncomputable def zeroObj : Cat C Q D ls := fun ν =>
  (scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)

/-- All blocks of it are zero. -/
theorem isZero_zeroObj (ν : Multiset I) : IsZero (zeroObj C Q D ls ν) :=
  isZero_zeroCplx C Q D ls ν

/-- The family with the ground field in the block without black strands and zero in the others. -/
noncomputable def unitObj [DecidableEq I] : Cat C Q D ls := fun ν =>
  if h : ν = 0 then h ▸ (scaledQuasiIso C Q D ls 0).Q.obj ⟨_, scaledComplexes_unit C Q D ls⟩
  else (scaledQuasiIso C Q D ls ν).Q.obj (zeroCplx C Q D ls ν)

/-- It is zero in the blocks with black strands. -/
theorem isZero_unitObj [DecidableEq I] {ν : Multiset I} (h : ν ≠ 0) :
    IsZero (unitObj C Q D ls ν) := by
  rw [unitObj, dif_neg h]
  exact isZero_zeroCplx C Q D ls ν

/-- The ground field is not zero. -/
theorem not_isZero_unitObj [DecidableEq I] : ¬ IsZero (unitObj C Q D ls (0 : Multiset I)) := by
  intro h
  rw [unitObj, dif_pos rfl] at h
  obtain ⟨s⟩ : Nonempty (StendhalTriple ls (0 : Multiset I)) := by
    by_contra hne
    have := (TensorProductAlgebra.algebraMap_zero_bijective Q ls).1.nontrivial
    exact one_ne_zero (α := TensorProductAlgebra Q ls (0 : Multiset I))
      ((TensorProductAlgebra.sum_idem Q ls).symm.trans
        (Finset.sum_eq_zero fun s _ => absurd ⟨s⟩ hne))
  have hz : IsZero ((cohomology C Q D ls s 0 0).obj
      ((scaledQuasiIso C Q D ls 0).Q.obj (zeroCplx C Q D ls 0))) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ 0).1 (ShortComplex.exact_of_isZero_X₂ _
      (ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => Subtype.ext (PUnit.ext x.1 y.1)⟩))
  have h1 := hz.of_iso ((cohomology C Q D ls s 0 0).mapIso (h.iso (isZero_zeroCplx C Q D ls 0)))
  have h2 := (CochainComplex.exactAt_map_zeroDiff_iff (piece C Q D ls s 0) _ 0).1
    ((HomologicalComplex.exactAt_iff_isZero_homology _ 0).2 h1)
  rw [if_pos rfl, ModuleCat.isZero_iff_subsingleton] at h2
  refine TensorProductAlgebra.regularZero_deg_zero_ne_bot (form C D) (symmetrizer C D) Q ls
    ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
  have hs : TensorProductAlgebra.idem Q ls s = 1 := by
    have := StendhalTriple.subsingleton_zero (lam := ls)
    rw [← TensorProductAlgebra.sum_idem Q ls, Fintype.sum_subsingleton _ s]
  have hx' : TensorProductAlgebra.idem Q ls s • x = x := by rw [hs, one_smul]
  exact congrArg Subtype.val (h2.elim
    (⟨x, hx, hx'⟩ : pieceSubspace C Q D ls s 0 (regularZero (form C D) (symmetrizer C D) Q ls))
    (0 : pieceSubspace C Q D ls s 0 (regularZero (form C D) (symmetrizer C D) Q ls)))

variable {C Q D ls}

open RightGradedModuleCat.GradedBimodule in
/-- The derived tensor product with a bimodule without nonzero elements is zero. -/
theorem isDerivedTensor_zero {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
    (P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
    [hP : Subsingleton P.carrier] :
    IsDerivedTensor P ((Functor.const _).obj
      ((scaledQuasiIso C Q D ls' ν').Q.obj (zeroCplx C Q D ls' ν'))) := by
  have hs : Subsingleton (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier) := hP
  have hfin : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier) :=
    inferInstance
  refine ⟨hfin, ?_⟩
  let W := scaledQuasiIso C Q D ls ν
  let W' := scaledQuasiIso C Q D ls' ν'
  let T := termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P)
  have hz : ∀ L, IsZero ((T ⋙ W'.Q).obj L) := fun L =>
    isZero_of_subsingleton C Q D ls' ν' _ fun i => by
      refine ⟨fun x y => ?_⟩
      have h0 : ∀ z : ((T.obj L).obj.X i).obj.carrier, z = 0 := fun z =>
        DFunLike.congr_fun (balanced_ext (f := AddMonoidHom.id _) (g := 0) fun m p => by
          have hp : p = 0 := Subsingleton.elim p 0
          subst hp
          exact map_zero (tmulHom m)) z
      exact (h0 x).trans (h0 y).symm
  let τ : W.Q ⋙ (Functor.const _).obj (W'.Q.obj (zeroCplx C Q D ls' ν')) ≅ T ⋙ W'.Q :=
    NatIso.ofComponents (fun L => (isZero_zeroCplx C Q D ls' ν').iso (hz L))
      fun f => (isZero_zeroCplx C Q D ls' ν').eq_of_src _ _
  exact ⟨τ.hom, Functor.isLeftDerivedFunctor_of_inverts _ _ τ⟩

end FoamCat.Webster
