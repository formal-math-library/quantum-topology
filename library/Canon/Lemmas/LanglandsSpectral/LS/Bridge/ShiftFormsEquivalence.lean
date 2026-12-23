import Canon.Lemmas.DerivedGeometry.AnimatedDG.MoorePoints.Points
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PolynomialCycles
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftForms

/-!
# `K ⊕ ΣV` and the cycles of `K ⊕ V[1]` with forms

The map of `K ⊕ ΣV` to the cycles of degree zero of `(K ⊕ V[1]) ⊗ Ω(Δ^•)` lies over `K` and is
bijective on homotopy.

## Main results

* `LanglandsSpectral.shiftSimplicialMap_augment`;
* `LanglandsSpectral.isMooreEquivalence_shiftSimplicialMap`.
-/

universe u

open CategoryTheory Simplicial Opposite TrivSqZeroExt TensorProduct DirectSum DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra
  shiftPartModule

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- An element of `K` as a cycle of degree zero. -/
def algebraCycle : K →ₐ[k] CommDGAlgCat.zeroCycles (CommDGAlgCat.ofAlgebra k K) :=
  AlgHom.codRestrict (AlgHom.id k K) (CommDGAlgCat.zeroCycles (CommDGAlgCat.ofAlgebra k K))
    fun r => ⟨CommDGAlgCat.mem_degreeZeroDeg_zero r, rfl⟩

/-- The constants, as a map of simplicial algebras. -/
def constantCycles : constantSimplicialAlgebra K ⟶ cycleAlgebra (CommDGAlgCat.ofAlgebra k K) where
  app d := CommAlgCat.ofHom ((constCycle d).comp (algebraCycle K))
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun r =>
    (cycle_ext (CommDGAlgCat.ofAlgebra k K)
      (formsAlgMap_constForms (CommDGAlgCat.ofAlgebra k K) θ
        (r : (CommDGAlgCat.ofAlgebra k K).obj.carrier)).symm))

/-- They are all the cycles. -/
theorem bijective_constantCycles [Algebra ℚ k] (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((constantCycles K).app d).hom :=
  show Function.Bijective (constCycle (S := CommDGAlgCat.ofAlgebra k K) d ∘ algebraCycle K) from
    (bijective_constCycle_ofAlgebra K d).comp
      ⟨fun _ _ h => congrArg Subtype.val h, fun z => ⟨z.1, rfl⟩⟩

variable (V : Type u) [AddCommGroup V]
  [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]

/-- The augmentation forgets the module first. -/
theorem squareZeroShiftBase_splitAugment :
    squareZeroShiftBase k K V 1 ≫ splitAugment k K V 1 = splitAugment k K V 1 :=
  DerivedGeometry.hom_ext_apply fun x => fst_inl V (TrivSqZeroExt.fst (R := K) (M := V) x)

/-- The augmentation kills the cycles without base part. -/
theorem augment_shiftPart {d : SimplexCategoryᵒᵖ} (x : shiftPart K V d) :
    ((cycleAlgebraMap (splitAugment k K V 1)).app d).hom x.1 = 0 := by
  have h := congr(((cycleAlgebraMap $(squareZeroShiftBase_splitAugment K V)).app d).hom x.1)
  rw [cycleAlgebraMap_comp] at h
  let a := cycleAlgebraMap (splitAugment k K V 1)
  exact h.symm.trans ((congrArg (a.app d).hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))

/-- The augmentation of a scalar. -/
theorem augment_shiftScalars (d : SimplexCategoryᵒᵖ) (r : K) :
    ((cycleAlgebraMap (splitAugment k K V 1)).app d).hom (shiftScalars K V d r) =
      ((constantCycles K).app d).hom r := by
  refine Subtype.ext ((CommDGAlgCat.tensorMapLinear_tm (splitAugment k K V 1) (𝟙 _) _ _).trans ?_)
  exact congrArg (fun c : (CommDGAlgCat.ofAlgebra k K).obj.carrier => CommDGAlgCat.tm c _)
    (fst_inl V r)

/-- **The map lies over `K`.** -/
theorem shiftSimplicialMap_augment :
    shiftSimplicialMap K V ≫ cycleAlgebraMap (splitAugment k K V 1) =
      (simplicialAugmentation K).app ((suspendedModules K).obj (ModuleCat.of K V)) ≫
        constantCycles K :=
  NatTrans.ext (funext fun d => CommAlgCat.hom_ext (AlgHom.ext fun z => by
    show ((cycleAlgebraMap (splitAugment k K V 1)).app d).hom (shiftScalars K V d
      (TrivSqZeroExt.fst z) + (((shiftModuleMap K V).app d).hom (TrivSqZeroExt.snd z)).1) = _
    refine (map_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) (augment_shiftScalars K V d _) (augment_shiftPart K V _)).trans ?_
    exact add_zero _))

variable [Algebra ℚ k]

/-- A scalar whose cycle on the point is null is zero. -/
theorem eq_zero_of_shiftScalars_null {n : ℕ} {r : K}
    (y : (cycleAlgebra (squareZeroShift k K V 1)).obj (op ⦋n + 1⦌))
    (h₀ : ((cycleAlgebra (squareZeroShift k K V 1)).δ 0).hom y = shiftScalars K V (op ⦋n⦌) r)
    (h₁ : ((cycleAlgebra (squareZeroShift k K V 1)).δ 1).hom y = 0) : r = 0 := by
  let a := cycleAlgebraMap (splitAugment k K V 1)
  obtain ⟨c, hc⟩ := (bijective_constantCycles K (op ⦋n + 1⦌)).2 ((a.app _).hom y)
  have hface : ∀ i : Fin (n + 2), ((constantCycles K).app (op ⦋n⦌)).hom c =
      (a.app _).hom (((cycleAlgebra (squareZeroShift k K V 1)).δ i).hom y) := fun i =>
    ((NatTrans.naturality_apply (constantCycles K) (SimplexCategory.δ i).op c).trans
      (congrArg ((cycleAlgebra (CommDGAlgCat.ofAlgebra k K)).δ i).hom hc)).trans
      (NatTrans.naturality_apply a (SimplexCategory.δ i).op y).symm
  have hc₀ : c = r := (bijective_constantCycles K (op ⦋n⦌)).1 ((hface 0).trans
    ((congrArg (a.app _).hom h₀).trans (augment_shiftScalars K V _ r)))
  refine hc₀.symm.trans ((bijective_constantCycles K (op ⦋n⦌)).1 ?_)
  exact (hface 1).trans ((congrArg (a.app _).hom h₁).trans ((map_zero _).trans (map_zero _).symm))

/-- A null multiple of the class of the interval vanishes. -/
theorem eq_zero_of_shiftInterval_null {v : V}
    (y : (cycleAlgebra (squareZeroShift k K V 1)).obj (op ⦋2⦌))
    (h₀ : ((cycleAlgebra (squareZeroShift k K V 1)).δ 0).hom y = (shiftInterval K V v).1)
    (hy : ∀ j : Fin 3, j ≠ 0 → ((cycleAlgebra (squareZeroShift k K V 1)).δ j).hom y = 0) :
    v = 0 := by
  let S := squareZeroShift k K V 1
  let x := formsCoefficients S 2 (cycleVal S y)
  obtain ⟨w, hw, e⟩ := PolynomialForm.exists_horn_kernel_primitive
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d (0 : Fin 3) (x := x)
    (fun j hj => (formsCoefficients_δ S j _).symm.trans
      ((congrArg (formsCoefficients S 1) (congrArg (cycleVal S) (hy j hj))).trans (map_zero _)))
    ((formsCoefficients_d S _).symm.trans
      ((congrArg (formsCoefficients S 2) (d_cycleVal S y)).trans (map_zero _)))
  have e₁ : shiftModuleElt K V v ⊗ₜ[k] PolynomialForm.relativeClass k 1 =
      PolynomialForm.tensorD (CommDGAlgCat.degreeSign S) S.obj.d
        (LinearMap.lTensor S.obj.carrier
          (PolynomialForm.pullback (k := k) (Fin.succAbove 0)).toLinearMap w) := by
    refine Eq.trans ?_ (PolynomialForm.lTensor_pullback_tensorD _ w)
    rw [← e]
    refine Eq.trans ?_ (formsCoefficients_δ S 0 (cycleVal S y))
    exact (formsCoefficients_formTerm S 1 _ _).symm.trans
      (congrArg (formsCoefficients S 1) (congrArg (cycleVal S) h₀).symm)
  obtain ⟨b, hb⟩ := PolynomialForm.exists_primitive_of_class CommDGAlgCat.degreeSign_degreeSign
    CommDGAlgCat.degreeSign_d S.obj.d_d rfl (PolynomialForm.hasNoFaces_face_zero hw) e₁
  exact ((snd_inr K v).symm.trans (congrArg (TrivSqZeroExt.snd (R := K) (M := V)) hb)).trans
    TrivSqZeroExt.snd_zero

omit [Algebra ℚ k] in
/-- A simplex without faces of positive dimension has no base part. -/
theorem fst_eq_zero_of_faces {M : SimplicialObject (ModuleCat.{u} K)} {n : ℕ}
    (a : (M ⋙ squareZeroOfModule K) _⦋n + 1⦌)
    (ha : ∀ i, (SimplicialObject.δ (M ⋙ squareZeroOfModule K) i).hom a = 0) :
    TrivSqZeroExt.fst a = (0 : K) :=
  (fst_map _ _).symm.trans ((congrArg TrivSqZeroExt.fst (ha 0)).trans TrivSqZeroExt.fst_zero)

/-- Cycles without faces are, up to null ones, multiples of the class. -/
theorem exists_formTerm_null {n : ℕ}
    (b : (additiveGroups (cycleAlgebra (squareZeroShift k K V 1))) _⦋n⦌)
    (hb : HasNoFaces b) :
    ∃ c ∈ (squareZeroShift k K V 1).obj.deg (n : ℤ),
      ∀ z : (additiveGroups (cycleAlgebra (squareZeroShift k K V 1))) _⦋n⦌,
        cycleVal (squareZeroShift k K V 1) z =
            formTerm (squareZeroShift k K V 1) n c (PolynomialForm.relativeClass k n) →
          IsMooreNull (b - z) := by
  let S := squareZeroShift k K V 1
  let bc : (cycleSpace S).obj (op ⦋n⦌) := b
  have hno : HasNoFaces (A := PolynomialForm.formsTensor k S.obj.carrier)
      (formsCoefficients S n (cycleVal S bc)) := by
    cases n with
    | zero => trivial
    | succ m => exact (hasNoFaces_formsCoefficients_iff _).2 fun l => congrArg (cycleVal S) (hb l)
  obtain ⟨c, w, -, hw, e⟩ := PolynomialForm.exists_class_add_boundary
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d hno
    ((formsCoefficients_d S _).symm.trans
      ((congrArg (formsCoefficients S n) (d_cycleVal S bc)).trans (map_zero _)))
  obtain ⟨v, hv, hv₀, hvj⟩ := exists_faceZero_preimage_degreeOne hw
  have er : cycleVal S bc = formTerm S n c (PolynomialForm.relativeClass k n) +
      (formsAlg S (op ⦋n⦌)).d ((formsCoefficients S n).symm w) := by
    refine (formsCoefficients S n).injective ?_
    rw [e, map_add, formsCoefficients_formTerm, formsCoefficients_d, LinearEquiv.apply_symm_apply]
  have e' := eq_formTerm_relativeClass_add (cycleVal_mem S bc) er
  refine ⟨_, (decompose S.obj.deg c (n : ℤ)).2, fun z hz => ?_⟩
  refine ⟨degreeOneD S _ ⟨v, hv⟩, cycle_ext S ?_, fun j hj => cycle_ext S ?_⟩
  · show (formsAlgMap S _).toAlgHom ((formsAlg S _).d v) = cycleVal S bc - cycleVal S z
    rw [(formsAlgMap S _).map_d, hv₀, hz, e', add_sub_cancel_left]
  · show (formsAlgMap S _).toAlgHom ((formsAlg S _).d v) = 0
    rw [(formsAlgMap S _).map_d, hvj j hj, map_zero]

/-- **The map is bijective on homotopy.** -/
theorem isMooreEquivalence_shiftSimplicialMap :
    IsMooreEquivalence (algebraGroupMap (shiftSimplicialMap K V)) where
  injective n := by
    let M := (suspendedModules K).obj (ModuleCat.of K V)
    match n with
    | 0 =>
      rintro a - ⟨y, hy₀, hy⟩
      have := subsingleton_suspendedModules_zero (ModuleCat.of K V)
      let z : TrivSqZeroExt K (M _⦋0⦌) := a
      have hz : z = inl z.fst := TrivSqZeroExt.ext (fst_inl _ _).symm (Subsingleton.elim _ _)
      have hfst := eq_zero_of_shiftScalars_null K V (n := 0) y
        (hy₀.trans ((congrArg ((shiftSimplicialMap K V).app _).hom hz).trans
          (shiftSimplicialMap_inl K V _ _))) (hy 1 (by decide))
      have : a = 0 := (hz.trans (congrArg inl hfst)).trans (inl_zero _)
      exact this ▸ IsMooreNull.zero
    | 1 =>
      rintro a ha ⟨y, hy₀, hy⟩
      let z : TrivSqZeroExt K (M _⦋1⦌) := a
      obtain ⟨v, hv⟩ := exists_suspendedGenerator_eq (ModuleCat.of K V) z.snd
        ((snd_map (M.δ 1).hom z).symm.trans
          ((congrArg TrivSqZeroExt.snd (ha 1)).trans TrivSqZeroExt.snd_zero))
      have hz : z = inr ((suspendedGenerator (ModuleCat.of K V)).hom v) :=
        TrivSqZeroExt.ext ((fst_eq_zero_of_faces K a ha).trans (fst_inr _ _).symm)
          (hv.symm.trans (snd_inr _ _).symm)
      have hv0 := eq_zero_of_shiftInterval_null K V y
        (hy₀.trans ((congrArg ((shiftSimplicialMap K V).app _).hom hz).trans
          (shiftSimplicialMap_generator K V v))) hy
      have : a = 0 := by
        refine hz.trans ?_
        rw [hv0]
        exact (congrArg inr (map_zero _)).trans (inr_zero _)
      exact this ▸ IsMooreNull.zero
    | m + 2 =>
      intro a ha _
      let z : TrivSqZeroExt K (M _⦋m + 2⦌) := a
      have hs : z.snd = 0 := eq_zero_of_forall_δ_succ_eq_zero _ m _ fun i =>
        (snd_map (M.δ i.succ).hom z).symm.trans
          ((congrArg TrivSqZeroExt.snd (ha i.succ)).trans TrivSqZeroExt.snd_zero)
      have : a = 0 := TrivSqZeroExt.ext (x := z) ((fst_eq_zero_of_faces K a ha).trans
        TrivSqZeroExt.fst_zero.symm) (hs.trans TrivSqZeroExt.snd_zero.symm)
      exact this ▸ IsMooreNull.zero
  surjective n := by
    let M := (suspendedModules K).obj (ModuleCat.of K V)
    match n with
    | 0 =>
      intro b hb
      obtain ⟨c, hc, hnull⟩ := exists_formTerm_null K V b hb
      let z : TrivSqZeroExt K V := c
      refine ⟨(inl z.fst : TrivSqZeroExt K (M _⦋0⦌)), trivial, hnull _ ?_⟩
      refine (congrArg (cycleVal _) (shiftSimplicialMap_inl K V _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (formTerm _ 0 c) (PolynomialForm.relativeClass_zero k).symm)
      exact congrArg (constForms (squareZeroShift k K V 1) (op ⦋0⦌))
        (TrivSqZeroExt.ext (y := z) (fst_inl _ _) ((snd_inl _ _).trans (hc.2 (by simp)).symm))
    | 1 =>
      intro b hb
      obtain ⟨c, hc, hnull⟩ := exists_formTerm_null K V b hb
      let z : TrivSqZeroExt K V := c
      refine ⟨(inr ((suspendedGenerator (ModuleCat.of K V)).hom z.snd) :
        TrivSqZeroExt K (M _⦋1⦌)), fun i => ?_, hnull _ ?_⟩
      · exact (TrivSqZeroExt.map_inr (M.δ i).hom _).trans ((congrArg inr
          congr($(suspendedGenerator_δ (ModuleCat.of K V) i) z.snd)).trans (inr_zero _))
      · refine (congrArg (cycleVal _) (shiftSimplicialMap_generator K V _)).trans ?_
        exact congrArg (formTerm (squareZeroShift k K V 1) 1 ·
            (PolynomialForm.relativeClass k 1))
          (TrivSqZeroExt.ext (y := z) ((fst_inr _ _).trans (hc.1 (by simp)).symm) (snd_inr _ _))
    | m + 2 =>
      intro b hb
      obtain ⟨c, hc, hnull⟩ := exists_formTerm_null K V b hb
      refine ⟨0, fun i => map_zero _, hnull _ ?_⟩
      have : c = 0 := TrivSqZeroExt.ext (x := (c : TrivSqZeroExt K V))
        ((hc.1 (by omega)).trans TrivSqZeroExt.fst_zero.symm)
        ((hc.2 (by omega)).trans TrivSqZeroExt.snd_zero.symm)
      rw [this, map_zero]
      exact (CommDGAlgCat.zero_tm (A := squareZeroShift k K V 1)
        (B := (polynomialForms k).obj (op ⦋m + 2⦌)) _).symm

end LanglandsSpectral

end
