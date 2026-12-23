import Canon.DerivedGeometry.CotangentSpace
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.SphereClasses
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitAugmentation
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitShiftHomology
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.SuspendedGenerator

/-!
# The suspended module among the cycles of `K ⊕ V[1]` with forms

The cycles of degree zero of `(K ⊕ V[1]) ⊗ Ω(Δ^•)` without base part form a simplicial module
whose products vanish. It receives the suspended module by the forms `v ⊗ ω`, with `ω` the class
of the interval, and so `K ⊕ ΣV` maps to the cycles.

## Main definitions and results

* `LanglandsSpectral.shiftForms`, `LanglandsSpectral.mul_shiftForms_eq_zero`;
* `LanglandsSpectral.shiftSimplicialMap`, with `shiftSimplicialMap_inl` and
  `shiftSimplicialMap_generator`.
-/

universe u

open CategoryTheory Simplicial Opposite TrivSqZeroExt DerivedGeometry

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k) (V : Type u) [AddCommGroup V]
  [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]

/-- The elements of `K` as constant cycles of `(K ⊕ V[1]) ⊗ Ω(Δ^•)`. -/
def shiftScalars (d : SimplexCategoryᵒᵖ) :
    K →+* (cycleAlgebra (squareZeroShift k K V 1)).obj d :=
  (constCycle (S := squareZeroShift k K V 1) d).toRingHom.comp (shiftBaseCycle k K V 1)

/-- The scalars commute with pullback. -/
theorem map_shiftScalars {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) (r : K) :
    ((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom (shiftScalars K V d r) =
      shiftScalars K V e r :=
  cycle_ext _ (formsAlgMap_constForms _ θ _)

/-- The cycles without base part. -/
def shiftPart (d : SimplexCategoryᵒᵖ) :
    Ideal ((cycleAlgebra (squareZeroShift k K V 1)).obj d) :=
  RingHom.ker ((cycleAlgebraMap (squareZeroShiftBase k K V 1)).app d).hom.toRingHom

omit [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V] in
/-- An element less its base part keeps its degree. -/
theorem squareZeroShiftBase_mem {i : ℤ} {a : TrivSqZeroExt K V}
    (ha : a ∈ shiftDeg k K V 1 i) : a - inl a.fst ∈ shiftDeg k K V 1 i :=
  sub_mem ha ⟨ha.1, fun _ => snd_inl V _⟩

/-- **Cycles without base part multiply to zero.** -/
theorem mul_shiftForms_eq_zero {d : SimplexCategoryᵒᵖ} {x y : shiftPart K V d} :
    (x.1 * y.1 : (cycleAlgebra (squareZeroShift k K V 1)).obj d) = 0 := by
  let S := squareZeroShift k K V 1
  let f := CommDGAlgCat.tensorMapLinear (squareZeroShiftBase k K V 1)
    (𝟙 ((polynomialForms k).obj d))
  have key : ∀ a b : CommDGAlgCat.TensorCarrier S ((polynomialForms k).obj d),
      (a - f a) * (b - f b) = 0 := by
    intro a b
    induction a using CommDGAlgCat.tensor_induction with
    | h0 => rw [map_zero, sub_zero, zero_mul]
    | hadd a a' ha ha' => rw [map_add, add_sub_add_comm, add_mul, ha, ha', add_zero]
    | h i j a w ha hw =>
      induction b using CommDGAlgCat.tensor_induction with
      | h0 => rw [map_zero, sub_zero, mul_zero]
      | hadd b b' hb hb' => rw [map_add, add_sub_add_comm, mul_add, hb, hb', add_zero]
      | h p q b w' hb hw' =>
        have hf : ∀ (c : S.obj.carrier) (v : ((polynomialForms k).obj d).obj.carrier),
            CommDGAlgCat.tm c v - f (CommDGAlgCat.tm c v) =
              CommDGAlgCat.tm (c - (squareZeroShiftBase k K V 1).hom.toAlgHom c) v := fun c v => by
          rw [sub_eq_iff_eq_add]
          refine Eq.trans ?_ (congrArg (_ + ·) (CommDGAlgCat.tensorMapLinear_tm _ _ c v).symm)
          show CommDGAlgCat.tm c v = _ + CommDGAlgCat.tm _ v
          rw [← CommDGAlgCat.add_tm, sub_add_cancel]
        rw [hf, hf, CommDGAlgCat.tm_mul _ _ hw (squareZeroShiftBase_mem K V hb)]
        exact (congrArg (_ • CommDGAlgCat.tm · _) (sub_base_mul_sub_base K V a b)).trans
          ((congrArg (_ • ·) (CommDGAlgCat.zero_tm _)).trans (smul_zero _))
  refine Subtype.ext ?_
  have hx : f x.1.1 = 0 := congrArg Subtype.val x.2
  have hy : f y.1.1 = 0 := congrArg Subtype.val y.2
  exact ((congrArg₂ (fun a b => (x.1.1 - a) * (y.1.1 - b)) hx hy).trans
    (congrArg₂ (· * ·) (sub_zero _) (sub_zero _))).symm.trans (key x.1.1 y.1.1)

/-- The scalars act on the cycles without base part. -/
abbrev shiftPartModule (d : SimplexCategoryᵒᵖ) : Module K (shiftPart K V d) :=
  Module.compHom _ (shiftScalars K V d)

attribute [local instance] shiftPartModule

/-- A cycle without base part pulls back to one. -/
theorem map_mem_shiftPart {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    {x : (cycleAlgebra (squareZeroShift k K V 1)).obj d} (hx : x ∈ shiftPart K V d) :
    ((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom x ∈ shiftPart K V e :=
  (NatTrans.naturality_apply (cycleAlgebraMap (squareZeroShiftBase k K V 1)) θ x).trans
    ((congrArg ((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom hx).trans (map_zero _))

/-- The pullback of cycles without base part. -/
def shiftPartMap {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    shiftPart K V d →ₗ[K] shiftPart K V e where
  toFun x := ⟨((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom x.1,
    map_mem_shiftPart K V θ x.2⟩
  map_add' x y := Subtype.ext (map_add ((cycleAlgebra _).map θ).hom x.1 y.1)
  map_smul' r x := Subtype.ext ((map_mul ((cycleAlgebra _).map θ).hom _ x.1).trans
    (congrArg (· * _) (map_shiftScalars K V θ r)))

/-- **The simplicial module of cycles without base part.** -/
def shiftForms : SimplicialObject (ModuleCat.{u} K) where
  obj d := ModuleCat.of K (shiftPart K V d)
  map θ := ModuleCat.ofHom (shiftPartMap K V θ)
  map_id d := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (Functor.map_id_apply (cycleAlgebra (squareZeroShift k K V 1)) d x.1))
  map_comp θ θ' := ModuleCat.hom_ext (LinearMap.ext fun x =>
    Subtype.ext (Functor.map_comp_apply (cycleAlgebra (squareZeroShift k K V 1)) θ θ' x.1))

/-- An element of the module, in the dg algebra. -/
def shiftModuleElt : V →+ (squareZeroShift k K V 1).obj.carrier where
  toFun v := (inr v : TrivSqZeroExt K V)
  map_zero' := inr_zero K
  map_add' := inr_add K

/-- It has degree one. -/
theorem shiftModuleElt_mem (v : V) :
    shiftModuleElt K V v ∈ (squareZeroShift k K V 1).obj.deg 1 :=
  ⟨fun _ => fst_inr K v, fun h => absurd rfl h⟩

/-- The cycle `v ⊗ ω` on the interval. -/
def shiftInterval : V →ₗ[K] (shiftPart K V (op ⦋1⦌)) where
  toFun v := ⟨mkCycle (squareZeroShift k K V 1)
    (formTerm (squareZeroShift k K V 1) 1 (shiftModuleElt K V v) (PolynomialForm.relativeClass k 1))
    (by
      simpa using formTerm_mem (squareZeroShift k K V 1) (shiftModuleElt_mem K V v)
        (PolynomialForm.relativeClass_mem k 1))
    (by
      rw [d_formTerm, PolynomialForm.d_relativeClass, formTerm_zero, add_zero]
      exact CommDGAlgCat.zero_tm (A := squareZeroShift k K V 1)
        (B := (polynomialForms k).obj (op ⦋1⦌)) (PolynomialForm.relativeClass k 1)), Subtype.ext (by
      refine (CommDGAlgCat.tensorMapLinear_tm (squareZeroShiftBase k K V 1) (𝟙 _)
        (shiftModuleElt K V v) _).trans ?_
      refine (congrArg (CommDGAlgCat.tm · _) ?_).trans (CommDGAlgCat.zero_tm _)
      exact (squareZeroShiftBase_apply k K V 1 _).trans
        ((congrArg inl (fst_inr K v)).trans (inl_zero V)))⟩
  map_add' v w := Subtype.ext (Subtype.ext
    ((congrArg (fun a => formTerm (squareZeroShift k K V 1) 1 a (PolynomialForm.relativeClass k 1))
      (map_add (shiftModuleElt K V) v w)).trans
      (CommDGAlgCat.add_tm (B := (polynomialForms k).obj (op ⦋1⦌)) _ _ _)))
  map_smul' r v := Subtype.ext (Subtype.ext (by
    let Ω := (polynomialForms k).obj (op ⦋1⦌)
    let a : (squareZeroShift k K V 1).obj.carrier := (inl r : TrivSqZeroExt K V)
    refine Eq.trans ?_ (CommDGAlgCat.tm_mul a _ (SetLike.one_mem_graded Ω.obj.deg)
      (shiftModuleElt_mem K V v)).symm
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact congrArg₂ (CommDGAlgCat.tm (A := squareZeroShift k K V 1) (B := Ω))
      (inl_mul_inr r v).symm (one_mul (M := Ω.obj.carrier) _).symm))

/-- Its faces vanish. -/
theorem shiftInterval_δ (i : Fin 2) :
    ModuleCat.ofHom (shiftInterval K V) ≫ (shiftForms K V).δ i = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (Subtype.ext ?_))
  refine (formsAlgMap_δ_formTerm _ i _ _).trans ?_
  rw [PolynomialForm.pullback_relativeClass, formTerm_zero]
  rfl

/-- The suspended module among the cycles. -/
def shiftModuleMap : (suspendedModules K).obj (ModuleCat.of K V) ⟶ shiftForms K V :=
  (exists_suspendedLift (V := ModuleCat.of K V) (U := shiftForms K V)
    (ModuleCat.ofHom (shiftInterval K V)) (shiftInterval_δ K V)).choose

/-- It takes the generator to `v ⊗ ω`. -/
theorem shiftModuleMap_generator :
    suspendedGenerator (ModuleCat.of K V) ≫ (shiftModuleMap K V).app _ =
      ModuleCat.ofHom (shiftInterval K V) :=
  (exists_suspendedLift (V := ModuleCat.of K V) (U := shiftForms K V)
    (ModuleCat.ofHom (shiftInterval K V)) (shiftInterval_δ K V)).choose_spec

/-- The map of `K ⊕ ΣV` to the cycles in one dimension. -/
def shiftSimplicialMapAt (d : SimplexCategoryᵒᵖ) :
    TrivSqZeroExt K (((suspendedModules K).obj (ModuleCat.of K V)).obj d) →ₐ[k]
      (cycleAlgebra (squareZeroShift k K V 1)).obj d where
  toFun z := shiftScalars K V d z.fst + (((shiftModuleMap K V).app d).hom z.snd).1
  map_one' := by
    rw [fst_one, snd_one, map_one, map_zero]
    exact add_zero _
  map_zero' := by
    rw [fst_zero, snd_zero, map_zero, map_zero]
    exact add_zero _
  map_add' z w := by
    rw [fst_add, snd_add, map_add, map_add]
    exact add_add_add_comm (shiftScalars K V d z.fst) _ (((shiftModuleMap K V).app d).hom z.snd).1 _
  map_mul' z w := by
    let u := ((shiftModuleMap K V).app d).hom
    have hu : (u (z * w).snd).1 = shiftScalars K V d z.fst * (u w.snd).1 +
        shiftScalars K V d w.fst * (u z.snd).1 := by
      rw [snd_mul, op_smul_eq_smul, map_add, map_smul, map_smul]
      rfl
    rw [hu, fst_mul, map_mul]
    linear_combination -mul_shiftForms_eq_zero K V (x := u z.snd) (y := u w.snd)
  commutes' c := by
    show shiftScalars K V d (inl (algebraMap k K c) : TrivSqZeroExt K _).fst +
      (((shiftModuleMap K V).app d).hom (inl (algebraMap k K c) : TrivSqZeroExt K _).snd).1 = _
    rw [fst_inl, snd_inl, map_zero]
    refine (add_zero _).trans ?_
    refine Eq.trans (congrArg (constCycle d) (Subtype.ext ?_))
      ((constCycle (S := squareZeroShift k K V 1) d).commutes c)
    exact (TrivSqZeroExt.algebraMap_eq_inl' k K V c).symm

/-- **`K ⊕ ΣV` maps to the cycles of `(K ⊕ V[1]) ⊗ Ω(Δ^•)`.** -/
def shiftSimplicialMap :
    (suspendedModules K).obj (ModuleCat.of K V) ⋙ squareZeroOfModule K ⟶
      cycleAlgebra (squareZeroShift k K V 1) where
  app d := CommAlgCat.ofHom (shiftSimplicialMapAt K V d)
  naturality {d e} θ := CommAlgCat.hom_ext (AlgHom.ext fun z => by
    let M := (suspendedModules K).obj (ModuleCat.of K V)
    show shiftScalars K V e (TrivSqZeroExt.map (M.map θ).hom z).fst +
        (((shiftModuleMap K V).app e).hom (TrivSqZeroExt.map (M.map θ).hom z).snd).1 =
      ((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom (shiftScalars K V d z.fst +
        (((shiftModuleMap K V).app d).hom z.snd).1)
    refine Eq.trans ?_ (((congrArg (· + _) (map_shiftScalars K V θ _).symm).trans
      (map_add ((cycleAlgebra (squareZeroShift k K V 1)).map θ).hom _ _).symm))
    exact congrArg₂ (· + ·) (congrArg (shiftScalars K V e) (fst_map (M.map θ).hom z))
      ((congrArg (fun m => (((shiftModuleMap K V).app e).hom m).1)
        (snd_map (M.map θ).hom z)).trans
        (congrArg Subtype.val (NatTrans.naturality_apply (shiftModuleMap K V) θ
          (TrivSqZeroExt.snd z)))))

/-- The map on `K`. -/
theorem shiftSimplicialMap_inl (d : SimplexCategoryᵒᵖ) (r : K) :
    ((shiftSimplicialMap K V).app d).hom (inl r : TrivSqZeroExt K _) = shiftScalars K V d r := by
  show shiftScalars K V d (inl r : TrivSqZeroExt K _).fst + (((shiftModuleMap K V).app d).hom
    (inl r : TrivSqZeroExt K _).snd).1 = _
  rw [fst_inl, snd_inl, map_zero]
  exact add_zero _

/-- The map on the generator. -/
theorem shiftSimplicialMap_generator (v : V) :
    ((shiftSimplicialMap K V).app _).hom
        (inr ((suspendedGenerator (ModuleCat.of K V)).hom v) : TrivSqZeroExt K _) =
      (shiftInterval K V v).1 := by
  show shiftScalars K V _ (inr _ : TrivSqZeroExt K _).fst + (((shiftModuleMap K V).app _).hom
    (inr _ : TrivSqZeroExt K _).snd).1 = _
  rw [fst_inr, snd_inr, map_zero]
  exact (zero_add _).trans (congrArg Subtype.val congr($(shiftModuleMap_generator K V) v))

end LanglandsSpectral

end
