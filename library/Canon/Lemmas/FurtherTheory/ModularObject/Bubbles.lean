/-
The ribbon object of a ribbon category together with the values of its bubbles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Category.Numerics
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Assembly
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit

/-!
# The bubbles of the ribbon object of a ribbon category

A ribbon category, finite semisimple and with simple objects of non-zero dimension, gives a ribbon
object in the finite semisimple linear categories, for every normalisation `ν` of the trace.  It
comes here with the values of its 2-cells on the simple objects: a bubble acts by a sum of weights,
and `μ†` followed by `μ` counts the morphisms to the unit object.  No form need be non-degenerate.

* `FurtherTheory.ModularObject.exists_trace`: the normalised trace.
* `FurtherTheory.ModularObject.exists_isRibbon_bubble`: the cells of the category as a ribbon
  object, with these values.
* `FurtherTheory.ModularObject.exists_ribbonObject`: the same for a category, without its cells.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple TensorCat Module
open scoped CategoryTheory.Prod

namespace FurtherTheory

namespace ModularObject

open BordismPresentation BordismPresentation.ModularObjectOfCategory
open BordismPresentation.RibbonWeights FinSemisimpleLinCat DeligneSymMonBicat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- The trace of a twist, normalised by `ν`, is non-degenerate when the weights of the simple
objects are not zero. -/
theorem exists_trace {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsMultifusion k C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (UnitFactor C)] (θ : 𝟭 C ≅ 𝟭 C) (ν : UnitFactor C → k)
    (hw : ∀ i : TensorCat.SimpleClass C, weight k θ ν i.out ≠ 0) :
    ∃ t : LinearTrace k C, ∀ (x : C) (f : x ⟶ x),
      t.tr x f = normalisedScalar k ν (ribbonTrace θ f) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  let tr : ∀ x : C, (x ⟶ x) →ₗ[k] k := fun x =>
    { toFun := fun f => normalisedScalar k ν (ribbonTrace θ f)
      map_add' := fun f g => by rw [ribbonTrace_add, map_add]
      map_smul' := fun a f => by rw [ribbonTrace_smul, map_smul, RingHom.id_apply] }
  have hsimple : ∀ (c d : TensorCat.SimpleClass C) (w : d.out ⟶ c.out),
      (∀ v : c.out ⟶ d.out, tr c.out (v ≫ w) = 0) → w = 0 := by
    intro c d w htr
    by_cases hcd : d = c
    · subst hcd
      obtain ⟨a, rfl⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k d.out inferInstance w
      have h := htr (𝟙 _)
      rw [Category.id_comp, map_smul, smul_eq_mul] at h
      rw [(mul_eq_zero.1 h).resolve_right (hw d), zero_smul]
    · exact TensorCat.SimpleClass.homOrthogonal_out.eq_zero hcd w
  refine ⟨⟨tr, fun f g => congrArg (normalisedScalar k ν) (ribbonTrace_comm θ f g),
    fun {x y} g hg => ?_⟩, fun x f => rfl⟩
  obtain ⟨X⟩ := nonempty_decomposition_out k (C := C) x
  obtain ⟨Y⟩ := nonempty_decomposition_out k (C := C) y
  have h0 : ∀ a b, Y.ι b ≫ g ≫ X.π a = 0 := fun a b => hsimple _ _ _ fun v =>
    ((congrArg (normalisedScalar k ν) (by
      rw [Category.assoc, Category.assoc, ribbonTrace_comm θ (X.π a)]
      simp only [Category.assoc])).trans (hg (X.π a ≫ v ≫ Y.ι b)))
  have h1 : g = ∑ a, ∑ b, Y.π b ≫ (Y.ι b ≫ g ≫ X.π a) ≫ X.ι a := by
    conv_lhs => rw [← Category.comp_id g, ← X.total, ← Category.id_comp g, ← Y.total]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [h1]
  simp [h0]

/-- When the unit object is simple, the weight of an object is its dimension divided by the
normalisation. -/
theorem weight_eq_mul_ribbonScalarDim {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] [BraidedCategory C] [RightRigidCategory C]
    [Fintype (UnitFactor C)] (θ : 𝟭 C ≅ 𝟭 C) (ν : k) (X : C) :
    weight k θ (fun _ => ν) X = ν⁻¹ * ribbonScalarDim k θ X := by
  have := IsFusion.simple_unit k C
  let _ := UnitFactor.uniqueOfSimpleUnit (C := C)
  change ∑ s : UnitFactor C, ν⁻¹ * s.scalar k (ribbonDim θ X) = _
  rw [Fintype.sum_unique, UnitFactor.scalar_eq_endScalar]
  rfl

variable {V : DeligneSymMonBicat.{w, v, u} k} {A : FinSemisimpleLinCat.{w, v, u} k}
  [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A] [IsMultifusion k A.carrier]
  [Fintype (TensorCat.SimpleClass A.carrier)]

omit [BraidedCategory A] [RightRigidCategory A] [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- Cells on the identity with equal scalars at the simple objects are equal. -/
theorem cell_ext {a b : 𝟙 A ⟶ 𝟙 A} (h : cellScalar a = cellScalar b) : a = b := by
  have hgen : GeneratesSummands fun i : TensorCat.SimpleClass A.carrier => i.out := fun x => by
    obtain ⟨d⟩ := nonempty_decomposition_out k (C := A.carrier) x
    exact ⟨d.n, d.idx, d.π, d.ι, d.total⟩
  refine hgen.natTrans_ext (F := 𝟭 A.carrier) (F' := 𝟭 A.carrier) fun i => ?_
  change (NatTrans.app a i.out : i.out ⟶ i.out) = NatTrans.app b i.out
  rw [app_out a i, app_out b i, h]

omit [IsAlgClosed k] [MonoidalCategory A] [BraidedCategory A] [RightRigidCategory A]
  [IsMultifusion k A.carrier] [Fintype (TensorCat.SimpleClass A.carrier)] in
/-- The identity cell has scalar one at every simple object. -/
theorem cellScalar_id : cellScalar (𝟙 (𝟙 A)) = fun _ : TensorCat.SimpleClass A.carrier => (1 : k) :=
  funext fun i => endScalar_id k (TensorCat.SimpleClass.id_out_ne_zero i)

variable [Fintype (UnitFactor A.carrier)] (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- A ribbon category gives, for every normalisation with non-zero weights and for suitable
adjoints and traces, a ribbon object, in which a bubble acts on a simple object by the sum
`bubbleSum` divided by the weight of the object, and `unitLoop`, which is `μ†` followed by `μ`, by
the number of morphisms to the unit object divided by this weight. -/
theorem exists_isRibbon_bubble (hθ : IsRibbon θ) (ν : UnitFactor A.carrier → k)
    (hw : ∀ i : TensorCat.SimpleClass A.carrier, weight k θ ν i.out ≠ 0) :
    ∃ (Δ : A ⟶ V.monoidal.tensorObj A A) (cap : A ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
      (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier),
      (data K θ adjm adje tA t₂ t₁).IsRibbon ∧
        (∀ (a b : 𝟙 A ⟶ 𝟙 A) (l : TensorCat.SimpleClass A.carrier),
          cellScalar ((data K θ adjm adje tA t₂ t₁).bubble a b) l * weight k θ ν l.out =
            bubbleSum k θ ν (cellScalar a) (cellScalar b) l) ∧
        ∀ l : TensorCat.SimpleClass A.carrier,
          cellScalar (unitLoop K adje tA t₁) l * weight k θ ν l.out =
            (finrank k (l.out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) : k) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := A.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := A.carrier)
  have := IsLocallyFinite.hasKernels k A.carrier
  obtain ⟨Δ, ⟨adjm⟩⟩ := exists_rightAdjoint K.m
  obtain ⟨cap, ⟨adje⟩⟩ := exists_rightAdjoint K.e
  obtain ⟨tA, htA⟩ := exists_trace (k := k) (C := A.carrier) θ ν hw
  obtain ⟨t₂, ht₂⟩ := LinearTrace.exists_product V.box tA tA
  obtain ⟨t₁, ht₁⟩ := LinearTrace.exists_unit V
  have hbubble : ∀ (a b : 𝟙 A ⟶ 𝟙 A) (l : TensorCat.SimpleClass A.carrier),
      cellScalar (bubbleCell K adjm tA t₂ a b) l * weight k θ ν l.out =
        bubbleSum k θ ν (cellScalar a) (cellScalar b) l := fun a b l => by
    have hs : ∀ (i : TensorCat.SimpleClass A.carrier) (f : i.out ⟶ i.out),
        ∃ c : k, f = c • 𝟙 i.out :=
      fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f
    have hd := fun x : A => nonempty_decomposition_out k (C := A.carrier) x
    have hw' : ∀ i : TensorCat.SimpleClass A.carrier, tA.tr i.out (𝟙 i.out) ≠ 0 := fun i => by
      rw [htA]
      exact hw i
    refine (tr_app_out tA ν htA _ l).symm.trans ((tr_bubble K adjm tA t₂ a b l.out).trans ?_)
    rw [LinearTrace.tr_app_pure_eq_sum V.box tA tA t₂ ht₂ TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out hs hs hd hd hw' hw'
      (fun Z => (NatTrans.app (productCell V a b) Z : Z ⟶ Z))
      (fun Z Z' f => NatTrans.naturality (productCell V a b) f) (Δ.functor.obj l.out),
      bubbleSum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [app_productCell_pure, ← finrank_adjunction adjm]
    refine (congrArg (fun n => n * _) (ht₂ _ _)).trans ?_
    rw [tr_app_out tA ν htA, tr_app_out tA ν htA,
      (Linear.homCongr k (K.μ i.out j.out).symm (Iso.refl l.out)).finrank_eq]
    ring
  have hloop : ∀ l : TensorCat.SimpleClass A.carrier,
      cellScalar (unitLoop K adje tA t₁) l * weight k θ ν l.out =
        (finrank k (l.out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) : k) := fun l =>
    (tr_app_out tA ν htA _ l).symm.trans (tr_unitLoop K adje tA t₁ ht₁ l.out)
  have hunit : ∀ l, bubbleSum k θ ν (cellScalar (unitLoop K adje tA t₁))
      (cellScalar (𝟙 (𝟙 A))) l = weight k θ ν l.out := fun l => by
    rw [cellScalar_id]
    exact bubble_unit k θ ν _ (fun i => by rw [mul_comm, hloop]) l
  have hone : ∀ l : TensorCat.SimpleClass A.carrier,
      weight k θ ν l.out = cellScalar (𝟙 (𝟙 A)) l * weight k θ ν l.out := fun l => by
    rw [cellScalar_id, one_mul]
  have hpiv : (data K θ adjm adje tA t₂ t₁).PivotalityLaw :=
    ⟨cell_ext (A := A) (funext fun l => mul_right_cancel₀ (hw l)
        ((hbubble _ _ l).trans ((hunit l).trans (hone l)))),
      cell_ext (A := A) (funext fun l => mul_right_cancel₀ (hw l)
        ((hbubble _ _ l).trans ((bubbleSum_comm k θ ν _ _ l).trans ((hunit l).trans (hone l)))))⟩
  have hbal : ∀ x y : A, NatTrans.app (twistCell θ).hom (MonoidalCategoryStruct.tensorObj x y) =
      (β_ x y).hom ≫ (β_ y x).hom ≫ MonoidalCategoryStruct.tensorHom
        (NatTrans.app (twistCell θ).hom x) (NatTrans.app (twistCell θ).hom y) :=
    fun x y => hθ.1 x y
  exact ⟨Δ, cap, adjm, adje, tA, t₂, t₁,
    isRibbon_of_laws K.pentagonLaw K.triangleLaw K.hexagonLaw K.hexagonLaw'
      (K.balanceLaw (twistCell θ) hbal) (K.twistUnitLaw (twistCell θ) hbal)
      (rigidityLaw K θ adjm adje tA t₂ t₁ hθ.1 (RibbonWeights.normalisedScalar k ν) htA ht₂)
      (ribbonLaw K θ adjm adje tA t₂ t₁ hθ) (biadjointLaw K θ adjm adje tA t₂ t₁) hpiv,
    hbubble, hloop⟩

omit [RightRigidCategory A] [Fintype (TensorCat.SimpleClass A.carrier)]
  [Fintype (UnitFactor A.carrier)] in
/-- When the unit object is simple, the anomaly is the identity exactly when the bubble of the
twist has scalar one at the unit object. -/
theorem anomaly_eq_id_iff [MonoidalPreadditive A.carrier] [MonoidalLinear k A.carrier]
    {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
    (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
    (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
    (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier) {i : TensorCat.SimpleClass A.carrier}
    (e : i.out ≅ MonoidalCategoryStruct.tensorUnit A.carrier) :
    (data K θ adjm adje tA t₂ t₁).anomaly = 𝟙 _ ↔
      cellScalar (bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))) i = 1 := by
  refine ⟨fun h => ?_, fun h => anomaly_eq_id_of_app_unit K adjm adje tA t₂ t₁ ?_⟩
  · have hi : finrank k (i.out ⟶ MonoidalCategoryStruct.tensorUnit A.carrier) ≠ 0 := by
      rw [(Linear.homCongr k (Iso.refl i.out) e.symm).finrank_eq]
      have := IsLocallyFinite.finite_hom (k := k) i.out i.out
      exact (finrank_pos_iff_exists_ne_zero.2
        ⟨𝟙 i.out, TensorCat.SimpleClass.id_out_ne_zero i⟩).ne'
    obtain ⟨s, rfl⟩ := FactorScalars.exists_eq_unitClass k hi
    exact CategoryOfModularObject.cellScalar_unitClass_of_anomaly K adje _ h s
  · let c := bubbleCell K adjm tA t₂ (twistCell θ).hom (𝟙 (𝟙 A))
    have h1 : (NatTrans.app c i.out : i.out ⟶ i.out) ≫ e.hom =
        e.hom ≫ (NatTrans.app c (MonoidalCategoryStruct.tensorUnit A.carrier) :
          MonoidalCategoryStruct.tensorUnit A.carrier ⟶
            MonoidalCategoryStruct.tensorUnit A.carrier) := (NatTrans.naturality c e.hom).symm
    rw [app_out c, h, one_smul] at h1
    exact (cancel_epi e.hom).1
      (h1.symm.trans ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- A multifusion category as an object of the finite semisimple linear categories. -/
noncomputable def ofMultifusion (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultifusion k C] :
    FinSemisimpleLinCat.{w, v, u} k :=
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  { carrier := C
    homFinite := ⟨hfin⟩
    finiteSemisimple := isFiniteSemisimpleCategory_of_family hfin
      TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.id_out_ne_zero
      (fun i f => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance f)
      fun X => TensorCat.nonempty_decomposition_out k (C := C) X }

/-- Every ribbon category `C`, finite semisimple and with simple objects of non-zero weight, gives a
ribbon object in the finite semisimple linear categories.  A 2-cell on its identity is given by its
scalars on the simple objects of `C`.  These are the twists of `C` for `θ`, sums of weights for a
bubble, and numbers of morphisms to the unit object for `μ†` followed by `μ`.  When the unit object
is simple, Anomaly-freeness can be read on it. -/
theorem exists_ribbonObject (V : DeligneSymMonBicat.{w, v, u} k) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultifusion k C] [BraidedCategory C]
    [RightRigidCategory C] [Fintype (TensorCat.SimpleClass C)] [Fintype (UnitFactor C)]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (ν : UnitFactor C → k)
    (hw : ∀ i : TensorCat.SimpleClass C, weight k θ ν i.out ≠ 0) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat)
      (scalar : (𝟙 D.obj ⟶ 𝟙 D.obj) → TensorCat.SimpleClass C → k),
      D.IsRibbon ∧ Function.Injective scalar ∧ scalar (𝟙 _) = 1 ∧
      (∀ a b, scalar (a ≫ b) = scalar a * scalar b) ∧
      (scalar D.twist.hom = fun i => twistScalar k θ i.out) ∧
      (∀ a b l, scalar (D.bubble a b) l * weight k θ ν l.out =
        bubbleSum k θ ν (scalar a) (scalar b) l) ∧
      (∀ l, scalar (D.muDagger ≫ D.mu) l * weight k θ ν l.out =
        (finrank k (l.out ⟶ MonoidalCategoryStruct.tensorUnit C) : k)) ∧
      ∀ i : TensorCat.SimpleClass C, Nonempty (i.out ≅ MonoidalCategoryStruct.tensorUnit C) →
        (D.anomaly = 𝟙 _ ↔ scalar (D.bubble D.twist.hom (𝟙 _)) i = 1) := by
  let A := ofMultifusion k C
  let _ : MonoidalCategory A.carrier := (inferInstance : MonoidalCategory C)
  let _ : BraidedCategory A.carrier := (inferInstance : BraidedCategory C)
  let _ : RightRigidCategory A.carrier := (inferInstance : RightRigidCategory C)
  have : IsMultifusion k A.carrier := (inferInstance : IsMultifusion k C)
  let _ : Fintype (TensorCat.SimpleClass A.carrier) :=
    (inferInstance : Fintype (TensorCat.SimpleClass C))
  let _ : Fintype (UnitFactor A.carrier) := (inferInstance : Fintype (UnitFactor C))
  have : MonoidalPreadditive A.carrier :=
    IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have : MonoidalLinear k A.carrier :=
    IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨K⟩ := nonempty_braidedCells V A
  obtain ⟨Δ, cap, adjm, adje, tA, t₂, t₁, hD, hb, hu⟩ :=
    exists_isRibbon_bubble (A := A) K (θ := θ) hθ ν hw
  refine ⟨data K θ adjm adje tA t₂ t₁, cellScalar (A := A), hD, fun a b h => cell_ext (A := A) h,
    cellScalar_id (A := A), fun a b => funext fun i =>
      endScalar_comp (IsLocallyFinite.bijective_algebraMap_end k i.out) _ _,
    (cellScalar_twistCell (A := A) θ).1, hb, hu, fun i ⟨e⟩ =>
      anomaly_eq_id_iff (A := A) K adjm adje tA t₂ t₁ e⟩

end ModularObject

end FurtherTheory
