import Canon.Lemmas.AffineGroup.Torsor.Isom
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Point

/-!
# The bundle of affine orbit closures of a torsor

The invariant functions on the product of a torsor with the affine scheme of an orbit chart are
the functions on an affine scheme over the base, whose points are the equivariant maps of the
functions of the chart to those of the torsor.

## Main definitions and results

* `LanglandsSpectral.OrbitChart.sectionAlgebra`: the algebra.
* `LanglandsSpectral.OrbitChart.IsEval`: the pairs of an equivariant map and its point.
* `LanglandsSpectral.OrbitChart.existsUnique_eval`,
  `LanglandsSpectral.OrbitChart.existsUnique_equivariant`: they correspond.
* `LanglandsSpectral.OrbitChart.adjoin_range_sectionMap`: base change.
* `LanglandsSpectral.OrbitChart.exists_finset_orbit`: the open set of orbit points.
-/

noncomputable section

universe u

open TensorProduct Coalgebra RightComodule RightComodule.IsAlgebraCoaction HopfAlgebra

namespace LanglandsSpectral.OrbitChart

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (O : OrbitChart π)

/-- An algebra coaction fixes the scalars. -/
theorem isInvariantOver_scalars {A : Type u} [CommRing A] [Algebra k A] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) : P.IsInvariantOver k := fun a ↦ by
  rw [RightComodule.mem_invariants, Algebra.algebraMap_eq_smul_one, map_smul, hP.coact_one,
    Algebra.TensorProduct.one_def, smul_tmul']

variable {B : Type u} [CommRing B] [Algebra k B] (T : AffineTorsor k H B)

/-- The diagonal coaction on the functions of a torsor times a chart. -/
def tensorCoaction : RightComodule k H (T.A ⊗[k] O.Q) :=
  T.isAlgebraCoaction.relTensor (isInvariantOver_scalars T.isAlgebraCoaction) O.isAlgebraCoaction
    (isInvariantOver_scalars O.isAlgebraCoaction)

/-- It is an algebra coaction. -/
theorem isAlgebraCoaction_tensorCoaction : (O.tensorCoaction T).IsAlgebraCoaction :=
  isAlgebraCoaction_relTensor ..

/-- The inclusion of the torsor is equivariant. -/
theorem isEquivariant_includeLeft : T.coaction.IsEquivariant (O.tensorCoaction T)
    (Algebra.TensorProduct.includeLeft : T.A →ₐ[k] T.A ⊗[k] O.Q).toLinearMap :=
  isEquivariant_relIncludeLeft ..

/-- The inclusion of the chart is equivariant. -/
theorem isEquivariant_includeRight : O.coaction.IsEquivariant (O.tensorCoaction T)
    (Algebra.TensorProduct.includeRight : O.Q →ₐ[k] T.A ⊗[k] O.Q).toLinearMap :=
  isEquivariant_relIncludeRight ..

/-- The base is fixed. -/
theorem isInvariantOver_tensorCoaction : (O.tensorCoaction T).IsInvariantOver B := fun b ↦
  (O.isEquivariant_includeLeft T).map_mem_invariants (m := algebraMap B T.A b)
    (T.isTorsor.isInvariantOver b)

/-- The invariant functions on the product. -/
def sectionAlgebra : Subalgebra B (T.A ⊗[k] O.Q) :=
  (O.isAlgebraCoaction_tensorCoaction T).invariantsOver (O.isInvariantOver_tensorCoaction T)

/-- Descent of the product to the invariant functions. -/
theorem bijective_lift_sectionAlgebra : Function.Bijective
    (Algebra.TensorProduct.lift (S := T.A) Algebra.TensorProduct.includeLeft
      (O.sectionAlgebra T).val fun _ _ ↦ Commute.all _ _ :
        T.A ⊗[B] O.sectionAlgebra T →ₐ[T.A] T.A ⊗[k] O.Q) :=
  T.isTorsor.bijective_liftInvariants (O.isAlgebraCoaction_tensorCoaction T)
    (O.isInvariantOver_tensorCoaction T) Algebra.TensorProduct.includeLeft
    (O.isEquivariant_includeLeft T)

/-- The product as a base change of the invariant functions. -/
def descentEquiv : T.A ⊗[B] O.sectionAlgebra T ≃ₐ[T.A] T.A ⊗[k] O.Q :=
  AlgEquiv.ofBijective _ (O.bijective_lift_sectionAlgebra T)

/-- The value of `descentEquiv`. -/
theorem descentEquiv_tmul (a : T.A) (e : O.sectionAlgebra T) :
    O.descentEquiv T (a ⊗ₜ e) = (a ⊗ₜ 1) * (e : T.A ⊗[k] O.Q) := by
  rw [descentEquiv, AlgEquiv.ofBijective_apply, Algebra.TensorProduct.lift_tmul]
  rfl

/-- The invariant functions are of finite presentation. -/
theorem finitePresentation_sectionAlgebra :
    Algebra.FinitePresentation B (O.sectionAlgebra T) := by
  have := T.isTorsor.faithfullyFlat
  have : Algebra.FiniteType k O.Q := (Subalgebra.fg_iff_finiteType _).1 O.fg
  have : Algebra.FinitePresentation k O.Q := Algebra.FinitePresentation.of_finiteType.1 this
  have : Algebra.FinitePresentation T.A (T.A ⊗[k] O.Q) := inferInstance
  have : Algebra.FinitePresentation T.A (T.A ⊗[B] O.sectionAlgebra T) := by
    let e : T.A ⊗[k] O.Q ≃ₐ[T.A] T.A ⊗[B] O.sectionAlgebra T := (O.descentEquiv T).symm
    exact @Algebra.FinitePresentation.equiv T.A (T.A ⊗[k] O.Q) (T.A ⊗[B] O.sectionAlgebra T)
      _ _ _ _ _ inferInstance e
  exact Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat
    (R := B) (S := O.sectionAlgebra T) T.A

variable {B' : Type u} [CommRing B'] [Algebra k B'] {χ : B →ₐ[k] B'} {T' : AffineTorsor k H B'}
variable {T}

/-- An equivariant map of the functions of the chart into a torsor over the base and the point of
the invariant functions that it gives. -/
def IsEval (h : AffineTorsor.Hom χ T T') (ψ : O.Q →ₐ[k] T'.A)
    (f : O.sectionAlgebra T →ₐ[k] B') : Prop :=
  ∀ e : O.sectionAlgebra T, algebraMap B' T'.A (f e) =
    Algebra.TensorProduct.lift h.toAlgHom ψ (fun _ _ ↦ Commute.all _ _) (e : T.A ⊗[k] O.Q)

/-- An equivariant map gives a point of the invariant functions. -/
theorem existsUnique_eval (h : AffineTorsor.Hom χ T T') {ψ : O.Q →ₐ[k] T'.A}
    (hψ : O.coaction.IsEquivariant T'.coaction ψ.toLinearMap) :
    ∃! f : O.sectionAlgebra T →ₐ[k] B', O.IsEval h ψ f := by
  let L : T.A ⊗[k] O.Q →ₐ[k] T'.A :=
    Algebra.TensorProduct.lift h.toAlgHom ψ fun _ _ ↦ Commute.all _ _
  have hL : (O.tensorCoaction T).IsEquivariant T'.coaction L.toLinearMap := by
    refine isEquivariant_of_relTensor T.isAlgebraCoaction _ O.isAlgebraCoaction _
      T'.isAlgebraCoaction L ?_ ?_
    · refine (congrArg (fun f : T.A →ₗ[k] T'.A ↦ T.coaction.IsEquivariant T'.coaction f) ?_).mpr
        h.isEquivariant
      exact LinearMap.ext fun a ↦ by simp [L]
    · refine (congrArg (fun f : O.Q →ₗ[k] T'.A ↦ O.coaction.IsEquivariant T'.coaction f) ?_).mpr hψ
      exact LinearMap.ext fun a ↦ by simp [L]
  have hmem : ∀ e : O.sectionAlgebra T,
      L (e : T.A ⊗[k] O.Q) ∈ (IsScalarTower.toAlgHom k B' T'.A).range := fun e ↦ by
    obtain ⟨b, hb⟩ := T'.isTorsor.mem_range_algebraMap
      (hL.map_mem_invariants (m := (e : T.A ⊗[k] O.Q)) e.2)
    exact ⟨b, hb⟩
  have := T'.isTorsor.faithfullyFlat
  have hinj : Function.Injective (algebraMap B' T'.A) :=
    FaithfulSMul.algebraMap_injective B' T'.A
  let eB := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k B' T'.A) hinj
  refine ⟨eB.symm.toAlgHom.comp
    ((L.comp ((O.sectionAlgebra T).val.restrictScalars k)).codRestrict _ hmem), fun e ↦ ?_,
    fun f hf ↦ AlgHom.ext fun e ↦ ?_⟩
  · exact congrArg Subtype.val (eB.apply_symm_apply ⟨L (e : T.A ⊗[k] O.Q), hmem e⟩)
  · refine hinj ((hf e).trans ?_)
    exact (congrArg Subtype.val (eB.apply_symm_apply ⟨L (e : T.A ⊗[k] O.Q), hmem e⟩)).symm

/-- A point of the invariant functions over the base gives an equivariant map. -/
theorem existsUnique_equivariant (h : AffineTorsor.Hom χ T T')
    (f : O.sectionAlgebra T →ₐ[k] B') (hf : ∀ b, f (algebraMap B _ b) = χ b) :
    ∃! ψ : O.Q →ₐ[k] T'.A,
      O.coaction.IsEquivariant T'.coaction ψ.toLinearMap ∧ O.IsEval h ψ f := by
  let E := O.sectionAlgebra T
  let _ : Algebra B T'.A := (h.toAlgHom.toRingHom.comp (algebraMap B T.A)).toAlgebra
  let l : T.A →ₐ[B] T'.A := { h.toAlgHom.toRingHom with commutes' := fun _ ↦ rfl }
  let r : E →ₐ[B] T'.A :=
    { ((algebraMap B' T'.A).comp f.toRingHom) with
      commutes' := fun b ↦ by
        show algebraMap B' T'.A (f (algebraMap B E b)) = h.toAlgHom (algebraMap B T.A b)
        rw [hf, h.map_algebraMap] }
  let L : T.A ⊗[B] E →ₐ[B] T'.A := Algebra.TensorProduct.lift l r fun _ _ ↦ Commute.all _ _
  have hL : ∀ a e, L (a ⊗ₜ e) = h.toAlgHom a * algebraMap B' T'.A (f e) := fun a e ↦
    Algebra.TensorProduct.lift_tmul ..
  let eq := O.descentEquiv T
  let Kf : T.A ⊗[k] O.Q → T'.A := fun z ↦ L (eq.symm z)
  let K : T.A ⊗[k] O.Q →ₐ[k] T'.A :=
    { toFun := Kf
      map_one' := by simp [Kf]
      map_mul' := fun x y ↦ by simp [Kf]
      map_zero' := by simp [Kf]
      map_add' := fun x y ↦ by simp [Kf]
      commutes' := fun c ↦ by
        show L (eq.symm (algebraMap k (T.A ⊗[k] O.Q) c)) = _
        rw [IsScalarTower.algebraMap_apply k T.A (T.A ⊗[k] O.Q), eq.symm.commutes,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, hL, map_one,
          map_one, mul_one, AlgHom.commutes] }
  have hK : ∀ (a : T.A) (e : E), K ((a ⊗ₜ 1) * (e : T.A ⊗[k] O.Q)) =
      h.toAlgHom a * algebraMap B' T'.A (f e) := fun a e ↦ by
    show L (eq.symm _) = _
    rw [← O.descentEquiv_tmul T a e, AlgEquiv.symm_apply_apply, hL]
  have hKl : ∀ a, K (a ⊗ₜ 1) = h.toAlgHom a := fun a ↦ by
    simpa using hK a 1
  have hKE : ∀ e : E, K (e : T.A ⊗[k] O.Q) = algebraMap B' T'.A (f e) := fun e ↦ by
    simpa [← Algebra.TensorProduct.one_def] using hK 1 e
  have hKeq : (O.tensorCoaction T).IsEquivariant T'.coaction K.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    show K.toLinearMap.rTensor H ((O.tensorCoaction T).coact z) = T'.coaction.coact (K z)
    obtain ⟨w, rfl⟩ := eq.surjective z
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a e =>
      rw [O.descentEquiv_tmul, hK, (O.isAlgebraCoaction_tensorCoaction T).coact_mul,
        RightComodule.mem_invariants.mp
          (show (e : T.A ⊗[k] O.Q) ∈ (O.tensorCoaction T).invariants from e.2),
        T'.isAlgebraCoaction.coact_mul,
        RightComodule.mem_invariants.mp (T'.isTorsor.isInvariantOver (f e)),
        ← AlgHom.toLinearMap_apply h.toAlgHom, ← h.isEquivariant.apply a,
        show (a ⊗ₜ[k] (1 : O.Q)) =
          (Algebra.TensorProduct.includeLeft : T.A →ₐ[k] T.A ⊗[k] O.Q).toLinearMap a from rfl,
        ← (O.isEquivariant_includeLeft T).apply a]
      induction T.coaction.coact a using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, add_mul, hu, hv]
      | tmul b c => simp [hK]
  let ψ := K.comp (Algebra.TensorProduct.includeRight : O.Q →ₐ[k] T.A ⊗[k] O.Q)
  have hψK : Algebra.TensorProduct.lift h.toAlgHom ψ (fun _ _ ↦ Commute.all _ _) = K := by
    refine Algebra.TensorProduct.ext' fun a x ↦ ?_
    rw [Algebra.TensorProduct.lift_tmul, ← hKl,
      show ψ x = K ((1 : T.A) ⊗ₜ x) from rfl, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  refine ⟨ψ, ⟨LinearMap.ext fun x ↦ ?_, fun e ↦ ?_⟩, fun ψ' hψ' ↦ ?_⟩
  · simp only [LinearMap.comp_apply, ψ, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]
    rw [(O.isEquivariant_includeRight T).apply, hKeq.apply]
  · rw [hψK, hKE]
  · have key : Algebra.TensorProduct.lift h.toAlgHom ψ' (fun _ _ ↦ Commute.all _ _) = K := by
      refine AlgHom.ext fun z ↦ ?_
      obtain ⟨w, rfl⟩ := eq.surjective z
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a e =>
        rw [O.descentEquiv_tmul, hK, map_mul, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
          hψ'.2 e]
    exact AlgHom.ext fun x ↦ by simpa [ψ] using DFunLike.congr_fun key ((1 : T.A) ⊗ₜ x)

/-- The map of invariant functions along a map of torsors. -/
def sectionMap (h : AffineTorsor.Hom χ T T') : O.sectionAlgebra T →ₐ[k] O.sectionAlgebra T' :=
  AlgHom.codRestrict
    ((Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q)).comp
      ((O.sectionAlgebra T).val.restrictScalars k))
    ((O.sectionAlgebra T').restrictScalars k) fun e ↦ by
      show Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q) (e : T.A ⊗[k] O.Q) ∈
        (O.tensorCoaction T').invariants
      refine IsEquivariant.map_mem_invariants (P := O.tensorCoaction T)
        (f := (Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q)).toLinearMap) ?_ e.2
      refine isEquivariant_of_relTensor T.isAlgebraCoaction _ O.isAlgebraCoaction _
        (O.isAlgebraCoaction_tensorCoaction T') _ ?_ ?_
      · refine LinearMap.ext fun a ↦ ?_
        have h₁ := (O.isEquivariant_includeLeft T').apply (h.toAlgHom a)
        rw [← AlgHom.toLinearMap_apply h.toAlgHom, ← h.isEquivariant.apply,
          ← LinearMap.rTensor_comp_apply] at h₁
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.map_tmul, map_one]
        refine Eq.trans ?_ h₁
        congr 1
      · refine LinearMap.ext fun a ↦ ?_
        have h₁ := (O.isEquivariant_includeRight T').apply a
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
        refine Eq.trans ?_ h₁
        congr 1
        congr 1
        exact LinearMap.ext fun y ↦ by simp

/-- The value of `sectionMap`. -/
theorem coe_sectionMap (h : AffineTorsor.Hom χ T T') (e : O.sectionAlgebra T) :
    (O.sectionMap h e : T'.A ⊗[k] O.Q) =
      Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q) (e : T.A ⊗[k] O.Q) :=
  rfl

/-- `sectionMap` lies over the map of bases. -/
theorem sectionMap_algebraMap (h : AffineTorsor.Hom χ T T') (b : B) :
    O.sectionMap h (algebraMap B _ b) = algebraMap B' _ (χ b) := by
  refine Subtype.ext ?_
  rw [coe_sectionMap]
  show Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q) (algebraMap B (T.A ⊗[k] O.Q) b) =
    algebraMap B' (T'.A ⊗[k] O.Q) (χ b)
  simp [Algebra.TensorProduct.algebraMap_apply, h.map_algebraMap]

/-- Points along a map of torsors. -/
theorem IsEval.comp_sectionMap {B'' : Type u} [CommRing B''] [Algebra k B''] {χ' : B' →ₐ[k] B''}
    {T'' : AffineTorsor k H B''} {h : AffineTorsor.Hom χ T T'} {h' : AffineTorsor.Hom χ' T' T''}
    {χ'' : B →ₐ[k] B''} (hχ : ∀ b, χ'' b = χ' (χ b)) {ψ : O.Q →ₐ[k] T''.A}
    {f : O.sectionAlgebra T' →ₐ[k] B''} (hf : O.IsEval h' ψ f) :
    O.IsEval (h'.comp h hχ) ψ (f.comp (O.sectionMap h)) := fun e ↦ by
  rw [AlgHom.comp_apply, hf, coe_sectionMap]
  induction (e : T.A ⊗[k] O.Q) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a x => simp

/-- The image of an equivariant map under a map of torsors gives the image point. -/
theorem IsEval.map {B'' : Type u} [CommRing B''] [Algebra k B''] {χ' : B' →ₐ[k] B''}
    {T'' : AffineTorsor k H B''} {h : AffineTorsor.Hom χ T T'} (h' : AffineTorsor.Hom χ' T' T'')
    {χ'' : B →ₐ[k] B''} (hχ : ∀ b, χ'' b = χ' (χ b)) {ψ : O.Q →ₐ[k] T'.A}
    {f : O.sectionAlgebra T →ₐ[k] B'} (hf : O.IsEval h ψ f) :
    O.IsEval (h'.comp h hχ) (h'.toAlgHom.comp ψ) (χ'.comp f) := fun e ↦ by
  rw [AlgHom.comp_apply, ← h'.map_algebraMap, hf]
  induction (e : T.A ⊗[k] O.Q) using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul a x => simp

/-- The invariant functions after a map of bases are generated by those before. -/
theorem adjoin_range_sectionMap (h : AffineTorsor.Hom χ T T') :
    Algebra.adjoin B' (Set.range (O.sectionMap h)) = ⊤ := by
  have := T'.isTorsor.faithfullyFlat
  let ι : O.sectionAlgebra T → T'.A ⊗[k] O.Q := fun e ↦ O.sectionMap h e
  let S : Subalgebra B' (T'.A ⊗[k] O.Q) := Algebra.adjoin B' (Set.range ι)
  have hS : S ≤ O.sectionAlgebra T' :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun e ↦ (O.sectionMap h e).2)
  let inc : S →ₗ[B'] O.sectionAlgebra T' := (Subalgebra.inclusion hS).toLinearMap
  let M : T'.A ⊗[B'] S →ₗ[T'.A] T'.A ⊗[B'] O.sectionAlgebra T' :=
    AlgebraTensorModule.lTensor T'.A T'.A inc
  let D : T'.A ⊗[B'] S →ₗ[T'.A] T'.A ⊗[k] O.Q := (O.descentEquiv T').toLinearMap ∘ₗ M
  have hD : ∀ a s, D (a ⊗ₜ s) = (a ⊗ₜ 1) * (s : T'.A ⊗[k] O.Q) := fun a s ↦
    O.descentEquiv_tmul T' a (inc s)
  have hright : ∀ z : T.A ⊗[B] O.sectionAlgebra T, ∃ w, D w =
      Algebra.TensorProduct.map h.toAlgHom (AlgHom.id k O.Q) (O.descentEquiv T z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      exact ⟨u' + v', by simp only [map_add, hu', hv']⟩
    | tmul a e =>
      refine ⟨h.toAlgHom a ⊗ₜ ⟨ι e, Algebra.subset_adjoin ⟨e, rfl⟩⟩, ?_⟩
      rw [hD, descentEquiv_tmul, map_mul, Algebra.TensorProduct.map_tmul, map_one]
      rfl
  have hsurj : Function.Surjective M := fun z ↦ by
    suffices hall : ∀ y, ∃ w, D w = y by
      obtain ⟨w, hw⟩ := hall (O.descentEquiv T' z)
      exact ⟨w, (O.descentEquiv T').injective hw⟩
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero D⟩
    | add u v hu hv =>
      obtain ⟨u', hu'⟩ := hu
      obtain ⟨v', hv'⟩ := hv
      exact ⟨u' + v', by rw [map_add, hu', hv']⟩
    | tmul a x =>
      obtain ⟨w, hw⟩ := hright ((O.descentEquiv T).symm ((1 : T.A) ⊗ₜ x))
      refine ⟨a • w, ?_⟩
      rw [map_smul, hw, AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, map_one,
        AlgHom.id_apply, smul_tmul', smul_eq_mul, mul_one]
  have hsurj' : Function.Surjective (inc.lTensor T'.A) := hsurj
  let _ : AddCommGroup S := S.toRing.toAddCommGroup
  let _ : AddCommGroup (O.sectionAlgebra T') := (O.sectionAlgebra T').toRing.toAddCommGroup
  have h₁ : Function.Surjective inc :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective (R := B') (M := T'.A) inc).mp hsurj'
  have hmap : S = (Algebra.adjoin B' (Set.range (O.sectionMap h))).map
      (O.sectionAlgebra T').val := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  refine eq_top_iff.2 fun e _ ↦ ?_
  obtain ⟨b, rfl⟩ := h₁ e
  have hb : (b : T'.A ⊗[k] O.Q) ∈ (Algebra.adjoin B' (Set.range (O.sectionMap h))).map
      (O.sectionAlgebra T').val := hmap ▸ b.2
  obtain ⟨c, hc, hcb⟩ := hb
  rwa [show inc b = c from Subtype.ext hcb.symm]

variable (T) in
/-- **The orbit points form an open subset cut out by finitely many invariant functions.** -/
theorem exists_finset_orbit :
    ∃ s : Finset (O.sectionAlgebra T),
      (∀ g ∈ s, (g : T.A ⊗[k] O.Q) ∈
        Ideal.span (Set.range fun j ↦ (1 : T.A) ⊗ₜ[k] O.q j)) ∧
      ∀ {B' : Type u} [CommRing B'] [Algebra k B'] {χ : B →ₐ[k] B'} {T' : AffineTorsor k H B'}
        (h : AffineTorsor.Hom χ T T') (ψ : O.Q →ₐ[k] T'.A) (f : O.sectionAlgebra T →ₐ[k] B'),
        O.IsEval h ψ f → (Ideal.span (f '' (s : Set _))).map (algebraMap B' T'.A) =
          Ideal.span (Set.range fun j ↦ ψ (O.q j)) := by
  classical
  let d : Fin O.m → Fin O.m → H := fun i l ↦ HopfAlgebra.antipode k (O.e l i)
  have hd : FDComod.IsComatrix (k := k) d := O.isComatrix.transpose_antipode
  have : Module.Finite B (T.rows d) := T.isTorsor.finite_equivariantRows hd
  obtain ⟨a, v, hv⟩ := Module.Finite.exists_fin (R := B) (M := T.rows d)
  let G : Fin a → T.A ⊗[k] O.Q := fun t ↦ ∑ l, (v t : Fin O.m → T.A) l ⊗ₜ O.q l
  have hqco : ∀ l, O.coaction.coact (O.q l) = ∑ m, O.q m ⊗ₜ O.e m l := fun l ↦ by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) O.Q.val.toLinearMap
      Subtype.val_injective ?_
    rw [← O.comul_coe, O.comul_q, map_sum]
    rfl
  have hG : ∀ t, G t ∈ O.sectionAlgebra T := fun t ↦ by
    show G t ∈ (O.tensorCoaction T).invariants
    have hterm : ∀ l, (O.tensorCoaction T).coact ((v t : Fin O.m → T.A) l ⊗ₜ O.q l) =
        ∑ i, ∑ m, ((v t : Fin O.m → T.A) i ⊗ₜ[k] O.q m) ⊗ₜ[k] (d i l * O.e m l) := fun l ↦ by
      rw [show (v t : Fin O.m → T.A) l ⊗ₜ[k] O.q l =
        ((v t : Fin O.m → T.A) l ⊗ₜ[k] 1) * (1 ⊗ₜ[k] O.q l) by simp,
        (O.isAlgebraCoaction_tensorCoaction T).coact_mul]
      have h₁ := (O.isEquivariant_includeLeft T).apply ((v t : Fin O.m → T.A) l)
      have h₂ := (O.isEquivariant_includeRight T).apply (O.q l)
      rw [(RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v t).2 l, map_sum] at h₁
      rw [hqco, map_sum] at h₂
      simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply]
        at h₁ h₂
      rw [← h₁, ← h₂, Algebra.TensorProduct.sum_tmul_mul_sum_tmul]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [RightComodule.mem_invariants, map_sum, Finset.sum_congr rfl fun l _ ↦ hterm l,
      Finset.sum_comm, sum_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp only [← tmul_sum, d, mul_comm (HopfAlgebra.antipode k _), O.isComatrix.sum_mul_antipode]
    simp [tmul_ite]
  refine ⟨Finset.univ.image fun t ↦ ⟨G t, hG t⟩, fun g hg ↦ ?_, fun {B'} _ _ {χ T'} h ψ f hf ↦ ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hg
    show G t ∈ _
    refine Ideal.sum_mem _ fun l _ ↦ ?_
    rw [show (v t : Fin O.m → T.A) l ⊗ₜ[k] O.q l =
      ((v t : Fin O.m → T.A) l ⊗ₜ[k] 1) * ((1 : T.A) ⊗ₜ[k] O.q l) by simp]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, ← Set.range_comp]
  set J := Ideal.span (Set.range (f ∘ fun t ↦ (⟨G t, hG t⟩ : O.sectionAlgebra T))) with hJ
  have hval : ∀ t, algebraMap B' T'.A (f ⟨G t, hG t⟩) =
      ∑ l, h.toAlgHom ((v t : Fin O.m → T.A) l) * ψ (O.q l) := fun t ↦ by
    rw [hf, map_sum]
    simp
  refine le_antisymm ?_ ?_
  · rw [hJ, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [Function.comp_apply, hval]
    exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    let M := J.map (algebraMap B' T'.A)
    let F : (Fin O.m → T.A) → T'.A := fun w ↦ ∑ i, h.toAlgHom (w i) * ψ (O.q i)
    have hrow : ∀ w : T.rows d, F (w : Fin O.m → T.A) ∈ M := fun w ↦ by
      obtain ⟨x, hx⟩ := (Submodule.mem_span_range_iff_exists_fun B).1
        (hv ▸ Submodule.mem_top : w ∈ Submodule.span B (Set.range v))
      rw [show F (w : Fin O.m → T.A) =
        ∑ t, h.toAlgHom (algebraMap B T.A (x t)) * algebraMap B' T'.A (f ⟨G t, hG t⟩) by
        simp only [F, ← hx, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
          Pi.smul_apply]
        simp only [Algebra.smul_def, map_sum, map_mul, hval, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm]
      exact Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨t, rfl⟩))
    let R' : T.A ⊗[B] T.rows d →ₗ[T.A] Fin O.m → T.A := T.isTorsor.rowsMap d
    have hall : ∀ z : T.A ⊗[B] T.rows d, F (R' z) ∈ M := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp [F]
      | add u v hu hv =>
        rw [show F (R' (u + v)) = F (R' u) + F (R' v) by
          simp [F, add_mul, Finset.sum_add_distrib]]
        exact add_mem hu hv
      | tmul b w =>
        rw [show R' (b ⊗ₜ w) = b • (w : Fin O.m → T.A) from T.isTorsor.rowsMap_tmul b w,
          show F (b • (w : Fin O.m → T.A)) = h.toAlgHom b * F (w : Fin O.m → T.A) by
            simp [F, Finset.mul_sum, mul_assoc]]
        exact M.mul_mem_left _ (hrow w)
    obtain ⟨z, hz⟩ := (T.isTorsor.bijective_rowsMap hd).2 (Pi.single l 1)
    have := hall z
    rw [show R' z = Pi.single l 1 from hz] at this
    simpa [F, Pi.single_apply] using this

/-- An equivariant map is an orbit point where the finitely many functions generate the unit
ideal. -/
theorem span_eq_top_iff_of_map_eq {T' : AffineTorsor k H B'} {I : Ideal B'} {ψ : O.Q →ₐ[k] T'.A}
    (hI : I.map (algebraMap B' T'.A) = Ideal.span (Set.range fun j ↦ ψ (O.q j))) :
    Ideal.span (Set.range fun j ↦ ψ (O.q j)) = ⊤ ↔ I = ⊤ := by
  have := T'.isTorsor.faithfullyFlat
  rw [← hI]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Ideal.map_top]⟩
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T'.A) I, h, Ideal.comap_top]

end LanglandsSpectral.OrbitChart
