/-
Smooth pairs as fields with the inner product of `L²`, and the extended Hessian on them.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFields
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.InstantonFloer.ClosedConnection

/-!
# Smooth pairs as fields

A smooth pair is the same as a smooth field with values in four imaginary quaternions.  For the
frame these fields are an inner product space, and there the extended Hessian of a connection is
a symmetric system of Dirac type with smooth part of order zero, so a solvable operator.

## Main definitions and results

* `FarTopology.InstantonClosed.PairFields`: the space.
* `FarTopology.InstantonClosed.toPair`, `FarTopology.InstantonClosed.ofPair`: fields and pairs.
* `FarTopology.InstantonClosed.extendedHessianEnd`: the extended Hessian on the space.
* `FarTopology.InstantonClosed.solvableOperator_extendedHessianEnd`: its solvability.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- Four quaternions. -/
abbrev PairValue : Type := PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])

/-- Four imaginary quaternions. -/
def imaginaryValues : Submodule ℝ PairValue where
  carrier := {p | ∀ k, (p k).re = 0}
  zero_mem' k := by simp
  add_mem' {p q} hp hq k := by simp [hp k, hq k]
  smul_mem' c p hp k := by simp [hp k]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The smooth pairs as fields. -/
abbrev PairFields : Type _ := FrameFields e.isFrame imaginaryValues

/-- The pair of a field. -/
def toPair : PairFields e →ₗ[ℝ] Pair M where
  toFun u := (fun x => (u x).1 0, fun a x => (u x).1 a.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The vector of the pair of a field is its value. -/
theorem pairVec_toPair (u : PairFields e) (x : M) : pairVec (toPair u) x = (u x).1 := by
  ext k : 1
  fin_cases k <;> rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a field is smooth and imaginary. -/
theorem isSmoothPair_toPair (u : PairFields e) : IsSmoothPair (toPair u) := by
  have h : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x).1 k := fun k =>
    ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).comp imaginaryValues.subtypeL).contMDiff.comp
      u.contMDiff
  exact ⟨h 0, fun x => (u x).2 0, fun a => ⟨h a.succ, fun x => (u x).2 a.succ⟩⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- A field is determined by its pair. -/
theorem toPair_injective : Function.Injective (toPair (e := e)) := fun u v h =>
  FrameFields.ext' <| funext fun x => Subtype.ext <| by
    rw [← pairVec_toPair, ← pairVec_toPair, h]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- The vector of an imaginary pair is imaginary. -/
theorem pairVec_mem {u : Pair M} {x : M} (h1 : (u.1 x).re = 0) (h2 : ∀ a, (u.2 a x).re = 0) :
    pairVec u x ∈ imaginaryValues := fun k => by
  fin_cases k
  · exact h1
  · exact h2 0
  · exact h2 1
  · exact h2 2

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The vector of a smooth pair is smooth in the imaginary values. -/
theorem contMDiff_imaginary_pairVec {u : Pair M} (hu : IsSmoothPair u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞ fun x =>
      (⟨pairVec u x, pairVec_mem (hu.2.1 x) fun a => (hu.2.2 a).2 x⟩ : imaginaryValues) := by
  refine (imaginaryValues.orthogonalProjectionOnto.contMDiff.comp
    (contMDiff_pairVec hu.1 fun a => (hu.2.2 a).1)).congr fun x => ?_
  exact (imaginaryValues.orthogonalProjectionOnto_mem_subspace_eq_self
    ⟨pairVec u x, pairVec_mem (hu.2.1 x) fun a => (hu.2.2 a).2 x⟩).symm

variable (e) in
/-- The field of a smooth pair. -/
def ofPair (u : Pair M) (hu : IsSmoothPair u) : PairFields e :=
  FrameFields.mk e.isFrame _ (contMDiff_imaginary_pairVec hu)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of the field of a pair. -/
@[simp]
theorem toPair_ofPair (u : Pair M) (hu : IsSmoothPair u) : toPair (ofPair e u hu) = u := by
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  fin_cases a <;> rfl

/-- A linear map of smooth pairs as an operator on fields. -/
def liftPairMap (T : Pair M → Pair M) (hmem : ∀ u, IsSmoothPair u → IsSmoothPair (T u))
    (hadd : ∀ u v, IsSmoothPair u → IsSmoothPair v → T (u + v) = T u + T v)
    (hsmul : ∀ u (c : ℝ), IsSmoothPair u → T (c • u) = c • T u) : End ℝ (PairFields e) where
  toFun u := ofPair e (T (toPair u)) (hmem _ (isSmoothPair_toPair u))
  map_add' u v := toPair_injective <| by
    simp [hadd _ _ (isSmoothPair_toPair u) (isSmoothPair_toPair v)]
  map_smul' c u := toPair_injective <| by simp [hsmul _ c (isSmoothPair_toPair u)]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The operator acts as the map. -/
@[simp]
theorem toPair_liftPairMap (T : Pair M → Pair M)
    (hmem : ∀ u, IsSmoothPair u → IsSmoothPair (T u))
    (hadd : ∀ u v, IsSmoothPair u → IsSmoothPair v → T (u + v) = T u + T v)
    (hsmul : ∀ u (c : ℝ), IsSmoothPair u → T (c • u) = c • T u) (u : PairFields e) :
    toPair (liftPairMap T hmem hadd hsmul u) = T (toPair u) :=
  toPair_ofPair _ (hmem _ (isSmoothPair_toPair u))

/-- The extended Hessian on the fields. -/
def extendedHessianEnd {A : Form M} (hA : IsConnection A) : End ℝ (PairFields e) :=
  liftPairMap (extendedHessian e A) (fun _ hu => isSmoothPair_extendedHessian e hA hu)
    (fun _ _ hu hv => extendedHessian_add e A hu hv) fun _ c hu => extendedHessian_smul e A hu c

omit [MeasurableSpace M] [BorelSpace M] in
/-- The extended Hessian on the fields is the extended Hessian. -/
@[simp]
theorem toPair_extendedHessianEnd {A : Form M} (hA : IsConnection A) (u : PairFields e) :
    toPair (extendedHessianEnd hA u) = extendedHessian e A (toPair u) :=
  toPair_liftPairMap ..

/-- The symbol on imaginary values. -/
def imaginarySymbol (i : Fin 3) : imaginaryValues →L[ℝ] imaginaryValues :=
  ((hessianSymbol i).comp imaginaryValues.subtypeL).codRestrict imaginaryValues fun p k => by
    fin_cases i <;> fin_cases k <;>
      simp [hessianSymbol, p.2 0, p.2 1, p.2 2, p.2 3]

/-- The symbol on imaginary values is skew. -/
theorem inner_imaginarySymbol (i : Fin 3) (p q : imaginaryValues) :
    ⟪imaginarySymbol i p, q⟫ = -⟪p, imaginarySymbol i q⟫ :=
  inner_hessianSymbol i p q

/-- The symbol on imaginary values has the relations of Clifford. -/
theorem imaginarySymbol_clifford (i j : Fin 3) (p : imaginaryValues) :
    imaginarySymbol i (imaginarySymbol j p) + imaginarySymbol j (imaginarySymbol i p) =
      (if i = j then (-2 : ℝ) else 0) • p :=
  Subtype.ext (hessianSymbol_clifford i j p)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The derivative along the frame of a field, as a vector of quaternions. -/
theorem coe_frameDeriv_field (u : PairFields e) (i : Fin 3) (x : M) :
    (Manifold.frameDeriv e.toFun i (⇑u) x).1 =
      Manifold.frameDeriv e.toFun i (pairVec (toPair u)) x := by
  rw [funext (pairVec_toPair u)]
  exact (Manifold.frameDeriv_clm_apply e.toFun i imaginaryValues.subtypeL
    (u.contMDiff.mdifferentiableAt (by simp))).symm

omit [MeasurableSpace M] [BorelSpace M] in
/-- Where a pair vanishes its extended Hessian is the part of order one. -/
theorem pairVec_extendedHessian_of_eq_zero (A : Form M) {w : Pair M} (hw : IsSmoothPair w) {x : M}
    (h1 : w.1 x = 0) (h2 : ∀ a, w.2 a x = 0) :
    pairVec (extendedHessian e A w) x =
      ∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun i (pairVec w) x) := by
  ext k : 1
  simp only [frameDeriv_pairVec e hw.1 (fun a => (hw.2.2 a).1), Fin.sum_univ_three]
  fin_cases k <;>
    · simp [hessianSymbol, pairVec, extendedHessian, covDeriv, covAdjoint, starCovCurl,
        Fin.sum_univ_three, Ring.lie_def, h1, h2]
      try abel

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The extended Hessian is a system of Dirac type** with smooth part of order zero. -/
theorem exists_extendedHessianEnd_eq_systemApply {A : Form M} (hA : IsConnection A) :
    ∃ Y : M → imaginaryValues →L[ℝ] imaginaryValues,
      ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ Y ∧
      ∀ u : PairFields e,
        ⇑(extendedHessianEnd hA u) = systemApply imaginarySymbol Y e.toFun ⇑u := by
  let kv : imaginaryValues →ₗ[ℝ] PairFields e :=
    { toFun := fun p => FrameFields.mk e.isFrame (fun _ => p) contMDiff_const
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Y : M → imaginaryValues →L[ℝ] imaginaryValues := fun x => LinearMap.toContinuousLinearMap
    { toFun := fun p => extendedHessianEnd hA (kv p) x
      map_add' := fun p q => by simp [map_add]
      map_smul' := fun c p => by simp [map_smul] }
  refine ⟨Y, ?_, fun u => funext fun x => ?_⟩
  · set b := Module.finBasis ℝ imaginaryValues
    have hY : ∀ x, Y x = ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight
        (extendedHessianEnd hA (kv (b k)) x) := fun x => ContinuousLinearMap.ext fun p => by
      conv_lhs => rw [← b.sum_repr p, map_sum]
      simp only [map_smul, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl
    rw [funext hY]
    refine contMDiff_finsetSum fun k _ => ?_
    let R : imaginaryValues →ₗ[ℝ] (imaginaryValues →L[ℝ] imaginaryValues) :=
      { toFun := fun v => (LinearMap.toContinuousLinearMap (b.coord k)).smulRight v
        map_add' := fun v v' => by ext : 1; simp
        map_smul' := fun c v => by ext : 1; simp [smul_comm c] }
    exact (ContinuousLinearMap.contMDiff (E := imaginaryValues)
      (F := imaginaryValues →L[ℝ] imaginaryValues) (LinearMap.toContinuousLinearMap R)).comp
        (extendedHessianEnd hA (kv (b k))).contMDiff
  · set w := u - kv (u x) with hw
    have hwx : w x = 0 := sub_self (u x)
    have h0 : ∀ k, (w x).1 k = 0 := fun k => by simp [hwx]
    have hsplit : extendedHessianEnd hA u x =
        extendedHessianEnd hA w x + Y x (u x) := by
      conv_lhs => rw [show u = w + kv (u x) by rw [hw, sub_add_cancel], map_add]
      rfl
    refine Subtype.ext ?_
    rw [hsplit, Submodule.coe_add, ← pairVec_toPair (extendedHessianEnd hA w),
      toPair_extendedHessianEnd, pairVec_extendedHessian_of_eq_zero A (isSmoothPair_toPair w)
        (h0 0) fun a => h0 a.succ]
    simp only [systemApply, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    show hessianSymbol i _ = hessianSymbol i (Manifold.frameDeriv e.toFun i (⇑u) x).1
    rw [← coe_frameDeriv_field]
    congr 2
    conv_rhs => rw [show u = w + kv (u x) by rw [hw, sub_add_cancel], FrameFields.coe_add]
    refine Eq.symm ((Manifold.frameDeriv_fun_add e.toFun i
      (w.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const).trans ?_)
    exact add_eq_left.2 (Manifold.frameDeriv_fun_const e.toFun i (u x) x)

variable [CompactSpace M]

/-- The inner product of fields is that of their pairs. -/
theorem inner_eq_integral_pairInner (u v : PairFields e) :
    ⟪u, v⟫ = ∫ x, pairInner (toPair u) (toPair v) x ∂Manifold.frameVolume e.toFun := by
  rw [FrameFields.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : ⟪pairVec (toPair u) x, pairVec (toPair v) x⟫ = pairInner (toPair u) (toPair v) x :=
    inner_pairVec ..
  rw [← h, pairVec_toPair, pairVec_toPair]
  rfl

variable [T2Space M]

/-- The extended Hessian is symmetric on the fields. -/
theorem isSymmetric_extendedHessianEnd {A : Form M} (hA : IsConnection A) :
    (extendedHessianEnd (e := e) hA).IsSymmetric := fun u v => by
  obtain ⟨h1, -, h2⟩ := isSmoothPair_toPair u
  obtain ⟨h3, -, h4⟩ := isSmoothPair_toPair v
  rw [inner_eq_integral_pairInner, inner_eq_integral_pairInner, toPair_extendedHessianEnd,
    toPair_extendedHessianEnd]
  exact integral_inner_extendedHessian e A hA _ _ h1 (fun a => (h2 a).1) h3 fun a => (h4 a).1

/-- **The extended Hessian of a connection is a solvable operator on smooth pairs.** -/
theorem solvableOperator_extendedHessianEnd {A : Form M} (hA : IsConnection A) :
    SpectralFlow.SolvableOperator (extendedHessianEnd (e := e) hA) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  exact solvableOperator_of_diracType inner_imaginarySymbol imaginarySymbol_clifford hY hD
    (isSymmetric_extendedHessianEnd hA)

end FarTopology.InstantonClosed
