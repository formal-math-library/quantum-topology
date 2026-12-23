/-
Left multiplication of the form part on the slices of a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SliceGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.KaehlerCokernel

/-!
# Left multiplication on the slices

The operator on the slices of a product end has a symbol which commutes with left multiplication of
the form part by quaternions.  Replace its terms which depend on the frame by a number `ε` and by
left multiplication by a one-form `α`.  Then left multiplication by a function `u` to the unit
quaternions carries the operator for `α = 0` to that for `α = u du⁻¹`, and the latter commutes with
left multiplication by the conjugates `u p u⁻¹` of a constant `p`.

## Main definitions

* `FurtherProofs.PropertyP.leftField hf ε α`: the field which is to be added.

## Main results

* `FurtherProofs.PropertyP.leftField_formLeft`: left multiplication by parallel functions.
* `FurtherProofs.PropertyP.exists_intertwines_leftField`: left multiplication by `u`.
* `FurtherProofs.PropertyP.exists_injective_leftField`: for a suitable `ε` the operators have no
  kernel.
-/

open scoped Manifold ContDiff ENNReal Matrix Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow InstantonFloer.Closed

section Hilbert

variable {X X' 𝓗 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup X']
  [NormedSpace ℝ X'] [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓗']
  [InnerProductSpace ℝ 𝓗'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'}

/-- An operator which is conjugate to one without kernel has none. -/
theorem injective_of_intertwines (hj' : Function.Injective j') (h : Intertwines j T j' T' U 0)
    (hT : Function.Injective T) : Function.Injective T' :=
  (injective_iff_map_eq_zero T').2 fun a' ha' => by
    obtain ⟨a, ha⟩ := h.inv a'
    obtain ⟨b, h1, h2⟩ := h.map a
    obtain rfl := hj' (ha.trans h1.symm)
    rw [ha', _root_.zero_apply, add_zero] at h2
    have h3 : a = 0 := hT ((U.injective (h2.symm.trans (map_zero U).symm)).trans (map_zero T).symm)
    exact hj' (by rw [h1, h3, map_zero, map_zero, map_zero])

end Hilbert

/-- Left multiplication of the form part by an invariant function preserves twisted functions. -/
theorem isTwistedField_formLeft {M G : Type*} [Group G] [MulAction G M] {u : M → ℍ[ℝ]}
    (hu : ∀ (g : G) y, u (g • y) = u y) (q : G → ℍ[ℝ]) :
    IsTwistedField (fun y => formLeft (u y)) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms :=
  ⟨fun y _ => formLeft_mem_imaginaryForms (u y), fun g y v => by
    rw [hu, twistForm, mapForm_formLeft]⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {ε : ℝ} {α : Fin 3 → N → ℍ[ℝ]}

/-- The number `ε` and left multiplication of the form part by the one-form `α` in place of the
terms of the operator on the slices which depend on the frame. -/
def leftField (hf : IsLocalFrameOn J E' ∞ f univ) (ε : ℝ) (α : Fin 3 → N → ℍ[ℝ]) (y : N) :
    FormSpace →L[ℝ] FormSpace :=
  ε • .id ℝ FormSpace - sliceField hf y + ∑ l, sliceSymbol l ∘L formLeft (α l y)

theorem leftField_apply (hf : IsLocalFrameOn J E' ∞ f univ) (ε : ℝ) (α : Fin 3 → N → ℍ[ℝ]) (y : N)
    (v : FormSpace) : leftField hf ε α y v =
      ε • v - sliceField hf y v + ∑ l, sliceSymbol l (formLeft (α l y) v) := by
  simp [leftField]

/-- **It makes left multiplication by a parallel function commute** with the operator on the
slices. -/
theorem leftField_formLeft {c : N → ℍ[ℝ]}
    (hc : ∀ l y, frameDeriv f l c y = c y * α l y - α l y * c y) (y : N) (v : FormSpace) :
    ∑ l, sliceSymbol l (formLeft (frameDeriv f l c y) v) +
      (sliceField hf y (formLeft (c y) v) - formLeft (c y) (sliceField hf y v)) +
        (leftField hf ε α y (formLeft (c y) v) - formLeft (c y) (leftField hf ε α y v)) = 0 := by
  have h1 : ∀ l v, sliceSymbol l (formLeft (c y) v) = formLeft (c y) (sliceSymbol l v) :=
    fun l v => deformationSymbol_formLeft (c y) l.succ v
  simp only [leftField_apply, hc, isBoundedLinearMap_formLeft.toIsLinearMap.map_sub, sub_apply,
    ← formLeft_formLeft, map_add, map_sub, map_smul, map_sum, h1, Finset.sum_sub_distrib]
  abel

variable [FiniteDimensional ℝ E'] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]

/-- It is symmetric. -/
theorem inner_leftField (hα : ∀ l y, (α l y).re = 0) (y : N) (v w : FormSpace) :
    ⟪leftField hf ε α y v, w⟫ = ⟪v, leftField hf ε α y w⟫ := by
  have h1 : ∀ l, ⟪sliceSymbol l (formLeft (α l y) v), w⟫ =
      ⟪v, sliceSymbol l (formLeft (α l y) w)⟫ := fun l => by
    rw [isCliffordSystem_sliceSymbol.skew, inner_formLeft_left (hα l y), neg_neg]
    exact congrArg _ (deformationSymbol_formLeft (α l y) l.succ w).symm
  simp only [leftField_apply, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    sum_inner, inner_sum, h1, inner_sliceField, real_inner_smul_left, real_inner_smul_right]

omit [CompactSpace N] [T2Space N] in
theorem continuous_leftField (hα : ∀ l, Continuous (α l)) : Continuous (leftField hf ε α) := by
  borelize E'
  have h1 : Continuous fun y : N => deformationPotential
      (InstantonFloer.isLocalFrameOn_cylinderFrame hf) 0 (0, y) :=
    (continuous_deformationPotential (InstantonFloer.isLocalFrameOn_cylinderFrame hf)
      (A := 0) fun i => continuous_const).comp (by fun_prop)
  have h2 : Continuous (halfField hf sliceSymbol) := continuous_finsetSum _ fun k _ =>
    (continuous_const.mul (continuous_frameDivergence hf k)).smul continuous_const
  refine continuous_clm_apply.2 fun v => ?_
  simp only [leftField_apply]
  exact (continuous_const.sub ((h1.clm_apply continuous_const).sub
    (h2.clm_apply continuous_const))).add (continuous_finsetSum _ fun l _ =>
      (sliceSymbol l).continuous.comp ((isBoundedLinearMap_formLeft.continuous.comp
        (hα l)).clm_apply continuous_const))

/-- It is compatible with a twist if the one-form is invariant. -/
theorem isTwistedField_leftField {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
    (ht : IsTwist f q) (hα : ∀ l (g : G) y, α l (g • y) = α l y) :
    IsTwistedField (leftField hf ε α) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms where
  mem y v hv := by
    rw [leftField_apply]
    exact imaginaryForms.add_mem (imaginaryForms.sub_mem (imaginaryForms.smul_mem _ hv)
      ((isTwistedField_sliceField ht hf).mem y v hv)) (imaginaryForms.sum_mem fun l _ =>
        deformationSymbol_mem_imaginaryForms l.succ (formLeft_mem_imaginaryForms _ hv))
  smul g y v := by
    have h1 : ∀ l, sliceSymbol l (formLeft (α l y) (twistForm q g v)) =
        twistForm q g (sliceSymbol l (formLeft (α l y) v)) := fun l => by
      rw [twistForm, ← mapForm_formLeft]
      exact deformationSymbol_mapForm _ l.succ _
    simp only [leftField_apply, hα, h1, (isTwistedField_sliceField ht hf).smul, map_add, map_sub,
      map_sum, map_smul]

section Gauge

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [Fintype G] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {u : N → ℍ[ℝ]}

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The one-form `u du⁻¹`. -/
theorem gaugeTransform_star (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (l : Fin 3) (y : N) :
    gaugeTransform f.toFun (fun y => star (u y)) 0 l y * u y = -frameDeriv f.toFun l u y := by
  have hd := hu.1.mdifferentiableAt (x := y) (by simp)
  have hd' := (star_mem_gaugeGroup hu).1.mdifferentiableAt (x := y) (by simp)
  have h1 : frameDeriv f.toFun l (fun y => u y * star (u y)) y = 0 := by
    simp only [mul_star_of_mem_gaugeGroup hu, frameDeriv_fun_const]
  rw [frameDeriv_fun_mul f.toFun l hd hd'] at h1
  have h2 : (star (u y))⁻¹ = u y := inv_eq_of_mul_eq_one_left (mul_star_of_mem_gaugeGroup hu y)
  rw [gaugeTransform, h2, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add,
    eq_neg_of_add_eq_zero_left h1, neg_mul, mul_assoc, star_mul_of_mem_gaugeGroup hu, mul_one]

omit [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The conjugates of a constant are parallel on the left for the one-form `u du⁻¹`. -/
theorem frameDeriv_mul_const_mul_star (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (p : ℍ[ℝ])
    (l : Fin 3) (y : N) : frameDeriv f.toFun l (fun y => u y * p * star (u y)) y =
      u y * p * star (u y) * gaugeTransform f.toFun (fun y => star (u y)) 0 l y -
        gaugeTransform f.toFun (fun y => star (u y)) 0 l y * (u y * p * star (u y)) := by
  have hd := hu.1.mdifferentiableAt (x := y) (by simp)
  have hd' := (star_mem_gaugeGroup hu).1.mdifferentiableAt (x := y) (by simp)
  have h1 : star (u y) * gaugeTransform f.toFun (fun y => star (u y)) 0 l y =
      frameDeriv f.toFun l (fun y => star (u y)) y := by
    have h2 : (star (u y))⁻¹ = u y := inv_eq_of_mul_eq_one_left (mul_star_of_mem_gaugeGroup hu y)
    rw [gaugeTransform, h2, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul, zero_add, ← mul_assoc,
      star_mul_of_mem_gaugeGroup hu, one_mul]
  have h2 : frameDeriv f.toFun l (fun y => u y * p) y = frameDeriv f.toFun l u y * p :=
    frameDeriv_clm_apply f.toFun l ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p) hd
  have h3 : frameDeriv f.toFun l (fun y => u y * p * star (u y)) y =
      u y * p * frameDeriv f.toFun l (fun y => star (u y)) y +
        frameDeriv f.toFun l (fun y => u y * p) y * star (u y) :=
    frameDeriv_fun_mul f.toFun l ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p
      |>.contMDiff.comp hu.1 |>.mdifferentiableAt (by simp)) hd'
  rw [h3, h2, mul_assoc _ (star (u y)), h1, ← mul_assoc _ _ (star (u y)), ← mul_assoc _ (u y),
    gaugeTransform_star hu, neg_mul, neg_mul, sub_neg_eq_add]

/-- **Left multiplication by a function `u`** carries the operator on the slices without terms of
the frame to that with the one-form `u du⁻¹`. -/
theorem exists_intertwines_leftField (ht : IsTwist f.toFun q)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup N) (huG : ∀ (g : G) y, u (g • y) = u y) (ε : ℝ)
    (hk : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
    (hkr : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms)
    (hk' : MemLp (leftField f.isFrame ε (gaugeTransform f.toFun (fun y => star (u y)) 0)) ∞
      (frameVolume f.toFun))
    (hkr' : IsTwistedField (leftField f.isFrame ε (gaugeTransform f.toFun (fun y => star (u y)) 0))
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms) :
    ∃ U : ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)) ≃ₗᵢ[ℝ]
        ↥(twistedLp (twistForm q) imaginaryForms 2 (frameVolume f.toFun)),
      (∀ w, (U w : Lp FormSpace 2 (frameVolume f.toFun)) =ᵐ[frameVolume f.toFun] fun x =>
        formLeft (u x) (w.1 x)) ∧
      Intertwines (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht f.isFrame) (twistedField (frameVolume f.toFun) _ hk hkr))
        (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
          (sliceOperator ht f.isFrame) (twistedField (frameVolume f.toFun) _ hk' hkr')) U 0 := by
  refine exists_intertwines_field ht (isGaugeField_formLeft hu) (isTwistedField_formLeft huG q)
    (isTwistedField_formLeft (u := fun y => star (u y)) (fun g y => by rw [huG]) q)
    (coeFn_twistedField hk hkr) (coeFn_twistedField hk' hkr') fun y v w => ?_
  have h1 : ∀ l, frameDeriv f.toFun l (fun y => formLeft (u y)) y =
      formLeft (frameDeriv f.toFun l u y) := fun l =>
    frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) f.toFun l
      isBoundedLinearMap_formLeft.toContinuousLinearMap
      (hu.1.mdifferentiableAt (x := y) (by simp))
  have h2 : ∀ l s v, sliceSymbol l (formLeft s v) = formLeft s (sliceSymbol l v) := fun l s v =>
    deformationSymbol_formLeft s l.succ v
  have h3 : halfField f.isFrame sliceSymbol y (formLeft (u y) v) =
      formLeft (u y) (halfField f.isFrame sliceSymbol y v) := by
    simp [halfField, h2]
  simp only [h1, add_apply, leftField_apply, formLeft_formLeft, gaugeTransform_star hu, map_add,
    map_sub, map_sum, map_smul, h2, h3, Finset.sum_add_distrib, Pi.zero_apply,
    isBoundedLinearMap_formLeft.toIsLinearMap.map_neg,
    isBoundedLinearMap_formLeft.toIsLinearMap.map_zero, neg_apply, zero_apply, map_neg, map_zero,
    Finset.sum_neg_distrib, Finset.sum_const_zero]
  abel

/-- **For a suitable number** the operator on the slices without terms of the frame has no
kernel. -/
theorem exists_injective_leftField (ht : IsTwist f.toFun q) : ∃ ε : ℝ,
    ∀ (hk : MemLp (leftField f.isFrame ε 0) ∞ (frameVolume f.toFun))
      (hkr : IsTwistedField (leftField f.isFrame ε 0) (twistForm q) imaginaryForms (twistForm q)
        imaginaryForms),
      Function.Injective (perturbed (twistedValue (twistForm q) imaginaryForms f.isFrame)
        (sliceOperator ht f.isFrame) (twistedField (frameVolume f.toFun) _ hk hkr)) := by
  obtain ⟨c, hc⟩ := (compactResolvent_twistedDirac ht (isTwistedSymbol_sliceSymbol ht)
    isCliffordSystem_sliceSymbol f.isFrame).exists_bijective
  refine ⟨-c, fun hk hkr => ?_⟩
  have h1 : ∀ w, twistedField (frameVolume f.toFun) (sliceField f.isFrame)
      (memLp_top_sliceField f.isFrame) (isTwistedField_sliceField ht f.isFrame) w +
        twistedField (frameVolume f.toFun) _ hk hkr w = -(c • w) := fun w => by
    set S := twistedField (frameVolume f.toFun) (sliceField f.isFrame)
      (memLp_top_sliceField f.isFrame) (isTwistedField_sliceField ht f.isFrame)
    set K := twistedField (frameVolume f.toFun) _ hk hkr
    refine Subtype.ext (Lp.ext ?_)
    filter_upwards [Lp.coeFn_add (S w).1 (K w).1,
      coeFn_twistedField (memLp_top_sliceField f.isFrame)
        (isTwistedField_sliceField ht f.isFrame) w, coeFn_twistedField hk hkr w,
      Lp.coeFn_neg (c • w.1), Lp.coeFn_smul c w.1] with y h1 h2 h3 h4 h5
    refine h1.trans (Eq.trans ?_ h4.symm)
    rw [Pi.add_apply, h2, h3, Pi.neg_apply, h5, Pi.smul_apply, leftField_apply]
    simp [isBoundedLinearMap_formLeft.toIsLinearMap.map_zero]
  refine fun a b hab => hc.1 ?_
  have h2 := fun a => (add_assoc _ _ _).trans (congrArg (twistedDirac ht
    (isTwistedSymbol_sliceSymbol ht) f.isFrame a + ·) (h1 (twistedValue (twistForm q)
      imaginaryForms f.isFrame a)))
  exact (sub_eq_add_neg _ _).trans (((h2 a).symm.trans (hab.trans (h2 b))).trans
    (sub_eq_add_neg _ _).symm)

end Gauge

end FurtherProofs.PropertyP
