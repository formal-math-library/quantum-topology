/-
Self-dual two-forms over four-orbifolds with ends as parts of orienting two-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Realised
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Orienting two-forms with given self-dual parts

A smooth self-dual two-form of length one on a four-orbifold with cylindrical ends is the self-dual
part of an orienting two-form.  Far out on the ends the latter has no component along the line.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isOrientingForm`: the two-form.
* `FurtherProofs.Orbifold.Bordism.IsRealisedBy.exists_isPartOf`: the two-form on a bordism.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter
open FurtherProofs.InstantonKnot (cylinderTurn fieldForm)
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (trivial)
open MetricFrame (tensor read_tensor)

/-- The two-form with the components `w`, with a factor at the components along the first coordinate
and a factor at the others. -/
private def splitForm (p q : ℝ) (w : PiLp 2 fun _ : Fin 3 => ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, p * w 0, p * w 1, p * w 2; -(p * w 0), 0, q * w 2, -(q * w 1);
    -(p * w 1), -(q * w 2), 0, q * w 0; -(p * w 2), q * w 1, -(q * w 0), 0]

/-- The components of a tensor in the first row and in the first column. -/
private def firstPart (b : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) :
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ :=
  tensor fun i j => if i = 0 ∨ j = 0 then b i j else 0

private theorem contDiff_firstPart : ContDiff ℝ ∞ firstPart :=
  PiLp.contDiff_toLp.comp <| contDiff_pi' fun i =>
    PiLp.contDiff_toLp.comp <| contDiff_pi' fun j => by
      by_cases h : i = 0 ∨ j = 0
      · simp only [if_pos h]
        exact (PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : _ →L[ℝ] ℝ).contDiff.comp
          (PiLp.proj 2 (fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) i : _ →L[ℝ] _).contDiff
      · simp only [if_neg h]
        exact contDiff_const

/-- The first row and the first column are kept by rotations of the other coordinates. -/
private theorem firstPart_turn (R : Matrix (Fin 3) (Fin 3) ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    firstPart (tensor (cylinderTurn R * Q * (cylinderTurn R)ᵀ)) = tensor (cylinderTurn R *
      Matrix.of (fun i j => if i = 0 ∨ j = 0 then Q i j else 0) * (cylinderTurn R)ᵀ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [firstPart, tensor, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]

/-- Self-dual two-forms are values of the adjoint of the self-dual part. -/
private theorem tensor_splitForm_one (w : PiLp 2 fun _ : Fin 3 => ℝ) :
    tensor (splitForm 1 1 w) = ContinuousLinearMap.adjoint
      (InstantonKnot.symbolMap (InstantonKnot.valueSymbol ℝ)) (fieldForm w) := by
  refine ext_inner_right ℝ fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h0 : fieldForm w 0 = 0 := rfl
  have h1 : fieldForm w 1 = w 0 := rfl
  have h2 : fieldForm w 2 = w 1 := rfl
  have h3 : fieldForm w 3 = w 2 := rfl
  simp [PiLp.inner_apply, Fin.sum_univ_four, InstantonKnot.valueSymbol_apply,
    InstantonKnot.symbolMatrix, tensor, splitForm, h0, h1, h2, h3]
  ring

private theorem tensor_splitForm (p q : ℝ) (w : PiLp 2 fun _ : Fin 3 => ℝ) :
    tensor (splitForm p q w) =
      q • tensor (splitForm 1 1 w) + (p - q) • firstPart (tensor (splitForm 1 1 w)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensor, firstPart, splitForm] <;> ring

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]

/-- The self-dual two-form with smooth components is smooth. -/
private theorem isSmooth_splitForm_one {T : MetricFrame I M 4}
    {w : M → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (trivial T ℝ).values.IsSmooth fun x => fieldForm (w x)) :
    (trivial T ℝ).forms.forms.IsSmooth fun x => tensor (splitForm 1 1 (w x)) := by
  simp only [tensor_splitForm_one]
  exact (isParallelSymbol_iff.1 (trivial T ℝ).isParallelSymbol_valueSymbol).adjoint.isSmooth hw

/-- On a cylinder the first row and the first column of a smooth tensor are smooth. -/
private theorem isSmoothAt_firstPart {T : MetricFrame I M 3} {x : ℝ × M}
    {b : ℝ × M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hb : (trivial T.cylinder ℝ).forms.forms.IsSmoothAt b x) :
    (trivial T.cylinder ℝ).forms.forms.IsSmoothAt (fun x => firstPart (b x)) x := by
  have hk := T.cylinder.cover.mem_source_index (lift x)
  set k := T.cylinder.cover.index (lift x)
  have h1 := (InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 hb
  refine (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((contDiff_firstPart.contMDiff.contMDiffAt.comp _ h1).congr_of_eventuallyEq
      (.of_forall fun y => ?_))
  exact (read_tensor k (fun y => Matrix.of fun i j =>
    if i = 0 ∨ j = 0 then b (proj y) i j else 0) y).trans ((firstPart_turn _ _).symm.trans
      (congrArg firstPart (read_tensor k (fun y i j => b (proj y) i j) y).symm))

variable [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {w : M → PiLp 2 fun _ : Fin 3 => ℝ}

/-- On an end the first row and the first column of a smooth tensor are smooth. -/
private theorem isSmoothAt_firstPart_map {N : SliceDatum J} {ε : ℝ} (e : F.EndAt N ε)
    {b : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hb : (trivial T ℝ).forms.forms.IsSmooth b) {p : ℝ × N.Slice} (hp : p ∈ e.map.source) :
    (trivial T ℝ).forms.forms.IsSmoothAt (fun x => firstPart (b x)) (e.map p) := by
  have h1 := (e.isIdentification.toIsIdentification.trivial (V := ℝ)).forms.forms
  have h2 := (h1.isSmoothAt_comp_iff hp).2 (hb.isSmoothAt _)
  exact (h1.isSmoothAt_comp_iff hp).1 (isSmoothAt_firstPart h2)

/-- **Two-forms with given self-dual parts** which far out on the ends have no component along the
line. -/
theorem QuaternionBundle.Ends.exists_isOrientingForm (V : F.Ends N ε)
    (hw : (trivial T ℝ).values.IsSmooth fun x => fieldForm (w x)) (h0 : ∀ x, w x ≠ 0) :
    ∃ a, T.IsOrientingForm a ∧ (∀ x i, selfDual (a x) i = w x i) ∧
      ∀ x, 2 ≤ V.time x → ∀ i, a x 0 i = 0 := by
  set c : M → ℝ := fun x => Real.smoothTransition (V.time x - 1)
  have hc (x : M) : c x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hcs : IsSmoothFunction I c := (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).contMDiff.comp V.isEndSystem.contMDiff
  have h1 (x : M) (i : Fin 3) :
      selfDual (splitForm ((1 - c x) / 2) ((1 + c x) / 2) (w x)) i = w x i := by
    fin_cases i <;> simp [selfDual, splitForm] <;> ring
  refine ⟨fun x => splitForm ((1 - c x) / 2) ((1 + c x) / 2) (w x),
    ⟨?_, fun x => ?_, fun x => ?_, fun x hx => h0 x (PiLp.ext fun i => ?_)⟩, h1, fun x hx i => ?_⟩
  · have h2 := isSmooth_splitForm_one hw
    have h3 (x : M) : tensor (splitForm ((1 - c x) / 2) ((1 + c x) / 2) (w x)) =
        ((1 + c x) / 2) • tensor (splitForm 1 1 (w x)) +
          (-c x) • firstPart (tensor (splitForm 1 1 (w x))) := by
      rw [tensor_splitForm]
      congr 2
      ring
    have h4 : IsSmoothFunction I fun x => (1 + c x) / 2 :=
      ((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp hcs
    have h5 : IsSmoothFunction I fun x => -c x := contDiff_neg.contMDiff.comp hcs
    refine (congrArg (trivial T ℝ).forms.forms.IsSmooth (funext h3)).mpr
      (MetricBundle.isSmooth_iff.2 fun x =>
        .add (.smul (h4.isSmoothFunctionAt x) (h2.isSmoothAt x)) ?_)
    by_cases hx : 0 < V.time x
    · refine .smul (h5.isSmoothFunctionAt x) ?_
      obtain ⟨k, p, hp, rfl⟩ := V.isEndSystem.exists_map_eq hx
      exact isSmoothAt_firstPart_map (V.endAt k) h2 hp
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [V.isEndSystem.contMDiff.continuous.continuousAt.eventually
        (gt_mem_nhds ((not_lt.1 hx).trans_lt one_pos))] with z hz
      have h6 : c z = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz.le)
      rw [h6, neg_zero, zero_smul]
      rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [splitForm]
  · have h2 : 0 ≤ (1 - c x) / 2 * ((1 + c x) / 2) * (w x 0 ^ 2 + w x 1 ^ 2 + w x 2 ^ 2) := by
      have := (hc x).1
      have := sub_nonneg.2 (hc x).2
      positivity
    simp [splitForm]
    linarith
  · rw [← h1, hx]
    simp [selfDual]
  · have h2 : c x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    fin_cases i <;> simp [h2, splitForm]

end

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {Y : Bordism N N'}
  {G : ∀ i, (N i).Symmetry} {G' : ∀ k, (N' k).Symmetry} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {V : F.Ends (slice N N') (endSign ι κ)}
  {j : OpenPartialHomeomorph Y.Space M}

/-- **Smooth self-dual two-forms** of length one which are given at the ends are the self-dual parts
of orienting two-forms. -/
theorem IsRealisedBy.exists_isPartOf (hj : Y.IsRealisedBy V j) {w : F.TwoForm}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hV : V.IsAtEnds (fun e => (normalSigns G G' e).unitForm) w) :
    ∃ θ : Y.OrientingForm G G', w.IsPartOf Y.frame j.symm θ.toFun := by
  obtain ⟨a, ha, haw, ha0⟩ := V.exists_isOrientingForm hw fun x hx => by
    simpa [hx] using w.norm_eq_one x
  obtain ⟨R, hR⟩ := hV
  have hjT : Y.frame.IsPositive T j := hj.isIdentification.toIsIdentification.isPositive
  obtain ⟨θ, hθ, hθa⟩ := hjT.exists_isPulledBackAt hj.source_eq ha
  have key {N : FloerSlice} {S : N.Symmetry} {ε : ℝ} {e : F.EndAt N.datum ε}
      {i : OpenPartialHomeomorph (ℝ × N.Space) Y.Space} (hi : N.frame.cylinder.IsPositive Y.frame i)
      {p : ℝ × N.Space} (hp : p ∈ i.source) (hpe : p ∈ e.map.source)
      (h : ∀ᶠ q in 𝓝 p, j (i q) = e.map q) (h0 : 2 ≤ V.time (e.map p))
      (hwp : w.toFun (e.map p) = S.signs.unitForm.toFun p.2) : S.IsFormAt Y.frame i θ p :=
    ⟨a (e.map p), ((e.isIdentification.toIsIdentification.isPulledBackAt hpe).congr
      (j' := i.trans j) ⟨hp, hj.source_eq.ge trivial⟩ h).of_trans (hθa _) hp hi hjT ha, ha0 _ h0,
        fun k => (haw _ k).trans (congrArg (fun v => v k) hwp)⟩
  refine ⟨⟨θ, hθ, fun i => ⟨max R 2, fun p hp => ?_⟩, fun k => ⟨max R 2, fun p hp => ?_⟩⟩,
    fun x hx => ⟨a x, ?_, haw x⟩⟩
  · have h1 : max R 2 < endSign ι κ (.inl i) * p.1 := by simpa [endSign, lt_neg] using hp
    obtain ⟨h2, h3⟩ := max_lt_iff.1 h1
    have h4 : p ∈ (V.endAt (.inl i)).map.source :=
      ((V.endAt (.inl i)).mem_source_map p).2 (two_pos.trans h3)
    have h5 : p.1 < 0 := hp.trans_le (by simp)
    refine key (Y.agreesAlong_incoming i).isPositive ((Y.source_incoming i).ge h5) h4 ?_
      (h3.le.trans_eq (V.isEndSystem.apply_map (.inl i) p h4).symm) (hR (.inl i) p h2)
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h5] with q hq
      using hj.incoming_eq i q hq
  · have h1 : max R 2 < endSign ι κ (.inr k) * p.1 := by simpa [endSign] using hp
    obtain ⟨h2, h3⟩ := max_lt_iff.1 h1
    have h4 : p ∈ (V.endAt (.inr k)).map.source :=
      ((V.endAt (.inr k)).mem_source_map p).2 (two_pos.trans h3)
    have h5 : 0 < p.1 := (lt_max_of_lt_right two_pos).trans hp
    refine key (Y.agreesAlong_outgoing k).isPositive ((Y.source_outgoing k).ge h5) h4 ?_
      (h3.le.trans_eq (V.isEndSystem.apply_map (.inr k) p h4).symm) (hR (.inr k) p h2)
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h5] with q hq
      using hj.outgoing_eq k q hq
  · have h1 := (hθa (j.symm x)).symm (j.map_target hx) hjT ha
    rwa [j.right_inv hx] at h1

end Bordism

end FurtherProofs.Orbifold
