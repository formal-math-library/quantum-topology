/-
The complex structures of a two-form on a four-orbifold for all metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Structures
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MatrixFields
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PulledForms

/-!
# Complex structures of a two-form for all metrics

A two-form on a four-orbifold whose self-dual part has no zeros gives a complex structure on the
one-forms, for each metric.  If the limits at the ends are complex linear, then the linearised
equation for the metric is complex linear up to limits of operators of finite rank.  So signs which
belong to the two-form for one metric belong to it for all metrics.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.AreStructures`: the complex structures.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.Metric.exists_path`: paths of metrics.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAtEnds.exists_areStructures`: **they exist**,
  and operators with complex linear limits are complex linear in this sense.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreFormSigns.isMultiple_of_areStructures`: **the
  signs for all metrics**.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot
  (BorderFunction ImaginaryForm IsMultiple changeForm changeForm_mul changeForm_neg changeForm_one
  changeForm_productMatrix complexSigns fieldForm imaginaryProduct isAlmostComplex_of_mem_endClass
  productMatrix structureMatrix structureMatrix_mul_self symbolMatrix_mul_structureMatrix)
open PropertyP (IsAlmostComplex)

/-- **Smooth paths of metrics** from the given one.  They do not move where the last one is the
given one. -/
theorem MetricFrame.Metric.exists_path {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n}
    (G : T.Metric) : ∃ γ : ℝ → T.Metric, IsSmoothFamily (fun s => (γ s).toStretch) ∧
      (∀ s x, G.toFun x = 1 → (γ s).toFun x = 1) ∧ γ 0 = 1 ∧ γ 1 = G := by
  obtain ⟨K, hK, h⟩ := G.exists_isCompact
  have h0 (s : ℝ) : Real.smoothTransition s ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h1 (s : ℝ) (x : M) (hx : G.toFun x = 1) : (1 - Real.smoothTransition s) •
      (1 : Matrix (Fin n) (Fin n) ℝ) + Real.smoothTransition s • G.toFun x = 1 := by
    rw [hx, ← add_smul, sub_add_cancel, one_smul]
  let γ (s : ℝ) : T.Metric :=
    ⟨(1 : T.Stretch).line G.toStretch (Real.smoothTransition s) fun x => G.isStraight x _ (h0 s),
      fun x => (G.isStraight x).shrink (h0 s), K, hK, fun x hx => h1 s x (h x hx)⟩
  have h2 {G G' : T.Metric} (h : G.toFun = G'.toFun) : G = G' :=
    (MetricFrame.Metric.mk.injEq ..).mpr (Stretch.ext h)
  refine ⟨γ, (isSmoothFamily_const (1 : T.Stretch)).line (isSmoothFamily_const G.toStretch)
    Real.smoothTransition.contDiff fun s x => G.isStraight x _ (h0 s), h1,
    h2 (funext fun x => ?_), h2 (funext fun x => ?_)⟩
  · show (1 - Real.smoothTransition 0) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      Real.smoothTransition 0 • G.toFun x = 1
    rw [Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
  · show (1 - Real.smoothTransition 1) • (1 : Matrix (Fin n) (Fin n) ℝ) +
      Real.smoothTransition 1 • G.toFun x = G.toFun x
    rw [Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {w : F.TwoForm}
  {b : M → Matrix (Fin 4) (Fin 4) ℝ}

/-- Smooth families of matrices which are those of the two-form `w` off a compact set, and
everywhere for the first parameter, act on the one-forms. -/
private theorem QuaternionBundle.TwoForm.exists_maps [T2Space M] (w : F.TwoForm) {Z : ℝ → T.Stretch}
    (hZ : MetricFrame.IsSmoothFamily Z) {K : Set M} (hK : IsCompact K)
    (h : ∀ s, ∀ x ∉ K, (Z s).toFun x = (Z 0).toFun x)
    (h0 : ∀ x, changeForm ((Z 0).toFun x) = -imaginaryProduct (fieldForm (w.toFun x))) :
    ∃ (A : ℝ → F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets)
      (B : ℝ → Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume),
      Continuous A ∧ Continuous B ∧
      (∀ s f, B s f =ᵐ[T.volume] fun x => changeForm ((Z s).toFun x) (f x)) ∧
      ∀ s L, F.imaginaryForms.jetValue (A s L) = B s (F.imaginaryForms.jetValue L) := by
  have h1 := F.isFieldFamily_changeForm_sub hZ hK 0 h
  refine ⟨fun s => w.jetStructure + h1.jetMap s, fun s => w.lpStructure + h1.lpMap s,
    continuous_const.add h1.contDiff_jetMap.continuous,
    continuous_const.add h1.contDiff_lpMap.continuous, fun s f => ?_, fun s L => ?_⟩
  · filter_upwards [w.coeFn_lpStructure f, h1.coeFn_lpMap s f,
      Lp.coeFn_add (w.lpStructure f) (h1.lpMap s f)] with x h2 h3 h4
    exact h4.trans ((congrArg₂ (· + ·) (h2.trans (DFunLike.congr_fun (h0 x).symm (f x))) h3).trans
      (add_sub_cancel (changeForm ((Z 0).toFun x) (f x)) _))
  · exact (map_add F.imaginaryForms.jetValue _ _).trans
      (congrArg₂ (· + ·) (w.jetValue_jetStructure L) (h1.jetValue_jetMap s L))

/-- The operators `A` and `B` are **the complex structures of the two-form** `b` for the metric `G`,
before and after the linearised equation. -/
structure QuaternionBundle.AreStructures (F : QuaternionBundle T)
    (b : M → Matrix (Fin 4) (Fin 4) ℝ) (G : T.Metric)
    (A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets)
    (B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop where
  jetValue_apply (L : F.imaginaryForms.jets) : F.imaginaryForms.jetValue (A L) =ᵐ[T.volume]
    fun x => changeForm ((G.toFun x)⁻¹ * structureMatrix (G.toFun x * b x * (G.toFun x)ᵀ) *
      G.toFun x) (F.imaginaryForms.jetValue L x)
  apply (f : Lp (ImaginaryForm 4) 2 T.volume) : B f =ᵐ[T.volume]
    fun x => changeForm (structureMatrix (G.toFun x * b x * (G.toFun x)ᵀ)) (f x)

omit [I.Boundaryless] in
private theorem changeForm_eq {x : M}
    (h : structureMatrix (b x) = -productMatrix (fieldForm (w.toFun x))) :
    changeForm (structureMatrix (b x)) = -imaginaryProduct (fieldForm (w.toFun x)) :=
  LinearMap.ext fun a => h ▸ (changeForm_neg _ a).trans
    (congrArg Neg.neg (changeForm_productMatrix _ a))

private theorem changeForm_changeForm {m : Matrix (Fin 4) (Fin 4) ℝ} (h : m * m = -1)
    (a : ImaginaryForm 4) : changeForm m (changeForm m a) = -a := by
  rw [← changeForm_mul, h, changeForm_neg, changeForm_one]
  rfl

namespace QuaternionBundle.AreStructures

variable {G : T.Metric} {A A' : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
  {B B' : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}

omit [I.Boundaryless] in
/-- The complex structures of a self-dual two-form for the given metric. -/
theorem of_eq (h : ∀ x, structureMatrix (b x) = -productMatrix (fieldForm (w.toFun x))) :
    F.AreStructures b 1 w.jetStructure w.lpStructure := by
  have h1 (x) : structureMatrix ((1 : T.Metric).toFun x * b x * ((1 : T.Metric).toFun x)ᵀ) =
      structureMatrix (b x) := by
    show structureMatrix (1 * b x * 1ᵀ) = _
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have h2 (f : Lp (ImaginaryForm 4) 2 T.volume) : w.lpStructure f =ᵐ[T.volume]
      fun x => changeForm (structureMatrix (b x)) (f x) := by
    filter_upwards [w.coeFn_lpStructure f] with x h2
    exact h2.trans (DFunLike.congr_fun (changeForm_eq (h x)) (f x)).symm
  refine ⟨fun L => ?_, fun f => ?_⟩
  · rw [w.jetValue_jetStructure]
    refine (h2 _).trans (.of_forall fun x =>
      congrArg (fun m => changeForm m (F.imaginaryForms.jetValue L x)) ?_)
    rw [h1]
    show _ = (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ * structureMatrix (b x) * 1
    rw [inv_one, Matrix.one_mul, Matrix.mul_one]
  · simp only [h1]
    exact h2 f

/-- The complex structures are unique. -/
theorem unique (h : F.AreStructures b G A B) (h' : F.AreStructures b G A' B') : A = A' ∧ B = B' :=
  ⟨ContinuousLinearMap.ext fun L => F.imaginaryForms.injective_jetValue
    (Lp.ext ((h.jetValue_apply L).trans (h'.jetValue_apply L).symm)),
    ContinuousLinearMap.ext fun f => Lp.ext ((h.apply f).trans (h'.apply f).symm)⟩

/-- **They are complex structures.** -/
theorem comp_self (h : F.AreStructures b G A B) (hb : T.IsOrientingForm b) :
    A ∘L A = -.id ℝ _ ∧ B ∘L B = -.id ℝ _ := by
  have h1 (x) := structureMatrix_mul_self
    (selfDual_ne_zero (hb.transpose_eq x) (hb.nonneg x) (hb.ne_zero x) (G.det_pos x))
  constructor
  · refine ContinuousLinearMap.ext fun L => F.imaginaryForms.injective_jetValue (Lp.ext ?_)
    filter_upwards [h.jetValue_apply (A L), h.jetValue_apply L,
      Lp.coeFn_neg (F.imaginaryForms.jetValue L)] with x h2 h3 h4
    refine h2.trans (((congrArg _ h3).trans (changeForm_changeForm ?_ _)).trans (h4.symm.trans ?_))
    · have h5 := Matrix.mul_nonsing_inv _ (G.det_pos x).ne'.isUnit
      have h6 := Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit
      calc _ = (G.toFun x)⁻¹ * (structureMatrix (G.toFun x * b x * (G.toFun x)ᵀ) *
            (G.toFun x * (G.toFun x)⁻¹) * structureMatrix (G.toFun x * b x * (G.toFun x)ᵀ)) *
            G.toFun x := by simp only [Matrix.mul_assoc]
        _ = -1 := by
          rw [h5, Matrix.mul_one, h1, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, h6]
    · exact congrArg (fun f : Lp (ImaginaryForm 4) 2 T.volume => f x)
        (map_neg F.imaginaryForms.jetValue L).symm
  · refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [h.apply (B f), h.apply f, Lp.coeFn_neg f] with x h2 h3 h4
    exact h2.trans (((congrArg _ h3).trans (changeForm_changeForm (h1 x) _)).trans h4.symm)

end QuaternionBundle.AreStructures

variable [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {v : ∀ k, (N k).UnitForm}

/-- Fields of linear maps which are those of the two-form `w` off a compact set commute with cutting
and glueing far out. -/
private theorem QuaternionBundle.Ends.IsAtEnds.eventually_isComplex_field (h : W.IsAtEnds v w)
    {K : Set M} (hK : IsCompact K) {Y : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}
    (hY : ∀ x ∉ K, Y x = -imaginaryProduct (fieldForm (w.toFun x)))
    {A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : ∀ f, B f =ᵐ[T.volume] fun x => Y x (f x))
    (hA : ∀ L, F.imaginaryForms.jetValue (A L) = B (F.imaginaryForms.jetValue L)) (k : κ) :
    ∀ᶠ r in atTop, (W.pieces k r).IsComplex A B (A.prodMap (v k).jetStructure)
      (B.prodMap (v k).lpStructure) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn W.isEndSystem.contMDiff.continuous.continuousOn
  filter_upwards [eventually_ge_atTop (⟨max (2 * max R C) 1, by simp⟩ : Ioi (0 : ℝ))] with r hr
  have h1 : 2 * max R C ≤ r.1 := (le_max_left _ _).trans hr
  refine (W.isEndSystem.neck k r.2).isComplex_pieces _ _ (Y := fun x => Y x) (Y₁ := fun x => Y x)
    (Y₂ := fun p => -imaginaryProduct (fieldForm ((v k).toFun p.2))) hB hB (v k).coeFn_valueTerm
    hA hA (v k).jetValue_jetStructure (fun _ _ => rfl) fun p hp => ?_
  have h2 : -ε k * p.1 < 3 / 2 * r := hp
  set q : ℝ × (N k).Slice := (p.1 + ε k * (2 * r + 3), p.2)
  have h3 : ε k * q.1 = ε k * p.1 + (2 * r + 3) := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : 0 < r.1 := r.2
  have h5 : (W.endAt k).map q ∉ K := fun h5 => by
    have h6 := (le_abs_self _).trans (hC _ h5)
    rw [W.time_map k (by rw [h3]; linarith), h3] at h6
    linarith [le_max_right R C]
  refine Eq.trans ?_ (hY _ h5).symm
  exact congrArg (fun a => -imaginaryProduct (fieldForm a))
    (hR k q (by rw [h3]; linarith [le_max_left R C])).symm

variable [Fintype κ] (hb : T.IsOrientingForm b)
  (hbw : ∀ x, structureMatrix (b x) = -productMatrix (fieldForm (w.toFun x)))

include hb hbw

/-- **Complex structures for a path of metrics.** -/
private theorem exists_path_structures (hw : W.IsAtEnds v w) (G : T.Metric) :
    ∃ (γ : ℝ → T.Metric) (A : ℝ → F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets)
      (B : ℝ → Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume),
      Continuous γ ∧ γ 0 = 1 ∧ γ 1 = G ∧ Continuous A ∧ Continuous B ∧
      ∀ s, F.AreStructures b (γ s) (A s) (B s) ∧
        ∀ C : ∀ k, SliceDatum.ComplexTerm (v k), ∀ L ∈ W.labelClass (fun k => .inr (C k)) (γ s),
          IsAlmostComplex (A s) (B s) L := by
  obtain ⟨γ, hγ, hγG, hγ0, hγ1⟩ := G.exists_path
  obtain ⟨K, hK, hGK⟩ := G.exists_isCompact
  have hγK (s x) (hx : x ∉ K) := hγG s x (hGK x hx)
  obtain ⟨S, Z, hS, hZ, hSZ⟩ := hγ.exists_structures hb.isSmooth hb.transpose_eq fun s x =>
    selfDual_ne_zero (hb.transpose_eq x) (hb.nonneg x) (hb.ne_zero x) ((γ s).det_pos x)
  have h1 (s x) (h : (γ s).toFun x = 1) :
      (S s).toFun x = structureMatrix (b x) ∧ (Z s).toFun x = structureMatrix (b x) := by
    have h2 := hSZ s x
    rw [h] at h2
    simpa [h2.1] using h2
  have h2 (x) := h1 0 x (by rw [hγ0]; rfl)
  have h3 (s x) (hx : x ∉ K) := h1 s x (hγK s x hx)
  have h4 (x) := changeForm_eq (hbw x)
  obtain ⟨A, A', hA, hA', hAA', h5⟩ := w.exists_maps hZ hK
    (fun s x hx => (h3 s x hx).2.trans (h2 x).2.symm) fun x => (h2 x).2 ▸ h4 x
  obtain ⟨B', B, hB', hB, hBB', h6⟩ := w.exists_maps hS hK
    (fun s x hx => (h3 s x hx).1.trans (h2 x).1.symm) fun x => (h2 x).1 ▸ h4 x
  refine ⟨γ, A, B, hγ.continuous_metric hK hγK, hγ0, hγ1, hA, hB,
    fun s => ⟨⟨fun L => ?_, fun f => ?_⟩, fun C L hL => ?_⟩⟩
  · filter_upwards [hAA' s (F.imaginaryForms.jetValue L)] with x h7
    rw [h5, h7, (hSZ s x).2, (hSZ s x).1]
  · filter_upwards [hBB' s f] with x h7
    rw [h7, (hSZ s x).1]
  have h7 (k : κ) : ∀ᶠ r in atTop, (W.pieces k r).IsComplex (A s) (B s)
      ((A s).prodMap (v k).jetStructure) ((B s).prodMap (v k).lpStructure) := by
    filter_upwards [hw.eventually_isComplex_field hK (Y := fun x => changeForm ((Z s).toFun x))
        (fun x hx => (h3 s x hx).2 ▸ h4 x) (hAA' s) (h5 s) k,
      hw.eventually_isComplex_field hK (Y := fun x => changeForm ((S s).toFun x))
        (fun x hx => (h3 s x hx).1 ▸ h4 x) (hBB' s) (h6 s) k] with r h7 h8
    exact ⟨h7.cut_comm, h8.cutF_comm, h7.glue_comm, h8.glueF_comm⟩
  obtain ⟨Q, hQ⟩ := w.exists_commutator hK (hγK s) (S := S s) (S₀ := S 0) (Z := Z s)
    (fun x hx => (h3 s x hx).1.trans (h2 x).1.symm)
    (fun x hx => (h3 s x hx).2.trans (h2 x).1.symm)
    (fun f => (w.coeFn_lpStructure f).mono fun x hx =>
      hx.trans (DFunLike.congr_fun ((h2 x).1 ▸ h4 x) (f x)).symm)
    (fun x => by rw [(hSZ s x).2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((γ s).det_pos x).ne'.isUnit, Matrix.one_mul])
    (fun k x => by rw [(hSZ s x).1, symbolMatrix_mul_structureMatrix]) (A := A s)
    (fun L => (h5 s L) ▸ hAA' s _) (hBB' s)
  refine isAlmostComplex_of_mem_endClass
    (fun k => W.isEndSystem.isExhausting_pieces k (ImaginaryForm 4) _ _) h7 (.of_forall fun r => ?_)
    (fun k => (C k).2.2) hL
  have h8 : F.metricOperator (γ s) ∘L A s - B s ∘L F.metricOperator (γ s) =
      Q ∘L F.imaginaryForms.jetValue := ContinuousLinearMap.ext fun L => sub_eq_of_eq_add' (hQ L)
  rw [h8]
  exact W.isEndSystem.comp_core_mem _ _ Q r

/-- **Complex structures exist** for each metric.  Operators with complex linear limits are complex
linear up to limits of operators of finite rank. -/
theorem QuaternionBundle.Ends.IsAtEnds.exists_areStructures (hw : W.IsAtEnds v w) (G : T.Metric) :
    ∃ A B, F.AreStructures b G A B ∧ ∀ C : ∀ k, SliceDatum.ComplexTerm (v k),
      ∀ L ∈ W.labelClass (fun k => .inr (C k)) G, IsAlmostComplex A B L := by
  obtain ⟨γ, A, B, -, -, h1, -, -, h2⟩ := exists_path_structures hb hbw hw G
  exact ⟨A 1, B 1, h1 ▸ h2 1⟩

/-- **Signs which belong to a two-form** do so for all metrics. -/
theorem QuaternionBundle.Ends.AreFormSigns.isMultiple_of_areStructures [DecidableEq κ]
    {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {σ : (∀ k, SliceDatum.Label (D k).unitForm) →
      T.Metric → BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : W.AreFormSigns D r w σ) (hw : W.IsAtEnds (fun k => (D k).unitForm) w) {G : T.Metric}
    {A : F.imaginaryForms.jets →L[ℝ] F.imaginaryForms.jets}
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hAB : F.AreStructures b G A B) (C : ∀ k, SliceDatum.ComplexTerm (D k).unitForm) :
    IsMultiple 1 (W.labelClass (fun k => .inr (C k)) G) (σ (fun k => .inr (C k)) G)
      (complexSigns A B) := by
  obtain ⟨γ, A', B', hγ, h0, h1, hA, hB, h2⟩ := exists_path_structures hb hbw hw G
  have h3 := (h.areLabelSigns.orientsMoving fun k => .inr (C k)).comap hγ
  have h4 := h3.toIsMoving.orientsMoving_complexSigns_of_continuous
    (fun s => ((h2 s).1.comp_self hb).1) (fun s => ((h2 s).1.comp_self hb).2) hA hB
    fun s => (h2 s).2 C
  have h5 : F.AreStructures b (γ 0) w.jetStructure w.lpStructure := h0 ▸ .of_eq hbw
  obtain ⟨h5, h6⟩ := (h2 0).1.unique h5
  have h7 : IsMultiple 1 (W.labelClass (fun k => .inr (C k)) (γ 1))
      (σ (fun k => .inr (C k)) (γ 1)) (complexSigns (A' 1) (B' 1)) :=
    h3.isMultiple h4 (z₀ := 0) (by
      rw [h5, h6, h0]
      exact h.isMultiple_complexSigns C) 1
  rw [h1] at h7
  obtain ⟨h8, h9⟩ := (h1 ▸ (h2 1).1).unique hAB
  rwa [h8, h9] at h7

end FurtherProofs.Orbifold
