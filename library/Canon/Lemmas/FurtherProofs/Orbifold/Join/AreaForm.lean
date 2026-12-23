/-
The area form of a two-orbifold on its products with the plane.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingForms

/-!
# Area forms

The area form of a closed two-orbifold gives a two-form on the product of the plane and the
orbifold.

## Main definition

* `FurtherProofs.Orbifold.Join.areaForm`

## Main results

* `FurtherProofs.Orbifold.Join.isOrientingForm_areaForm`: the form is smooth, without zeros.
* `FurtherProofs.Orbifold.Join.isPulledBackAt_areaForm`: **maps which keep the points** of the
  two-orbifold keep the form.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace
open InstantonKnot (cylinderTurn sum_smul_cylinderFrame)

/-- The area form of a two-orbifold on its product with the plane. -/
def areaForm : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The area form is kept by rotations of the two-orbifold. -/
private theorem cylinderTurn_mul_areaForm {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    cylinderTurn (cylinderTurn R) * areaForm * (cylinderTurn (cylinderTurn R))ᵀ = areaForm := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.1 hR).2
  rw [Matrix.det_fin_two] at h
  have h1 : cylinderTurn (cylinderTurn R) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, R 0 0, R 0 1; 0, 0, R 1 0, R 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [areaForm, Matrix.mul_apply, Fin.sum_univ_four] <;> linarith

/-- The area form is kept by matrices which keep the last two coordinates. -/
private theorem mul_areaForm_mul_transpose {B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i (k : Fin 2), B i k.succ.succ = (1 : Matrix (Fin 4) (Fin 4) ℝ) i k.succ.succ) :
    B * areaForm * Bᵀ = areaForm := by
  have h0 (i) : B i 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 2 := h i 0
  have h1 (i) : B i 3 = (1 : Matrix (Fin 4) (Fin 4) ℝ) i 3 := h i 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, h0, h1]
  fin_cases i <;> fin_cases j <;> simp [areaForm, Matrix.one_apply]

/-- The derivative of a map which keeps the last coordinate. -/
private theorem derivMatrix_succ_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} (T : InstantonKnot.MetricFrame I N n)
    {e : ℝ × ℝ × N → ℝ × ℝ × N} {y : ℝ × ℝ × N} (he : MDifferentiableAt
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) e y)
    (h : ∀ᶠ z in 𝓝 y, (e z).2.2 = z.2.2) (i : Fin (n + 2)) (k : Fin n) :
    T.cylinder.cylinder.derivMatrix T.cylinder.cylinder e y i k.succ.succ =
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i k.succ.succ := by
  set B := T.cylinder.cylinder.derivMatrix T.cylinder.cylinder e y
  have h1 := InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cylinder.cylinder T.cylinder.cylinder
    e y i
  have hπ (z : ℝ × ℝ × N) : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I
      (fun z : ℝ × ℝ × N => z.2.2) z
        ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))) :=
    (hasMFDerivAt_snd z.2).comp z (hasMFDerivAt_snd z)
  have h2 := ((hπ (e y)).comp y he.hasMFDerivAt).mfderiv
  have h3 := ((hπ y).congr_of_eventuallyEq h).mfderiv
  -- the last components of tangent vectors
  have h4 (c : Fin (n + 2) → ℝ) (z : ℝ × ℝ × N) :
      ((∑ j, c j • T.cylinder.cylinder.frame j z : ℝ × ℝ × E)).2.2 =
        ∑ j : Fin n, c j.succ.succ • (T.frame j z.2.2 : E) := by
    have h5 := sum_smul_cylinderFrame (e := T.cylinder.frame) c z
    have h6 := sum_smul_cylinderFrame (e := T.frame) (fun j => c j.succ) z.2
    exact (congrArg (fun v : ℝ × ℝ × E => v.2.2) h5).trans (congrArg Prod.snd h6)
  have h5 := (h4 (B i) (e y)).symm.trans (congrArg (fun v : ℝ × ℝ × E => v.2.2) h1.symm)
  rw [h.self_of_nhds] at h5
  have h6 : ∑ j, (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i j • T.cylinder.cylinder.frame j y =
      T.cylinder.cylinder.frame i y := by simp [Matrix.one_apply]
  have h7 := (congrArg (fun v : ℝ × ℝ × E => v.2.2) h6.symm).trans (h4 _ y)
  have h8 := congrArg (fun L : ℝ × ℝ × E →L[ℝ] E => L (T.cylinder.cylinder.frame i y))
    (h2.symm.trans h3)
  have h9 := T.eq_of_sum_smul_frame_eq (x := y.2.2) (A := fun _ j => B i j.succ.succ)
    (B := fun _ j => (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) i j.succ.succ)
    fun _ => h5.trans (h8.trans h7)
  exact congrFun (congrFun h9 k) k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace J S] {TS : MetricFrame J S 2}

/-- The area form is smooth. -/
theorem isOrientingForm_areaForm : TS.cylinder.cylinder.IsOrientingForm fun _ => areaForm where
  isSmooth := InstantonKnot.MetricBundle.isSmooth_iff.2 fun y =>
    (InstantonKnot.MetricBundle.isSmoothAt_iff
      (TS.cylinder.cylinder.cover.mem_source_index y)).2
        ((contMDiffAt_const (c := MetricFrame.tensor areaForm)).congr_of_eventuallyEq
          (.of_forall fun z => (MetricFrame.read_tensor _ (fun _ => areaForm) z).trans
            (congrArg MetricFrame.tensor (cylinderTurn_mul_areaForm (TS.cover.turn_mem _ _)))))
  transpose_eq _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [areaForm]
  nonneg _ := by simp [areaForm]
  ne_zero _ h := by simpa [areaForm] using congrFun (congrFun h 2) 3

/-- **The area form** is kept by maps which keep the points of the two-orbifold. -/
theorem isPulledBackAt_areaForm (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S)))
    {h : OpenPartialHomeomorph (ℝ × ℝ × S) (ℝ × ℝ × S)}
    (hh : TS.cylinder.cylinder.IsPositive TS.cylinder.cylinder h) {p : ℝ × ℝ × S}
    (hp : p ∈ h.source) (hps : ∀ᶠ q in 𝓝 p, (h q).2.2 = q.2.2) :
    IsPulledBackAt TS.cylinder.cylinder TS.cylinder.cylinder h (fun _ => areaForm) p areaForm := by
  obtain ⟨e, he, -⟩ := hh p hp
  obtain ⟨W, hW, hpW, -, hi⟩ := exists_injOn_proj (hS p.2.2)
  have h1 : ∀ᶠ z : ℝ × ℝ × Cover J S in 𝓝 (p.1, p.2.1, lift p.2.2),
      (e z : ℝ × ℝ × Cover J S).2.2 = z.2.2 := by
    have h2 : (e (p.1, p.2.1, lift p.2.2) : ℝ × ℝ × Cover J S).2.2 = lift p.2.2 :=
      (congrArg (fun z : ℝ × ℝ × Cover J S => z.2.2) he.apply_lift).trans
        (congrArg lift hps.self_of_nhds)
    have h3 : ContinuousAt (fun z : ℝ × ℝ × Cover J S => (e z : ℝ × ℝ × Cover J S).2.2)
        (p.1, p.2.1, lift p.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.comp
        (he.contMDiffAt he.lift_mem_source).continuousAt
    have h4 : Continuous (Prod.map id (Prod.map id proj) : ℝ × ℝ × Cover J S → ℝ × ℝ × S) :=
      continuous_id.prodMap (continuous_id.prodMap continuous_proj)
    have h5 := (h4.tendsto (p.1, p.2.1, lift p.2.2)).eventually
      (by rwa [Prod.map_apply, Prod.map_apply, proj_lift] : ∀ᶠ q in 𝓝 _, (h q).2.2 = q.2.2)
    filter_upwards [e.open_source.mem_nhds he.lift_mem_source,
      h3.eventually_mem (hW.mem_nhds (h2.symm ▸ hpW)),
      (continuous_snd.comp continuous_snd).continuousAt.eventually_mem (hW.mem_nhds hpW), h5]
      with z hz hz1 hz2 hz3
    exact hi hz1 hz2 ((congrArg (fun z : ℝ × ℝ × S => z.2.2) (he.proj_apply hz)).trans hz3)
  exact ⟨e, he, 1, one_pos, (one_smul _ _).trans (mul_areaForm_mul_transpose
    (derivMatrix_succ_succ TS.cover (e := e) (y := (p.1, p.2.1, lift p.2.2))
      ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)) h1)).symm⟩

end FurtherProofs.Orbifold.Join
