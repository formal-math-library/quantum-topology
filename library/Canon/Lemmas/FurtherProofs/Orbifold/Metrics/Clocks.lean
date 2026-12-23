/-
Metrics of an orbifold for which another function is the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Relative
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.LevelWeight

/-!
# Clocks

Let an orbifold with frames have a time `t`, and let `θ` be another function which grows with `t`,
or differs from it by a constant.  The frames can be changed by multiples of the gradient of `t` so
that the new derivatives of `θ` are the old ones of `t`.  So the new metric is the old one with
another clock.

## Main definition

* `FurtherProofs.Orbifold.MetricFrame.IsClock T t θ G U`: the metric `G` is the one of `T` on the
  set `U`, for the time `θ` instead of the time `t`.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.exists_isClock`: these metrics exist, in smooth families.
* `FurtherProofs.Orbifold.MetricFrame.IsClock.relative`: one clock after another one.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Matrix

variable {n : ℕ} {v w w' : Fin n → ℝ}

/-- The matrix which takes the vector `w` to the vector `v` and fixes those orthogonal to `v`. -/
private def clockMatrix (v w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (v ⬝ᵥ w)⁻¹ • Matrix.vecMulVec (v - w) v

private theorem clockMatrix_self (v : Fin n → ℝ) : clockMatrix v v = 1 := by
  simp [clockMatrix]

private theorem dotProduct_self_pos (h : 0 < v ⬝ᵥ w) : 0 < v ⬝ᵥ v := by
  refine (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne' fun h0 => h.ne' ?_
  rw [dotProduct_self_eq_zero.1 h0, zero_dotProduct]

private theorem det_clockMatrix_pos (h : 0 < v ⬝ᵥ w) : 0 < (clockMatrix v w).det := by
  rw [clockMatrix, ← Matrix.smul_vecMulVec, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    mul_sub, inv_mul_cancel₀ h.ne', add_sub_cancel]
  exact mul_pos (inv_pos.2 h) (dotProduct_self_pos h)

private theorem mulVec_dotProduct_mulVec {B : Matrix (Fin n) (Fin n) ℝ} (hB : B * Bᵀ = 1) :
    (B *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    mul_eq_one_comm.1 hB, Matrix.vecMul_one]

private theorem mul_clockMatrix_mul_transpose {B : Matrix (Fin n) (Fin n) ℝ} (hB : B * Bᵀ = 1) :
    B * clockMatrix v w * Bᵀ = clockMatrix (B *ᵥ v) (B *ᵥ w) := by
  rw [clockMatrix, clockMatrix, mulVec_dotProduct_mulVec hB, mul_add, add_mul, mul_one, hB,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose, Matrix.mulVec_sub]

private theorem clockMatrix_mulVec (w' : Fin n → ℝ) :
    clockMatrix v w *ᵥ w' = w' + ((v ⬝ᵥ w)⁻¹ * (v ⬝ᵥ w')) • (v - w) := by
  rw [clockMatrix, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

private theorem clockMatrix_mulVec_self (h : 0 < v ⬝ᵥ w) : clockMatrix v w *ᵥ w = v := by
  rw [clockMatrix_mulVec, inv_mul_cancel₀ h.ne', one_smul, add_sub_cancel]

private theorem dotProduct_clockMatrix_mulVec (h : 0 < v ⬝ᵥ w) (w' : Fin n → ℝ) :
    v ⬝ᵥ clockMatrix v w *ᵥ w' = (v ⬝ᵥ w)⁻¹ * (v ⬝ᵥ v) * (v ⬝ᵥ w') := by
  have := h.ne'
  rw [clockMatrix_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  field_simp
  ring

private theorem clockMatrix_mul_clockMatrix (h : 0 < v ⬝ᵥ w) (h' : 0 < v ⬝ᵥ w') :
    clockMatrix v (clockMatrix v w *ᵥ w') * clockMatrix v w = clockMatrix v w' := by
  have h1 : v ᵥ* clockMatrix v w = ((v ⬝ᵥ w)⁻¹ * (v ⬝ᵥ v)) • v := by
    have := h.ne'
    rw [clockMatrix, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_smul,
      Matrix.vecMul_vecMulVec, dotProduct_sub]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h0 := (dotProduct_self_pos h).ne'
  rw [clockMatrix, dotProduct_clockMatrix_mulVec h, add_mul, one_mul, Matrix.smul_mul,
    Matrix.vecMulVec_mul, h1, clockMatrix_mulVec, clockMatrix, clockMatrix]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  have := h.ne'
  have := h'.ne'
  field_simp
  ring

end Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {t θ θ' : M → ℝ}
  {G G' : T.Stretch} {U : Set M}

namespace MetricFrame

omit [I.Boundaryless] in
/-- **Clocks.**  On the set `U` the metric `G` is the given one for the time `θ` instead of the time
`t`: the frames are moved along the gradient of `t` so that their derivatives of `θ` are those of
`t` before. -/
structure IsClock (T : MetricFrame I M n) (t θ : M → ℝ) (G : T.Stretch) (U : Set M) : Prop where
  toFun_eq {x : M} : x ∈ U → G.toFun x = 1 +
    (∑ i, T.frameDeriv i t x * T.frameDeriv i θ x)⁻¹ • Matrix.vecMulVec
      (fun i => T.frameDeriv i t x - T.frameDeriv i θ x) fun i => T.frameDeriv i t x
  eq_or_pos {x : M} : x ∈ U → (∀ i, T.frameDeriv i θ x = T.frameDeriv i t x) ∨
    0 < ∑ i, T.frameDeriv i t x * T.frameDeriv i θ x

/-- The gradient of the function `f` at the point `x`. -/
private abbrev grad (T : MetricFrame I M n) (f : M → ℝ) (x : M) : Fin n → ℝ :=
  fun i => T.frameDeriv i f x

/-- The gradient in a gauge. -/
private theorem frameDeriv_gauge (T : MetricFrame I M n) (hθ : IsSmoothFunction I θ)
    (k : T.cover.Index) (y : Cover I M) :
    (fun i => Manifold.frameDeriv (T.cover.gauge k) i (θ ∘ proj) y) =
      T.cover.turn k y *ᵥ T.grad θ (proj y) := funext fun i => by
  have h1 : T.grad θ (proj y) = fun i => Manifold.frameDeriv T.cover.frame i (θ ∘ proj) y :=
    funext fun i => ((hθ.isDiffFunctionAt _).frameDeriv_proj i).symm
  rw [h1]
  exact (map_sum (mfderiv I 𝓘(ℝ) (θ ∘ proj) y) _ _).trans
    (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)

/-- **Smooth families of clocks.**  At each point either the new time differs from the old one by a
constant, or it grows with the old one. -/
theorem exists_isClock (T : MetricFrame I M n) (ht : IsSmoothFunction I t) {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : Λ → M → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun z : Λ × Cover I M => θ z.1 (proj z.2))
    (h : ∀ l x, (∀ᶠ z in 𝓝 (l, x), ∀ i, T.frameDeriv i (θ z.1) z.2 = T.frameDeriv i t z.2) ∨
      0 < ∑ i, T.frameDeriv i t x * T.frameDeriv i (θ l) x) :
    ∃ G : Λ → T.Stretch, IsSmoothFamily G ∧ ∀ l, T.IsClock t (θ l) (G l) univ := by
  have h1 (l : Λ) : IsSmoothFunction I (θ l) := hθ.comp (contMDiff_const.prodMk contMDiff_id)
  have h2 (k : T.cover.Index) (i j : Fin n) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞
      (fun z : Λ × Cover I M => (T.cover.turn k z.2 * clockMatrix (T.grad t (proj z.2))
        (T.grad (θ z.1) (proj z.2)) * (T.cover.turn k z.2)ᵀ) i j) (univ ×ˢ T.cover.source k) := by
    rintro ⟨l, y⟩ ⟨-, hy⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases h l (proj y) with hx | hx
    · refine contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.prodMk (continuous_proj.comp continuous_snd)).continuousAt
        |>.eventually hx] with z hz
      rw [show T.grad (θ z.1) (proj z.2) = T.grad t (proj z.2) from funext hz, clockMatrix_self,
        mul_one, T.cover.turn_mul_transpose]
    · have hO := isOpen_univ.prod (T.cover.isOpen_source k) (X := Λ)
      have hb (i : Fin n) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ (fun z : Λ × Cover I M =>
          Manifold.frameDeriv (T.cover.gauge k) i (θ z.1 ∘ proj) z.2) (l, y) :=
        (InstantonKnot.contMDiffOn_mvfderiv_snd hO hθ.contMDiffOn (T.cover.isOpen_source k)
          ((T.cover.isLocalFrameOn_gauge k).contMDiffOn i) fun z hz => hz.2).contMDiffAt
            (hO.mem_nhds ⟨mem_univ l, hy⟩)
      have ha (i : Fin n) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ (fun z : Λ × Cover I M =>
          Manifold.frameDeriv (T.cover.gauge k) i (t ∘ proj) z.2) (l, y) :=
        (InstantonKnot.contMDiffAt_frameDeriv ((T.cover.isLocalFrameOn_gauge k).contMDiffAt
          (T.cover.isOpen_source k) hy i) ht.contMDiffAt).comp (l, y) contMDiffAt_snd
      have hS := ContMDiffAt.sum (t := Finset.univ) fun i _ => (ha i).mul (hb i)
      have h0 : ∑ i, Manifold.frameDeriv (T.cover.gauge k) i (t ∘ proj) y *
          Manifold.frameDeriv (T.cover.gauge k) i (θ l ∘ proj) y ≠ 0 := by
        have h3 := mulVec_dotProduct_mulVec (v := T.grad t (proj y)) (w := T.grad (θ l) (proj y))
          (T.cover.turn_mul_transpose k y)
        rw [← T.frameDeriv_gauge ht, ← T.frameDeriv_gauge (h1 l)] at h3
        exact h3.trans_ne hx.ne'
      refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j).add ((hS.inv₀ h0).mul
        (((ha i).sub (hb i)).mul (ha j)))).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact congrFun (congrFun ((mul_clockMatrix_mul_transpose
        (T.cover.turn_mul_transpose k z.2)).trans (congrArg₂ clockMatrix
          (T.frameDeriv_gauge ht k z.2) (T.frameDeriv_gauge (h1 z.1) k z.2)).symm) i) j
  refine ⟨fun l => ⟨fun x => clockMatrix (T.grad t x) (T.grad (θ l) x), fun x => ?_,
    fun k i j => (h2 k i j).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun y hy => ⟨mem_univ l, hy⟩⟩, h2, fun l => ⟨fun _ => rfl, fun {x} _ =>
        (h l x).imp_left fun hx => hx.self_of_nhds⟩⟩
  rcases h l x with hx | hx
  · rw [show T.grad (θ l) x = T.grad t x from funext hx.self_of_nhds, clockMatrix_self,
      Matrix.det_one]
    exact one_pos
  · exact det_clockMatrix_pos hx

omit [I.Boundaryless] in
/-- Where the new time differs from the old one by a constant the metric is the old one. -/
theorem IsClock.toFun_eq_one (h : T.IsClock t θ G U) {x : M} (hx : x ∈ U)
    (hθ : ∀ i, T.frameDeriv i θ x = T.frameDeriv i t x) : G.toFun x = 1 := by
  simp [h.toFun_eq hx, hθ, ← Pi.zero_def]

omit [I.Boundaryless] in
/-- The new metric can be reached along a line. -/
theorem IsClock.isStraight (h : T.IsClock t θ G U) {x : M} (hx : x ∈ U) :
    IsStraight (G.toFun x) := by
  rcases h.eq_or_pos hx with h1 | h1
  · exact (h.toFun_eq_one hx h1).symm ▸ IsStraight.one
  have h2 : 0 < T.grad t x ⬝ᵥ T.grad θ x := h1
  rw [h.toFun_eq hx, ← Matrix.smul_vecMulVec]
  refine isStraight_one_add_vecMulVec ?_
  show 0 < 1 + T.grad t x ⬝ᵥ (T.grad t x ⬝ᵥ T.grad θ x)⁻¹ • (T.grad t x - T.grad θ x)
  rw [dotProduct_smul, dotProduct_sub, smul_eq_mul, mul_sub, inv_mul_cancel₀ h2.ne', add_sub_cancel]
  exact mul_pos (inv_pos.2 h2) (dotProduct_self_pos h2)

/-- **Clocks after clocks.** -/
theorem IsClock.relative (h : T.IsClock t θ G U) (h' : T.IsClock t θ' G' U) :
    (T.stretch G).IsClock θ θ' (G.relative G') U := by
  have h1 (f : M → ℝ) (x : M) : (T.stretch G).grad f x = G.toFun x *ᵥ T.grad f x :=
    funext fun i => frameDeriv_stretch G i f x
  have h2 {x : M} (hx : x ∈ U) : (T.stretch G).grad θ x = T.grad t x ∧
      G'.toFun x = clockMatrix (T.grad t x) ((T.stretch G).grad θ' x) * G.toFun x ∧
      ((T.stretch G).grad θ' x = T.grad t x ∨ 0 < T.grad t x ⬝ᵥ (T.stretch G).grad θ' x) := by
    have h3 : G.toFun x = clockMatrix (T.grad t x) (T.grad θ x) := h.toFun_eq hx
    have h4 : G'.toFun x = clockMatrix (T.grad t x) (T.grad θ' x) := h'.toFun_eq hx
    have h5 := (h'.eq_or_pos hx).imp_left (funext (f := T.grad θ' x) (g := T.grad t x))
    rw [h1, h1]
    rcases h.eq_or_pos hx with h0 | h0
    · have h6 : T.grad θ x = T.grad t x := funext h0
      rw [h3, h6, clockMatrix_self, Matrix.one_mulVec, Matrix.one_mulVec, mul_one]
      exact ⟨rfl, h4, h5⟩
    · have h6 : 0 < T.grad t x ⬝ᵥ T.grad θ' x :=
        h5.elim (fun h7 => (dotProduct_self_pos h0).trans_eq (congrArg _ h7.symm)) id
      rw [h3, clockMatrix_mul_clockMatrix h0 h6, dotProduct_clockMatrix_mulVec h0]
      exact ⟨clockMatrix_mulVec_self h0, h4, .inr (mul_pos (mul_pos (inv_pos.2 h0)
        (dotProduct_self_pos h0)) h6)⟩
  refine ⟨fun {x} hx => ?_, fun {x} hx => ?_⟩
  · refine (congrArg (· * (G.toFun x)⁻¹) (h2 hx).2.1).trans ?_
    rw [Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos x).ne'.isUnit, ← (h2 hx).1]
    rfl
  · have h3 := (h2 hx).2.2
    rw [← (h2 hx).1] at h3
    exact h3.imp_left congrFun

end MetricFrame

end FurtherProofs.Orbifold
