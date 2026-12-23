/-
Spin-c structures on a four-manifold with another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Twist
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Spinc

/-!
# Spin-c structures for another metric

A spin-c structure on a Riemannian four-manifold gives one for every other metric, with the same
spinors.  The Levi-Civita connections of the two metrics differ by a form with values in the skew
matrices.  A skew matrix acts on vectors, which are quaternions, by `v ↦ α v - v β` with imaginary
`α` and `β`, and so on the positive and negative spinors by left multiplication with `α` and `β`.

## Main definitions

* `FurtherProofs.MonopoleKnot.leftPart`, `FurtherProofs.MonopoleKnot.rightPart`: `α` and `β`.
* `FurtherProofs.MonopoleKnot.stretchForm`: the difference of the Levi-Civita connections.
* `FurtherProofs.MonopoleKnot.SpincBundle.stretch`: the spin-c structure for another metric.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.deriv_stretch_plus`,
  `FurtherProofs.MonopoleKnot.SpincBundle.deriv_stretch_minus`: its covariant derivatives.
* `FurtherProofs.MonopoleKnot.SpincBundle.covariant_stretch`: they are the same where the metric
  does not change.
-/

open scoped Manifold ContDiff Quaternion Matrix RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The imaginary quaternion `α` for which a skew matrix acts on vectors by `v ↦ α v - v β`. -/
def leftPart : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)).symm.toLinearMap ∘ₗ LinearMap.pi
    ![0, (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 1 0 + Matrix.entryLinearMap ℝ ℝ 3 2),
      (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 2 0 + Matrix.entryLinearMap ℝ ℝ 1 3),
      (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 3 0 + Matrix.entryLinearMap ℝ ℝ 2 1)]

/-- The imaginary quaternion `β` for which a skew matrix acts on vectors by `v ↦ α v - v β`. -/
def rightPart : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℍ[ℝ] :=
  (QuaternionAlgebra.linearEquivTuple (-1) 0 (-1)).symm.toLinearMap ∘ₗ LinearMap.pi
    ![0, (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 3 2 - Matrix.entryLinearMap ℝ ℝ 1 0),
      (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 1 3 - Matrix.entryLinearMap ℝ ℝ 2 0),
      (2⁻¹ : ℝ) • (Matrix.entryLinearMap ℝ ℝ 2 1 - Matrix.entryLinearMap ℝ ℝ 3 0)]

/-- A skew matrix acts on vectors by two imaginary quaternions. -/
theorem toQuaternion_mulVec {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Bᵀ = -B)
    (v : PiLp 2 fun _ : Fin 4 => ℝ) : toQuaternion (WithLp.toLp 2 (B.mulVec v)) =
      leftPart B * toQuaternion v - toQuaternion v * rightPart B := by
  have h (i j : Fin 4) : B i j = -B j i := congrFun (congrFun hB j) i
  have h0 (i : Fin 4) : B i i = 0 := by linarith [h i i]
  have hv (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧ (toQuaternion v).imI = v 1 ∧
      (toQuaternion v).imJ = v 2 ∧ (toQuaternion v).imK = v 3 := ⟨rfl, rfl, rfl, rfl⟩
  have hl : (leftPart B).re = 0 ∧ (leftPart B).imI = 2⁻¹ * (B 1 0 + B 3 2) ∧
      (leftPart B).imJ = 2⁻¹ * (B 2 0 + B 1 3) ∧ (leftPart B).imK = 2⁻¹ * (B 3 0 + B 2 1) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hr : (rightPart B).re = 0 ∧ (rightPart B).imI = 2⁻¹ * (B 3 2 - B 1 0) ∧
      (rightPart B).imJ = 2⁻¹ * (B 1 3 - B 2 0) ∧ (rightPart B).imK = 2⁻¹ * (B 2 1 - B 3 0) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have hw (i : Fin 4) : B.mulVec v i = B i 0 * v 0 + B i 1 * v 1 + B i 2 * v 2 + B i 3 * v 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ext
  · simp only [Quaternion.re_sub, Quaternion.re_mul, hv, hl, hr, hw, h0, h 0 1, h 0 2, h 0 3]
    ring
  · simp only [Quaternion.imI_sub, Quaternion.imI_mul, hv, hl, hr, hw, h0, h 1 2]
    ring
  · simp only [Quaternion.imJ_sub, Quaternion.imJ_mul, hv, hl, hr, hw, h0, h 2 3]
    ring
  · simp only [Quaternion.imK_sub, Quaternion.imK_mul, hv, hl, hr, hw, h0, h 3 1]
    ring

/-- An imaginary quaternion that commutes with all quaternions is zero. -/
theorem eq_zero_of_forall_mul_comm {c : ℍ[ℝ]} (h : ∀ w, c * w = w * c) (h0 : c.re = 0) : c = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℍ[ℝ], v.re = 0 ∧ v.imI = 0 ∧ v.imJ = 1 ∧ v.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h3 := congrArg (fun w : ℍ[ℝ] => w.imJ) (h u)
  have h4 := congrArg (fun w : ℍ[ℝ] => w.imK) (h u)
  have h5 := congrArg (fun w : ℍ[ℝ] => w.imK) (h v)
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, hu, hv] at h3 h4 h5
  exact Quaternion.ext _ _ h0 (by change c.imI = 0; linarith) (by change c.imJ = 0; linarith)
    (by change c.imK = 0; linarith)

/-- Left multiplication with an imaginary quaternion is skew. -/
theorem inner_mul_add_inner_mul {q : ℍ[ℝ]} (hq : q.re = 0)
    (p p' : ℍ[ℝ]) : ⟪q * p, p'⟫ + ⟪p, q * p'⟫ = 0 := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hq]
  ring

/-- The Clifford relation of a skew matrix. -/
theorem rightPart_mul_clifford {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : Bᵀ = -B)
    (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) : rightPart B * clifford v p =
      clifford (WithLp.toLp 2 (B.mulVec v)) p + clifford v (leftPart B * p) := by
  have h1 : star (leftPart B) = -leftPart B := Quaternion.star_eq_neg.2 rfl
  have h2 : star (rightPart B) = -rightPart B := Quaternion.star_eq_neg.2 rfl
  rw [clifford_apply, clifford_apply, clifford_apply, toQuaternion_mulVec hB, star_sub, star_mul,
    star_mul, h1, h2]
  noncomm_ring

/-- **Spinors and rotations.**  Isometries of the spinors that turn the Clifford multiplication by a
rotation turn the actions of skew matrices by it. -/
theorem spin_conj {R B : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (hB : Bᵀ = -B)
    {ρ : (PiLp 2 fun _ : Fin 4 => ℝ) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin 4 => ℝ}
    (hρ : ∀ v, ρ v = WithLp.toLp 2 (R.mulVec v)) {U U' : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ v p, U' (clifford v p) = clifford (ρ v) (U p)) :
    (∀ p, U (leftPart B * p) = leftPart (R * B * Rᵀ) * U p) ∧
      ∀ p, U' (rightPart B * p) = rightPart (R * B * Rᵀ) * U' p := by
  have hq : ∀ q, ∃ v, toQuaternion v = q := Quaternion.linearIsometryEquivTuple.symm.surjective
  have hn (v : PiLp 2 fun _ : Fin 4 => ℝ) :
      Quaternion.normSq (toQuaternion (ρ v)) = Quaternion.normSq (toQuaternion v) := by
    have h (v : PiLp 2 fun _ : Fin 4 => ℝ) : ‖toQuaternion v‖ = ‖v‖ :=
      LinearIsometryEquiv.norm_map _ v
    rw [Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_eq_norm_mul_self, h, h,
      LinearIsometryEquiv.norm_map]
  have h2 (v : PiLp 2 fun _ : Fin 4 => ℝ) (p : ℍ[ℝ]) :
      U (toQuaternion v * p) = toQuaternion (ρ v) * U' p := by
    have h3 := congrArg (toQuaternion (ρ v) * ·) (hU v (toQuaternion v * p))
    simp only [clifford_apply, ← mul_assoc, Quaternion.star_mul_self, Quaternion.self_mul_star,
      hn, Quaternion.coe_mul_eq_smul, map_smul, mul_smul_comm] at h3
    rcases eq_or_ne (toQuaternion v) 0 with h5 | h5
    · have h6 := hn v
      rw [h5, map_zero, Quaternion.normSq_eq_zero] at h6
      rw [h5, h6, zero_mul, zero_mul, map_zero]
    · exact (smul_right_injective _ (Quaternion.normSq_ne_zero.2 h5) h3).symm
  obtain ⟨a, ha⟩ := hq (leftPart B)
  obtain ⟨b, hb⟩ := hq (star (rightPart B))
  obtain ⟨o, ho⟩ := hq 1
  have h3 (p : ℍ[ℝ]) : U' p = star (toQuaternion (ρ o)) * U p := by
    have h := hU o p
    rwa [clifford_apply, ho, star_one, one_mul] at h
  have h4 (p : ℍ[ℝ]) : U p = toQuaternion (ρ o) * U' p := by
    have h := h2 o p
    rwa [ho, one_mul] at h
  have h5 (p : ℍ[ℝ]) : U (leftPart B * p) =
      toQuaternion (ρ a) * star (toQuaternion (ρ o)) * U p := by
    rw [← ha, h2, h3, mul_assoc]
  have h6 (p : ℍ[ℝ]) : U' (rightPart B * p) =
      star (toQuaternion (ρ b)) * toQuaternion (ρ o) * U' p := by
    have h := hU b p
    rw [clifford_apply, hb, star_star] at h
    rw [h, h4, clifford_apply, mul_assoc]
  have hB' : (R * B * Rᵀ)ᵀ = -(R * B * Rᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  set γ := toQuaternion (ρ a) * star (toQuaternion (ρ o))
  set δ := star (toQuaternion (ρ b)) * toQuaternion (ρ o)
  have h7 (w : ℍ[ℝ]) : (δ - rightPart (R * B * Rᵀ)) * w = w * (γ - leftPart (R * B * Rᵀ)) := by
    obtain ⟨v, hv⟩ := hq (star w)
    obtain ⟨v, rfl⟩ := ρ.surjective v
    have hw (p : ℍ[ℝ]) : clifford (ρ v) p = w * p := by rw [clifford_apply, hv, star_star]
    have h8 := congrArg U' (rightPart_mul_clifford hB v (U.symm 1))
    have h9 := rightPart_mul_clifford hB' (ρ v) 1
    have h10 : WithLp.toLp 2 ((R * B * Rᵀ).mulVec (ρ v)) = ρ (WithLp.toLp 2 (B.mulVec v)) := by
      rw [hρ, hρ]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hR, Matrix.mul_one]
    rw [h6, map_add, hU, hU, hU, h5, LinearIsometryEquiv.apply_symm_apply, hw, hw, mul_one,
      mul_one] at h8
    rw [h10, hw, hw, mul_one, mul_one] at h9
    rw [sub_mul, h8, h9, mul_sub]
    abel
  have h8 : δ - rightPart (R * B * Rᵀ) = γ - leftPart (R * B * Rᵀ) := by
    have h := h7 1
    rwa [mul_one, one_mul] at h
  have h9 : γ.re = 0 := by
    have h (v w : PiLp 2 fun _ : Fin 4 => ℝ) :
        (toQuaternion v * star (toQuaternion w)).re = ⟪v, w⟫ :=
      Quaternion.linearIsometryEquivTuple.symm.inner_map_map v w
    rw [h, LinearIsometryEquiv.inner_map_map, ← h, ha, ho, star_one, mul_one]
    rfl
  have h10 : γ - leftPart (R * B * Rᵀ) = 0 := by
    refine eq_zero_of_forall_mul_comm (fun w => ?_) ?_
    · rw [← h7, h8]
    · rw [Quaternion.re_sub, h9]
      exact sub_zero 0
  rw [h10] at h8
  exact ⟨fun p => by rw [h5, sub_eq_zero.1 h10], fun p => by rw [h6, sub_eq_zero.1 h8]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} (G : T.Stretch)

/-- The difference of the Levi-Civita connections of the two metrics in a gauge, along the new
frames. -/
def gaugeStretchForm (k : T.Index) (i : Fin 4) (x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  (T.stretch G).connection k i x - ∑ j, G.toFun x i j • T.connection k j x

/-- The difference of the Levi-Civita connections of the two metrics along the new frames. -/
def stretchForm (i : Fin 4) (x : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  (T.turn (T.index x) x)ᵀ * gaugeStretchForm G (T.index x) i x * T.turn (T.index x) x

variable {G} {x : M} {k : T.Index}

omit [CompleteSpace E] in
/-- The difference of the connections has values in the skew matrices. -/
theorem transpose_gaugeStretchForm (k : T.Index) (i : Fin 4) (x : M) :
    (gaugeStretchForm G k i x)ᵀ = -gaugeStretchForm G k i x := by
  have h (T : MetricFrame I M 4) (k : T.Index) (i : Fin 4) :
      (T.connection k i x)ᵀ = -T.connection k i x :=
    Matrix.ext fun a b => T.connection_swap k i b a x
  have h1 := h (T.stretch G) k i
  simp only [gaugeStretchForm, Matrix.transpose_sub, Matrix.transpose_sum, Matrix.transpose_smul, h,
    h1, smul_neg, Finset.sum_neg_distrib]
  abel

/-- The difference is a tensor. -/
theorem turn_mul_stretchForm (hk : x ∈ T.source k) (i : Fin 4) :
    T.turn k x * stretchForm G i x * (T.turn k x)ᵀ = gaugeStretchForm G k i x := by
  set l := T.index x with hl'
  have hl : x ∈ T.source l := T.mem_source_index x
  set A := T.change k l x with hA
  let d (e : Fin 4 → (x : M) → TangentSpace I x) (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
    fun j m => frameDeriv e i (fun y => T.change k l y j m) x
  have h1 : (T.stretch G).connection k i x * A =
      A * (T.stretch G).connection l i x + d (T.stretch G).frame i :=
    Matrix.ext fun j m => (T.stretch G).connection_change hk hl i j m
  have h2 (j : Fin 4) : T.connection k j x * A = A * T.connection l j x + d T.frame j :=
    Matrix.ext fun a m => T.connection_change hk hl j a m
  have h3 : d (T.stretch G).frame i = ∑ j, G.toFun x i j • d T.frame j := by
    refine Matrix.ext fun a m => (frameDeriv_stretch G i _ x).trans ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply]
    rfl
  have h4 : gaugeStretchForm G k i x * A = A * gaugeStretchForm G l i x := by
    simp only [gaugeStretchForm, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
      Matrix.mul_smul, h1, h2, h3, smul_add, Finset.sum_add_distrib]
    abel
  have h5 : A * A.transpose = 1 := T.change_mul_transpose k l x
  have h6 : T.turn k x * stretchForm G i x * (T.turn k x)ᵀ =
      A * gaugeStretchForm G l i x * A.transpose := by
    simp only [stretchForm, hA, MetricFrame.change, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← hl']
  rw [h6, ← h4, Matrix.mul_assoc, h5, Matrix.mul_one]

omit [CompleteSpace E] in
/-- The values of the tensor are skew matrices. -/
theorem transpose_stretchForm (i : Fin 4) (x : M) : (stretchForm G i x)ᵀ = -stretchForm G i x := by
  rw [stretchForm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_gaugeStretchForm, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Linear functions of the difference of the connections are smooth in the gauges. -/
theorem contMDiffOn_stretchForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] V) (k : T.Index) (i : Fin 4) : ContMDiffOn I 𝓘(ℝ, V) ∞
      (fun x => ∑ j, T.turn k x i j • L (gaugeStretchForm G k j x)) (T.source k) := by
  have h (x : M) (a b : Fin 4) : (∑ j, T.turn k x i j • gaugeStretchForm G k j x) a b =
      (T.stretch G).leviCivita k i a b x -
        ∑ m, (T.turn k x * G.toFun x * (T.turn k x)ᵀ) i m * T.leviCivita k m a b x := by
    have h1 := sum_mul_smul (T.turn k x * G.toFun x * (T.turn k x)ᵀ) (T.turn k x)
      (fun l => T.connection k l x a b) i
    rw [Matrix.mul_assoc, T.transpose_mul_turn, Matrix.mul_one, sum_mul_smul] at h1
    simp only [smul_eq_mul, T.sum_turn_mul_connection] at h1
    have h2 : ∑ j, T.turn k x i j * (T.stretch G).connection k j x a b = _ :=
      (T.stretch G).sum_turn_mul_connection k i a b x
    refine Eq.trans ?_ (congrArg₂ (· - ·) h2 h1)
    rw [← Finset.sum_sub_distrib, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, Matrix.smul_apply, gaugeStretchForm, Matrix.sub_apply, Matrix.sum_apply]
    rfl
  have h1 (N : Matrix (Fin 4) (Fin 4) ℝ) : L N = ∑ a, ∑ b, N a b • L (Matrix.single a b 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single N]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have h2 (x : M) : ∑ j, T.turn k x i j • L (gaugeStretchForm G k j x) =
      ∑ a, ∑ b, ((T.stretch G).leviCivita k i a b x -
        ∑ m, (T.turn k x * G.toFun x * (T.turn k x)ᵀ) i m * T.leviCivita k m a b x) •
          L (Matrix.single a b 1) := by
    have h3 := h1 (∑ j, T.turn k x i j • gaugeStretchForm G k j x)
    simp only [map_sum, map_smul, h] at h3
    exact h3
  simp only [h2]
  refine contMDiffOn_finsetSum fun a _ => contMDiffOn_finsetSum fun b _ => ContMDiffOn.smul
    (ContMDiffOn.sub (fun x hx => ?_) (contMDiffOn_finsetSum fun m _ =>
      (G.contMDiffOn k i m).mul fun x hx => ?_)) contMDiffOn_const
  · exact ((T.stretch G).contMDiffAt_leviCivita hx i a b).contMDiffWithinAt
  · exact (T.contMDiffAt_leviCivita hx m a b).contMDiffWithinAt

omit [CompleteSpace E] in
/-- Where the metric does not change, the Levi-Civita connection stays the same. -/
theorem stretchForm_eq_zero (h : ∀ᶠ y in 𝓝 x, G.toFun y = 1) (i : Fin 4) :
    stretchForm G i x = 0 := by
  have h0 (y : M) (hy : G.toFun y = 1) (a : Fin 4) : (T.stretch G).frame a y = T.frame a y := by
    have h : (T.stretch G).frame a y = ∑ j, G.toFun y a j • T.frame j y := rfl
    rw [h, hy]
    simp [Matrix.one_apply]
  have h1 (k : T.Index) (a : Fin 4) : (T.stretch G).gauge k a =ᶠ[𝓝 x] T.gauge k a := by
    filter_upwards [h] with y hy
    exact Finset.sum_congr rfl fun j _ => congrArg (T.turn k y a j • ·) (h0 y hy j)
  have h2 (k : T.Index) (a b m : Fin 4) :
      (T.stretch G).bracket k a b m x = T.bracket k a b m x := by
    refine (((T.stretch G).isLocalFrameOn_gauge k).coeff_eq_of_eq (T.isLocalFrameOn_gauge k)
      (fun a => (h1 k a).self_of_nhds) (t := VectorField.mlieBracket I ((T.stretch G).gauge k a)
        ((T.stretch G).gauge k b)) m).trans ?_
    exact congrArg _ ((h1 k a).mlieBracket_vectorField_eq (h1 k b))
  have h3 (k : T.Index) : gaugeStretchForm G k i x = 0 := by
    have h4 : (T.stretch G).connection k i x = T.connection k i x := Matrix.ext fun j m => by
      refine Finset.sum_congr rfl fun a _ => congrArg (T.turn k x a i * ·) ?_
      simp only [MetricFrame.leviCivita, h2]
    rw [gaugeStretchForm, h4, h.self_of_nhds]
    simp [Matrix.one_apply]
  rw [stretchForm, h3, Matrix.mul_zero, Matrix.zero_mul]

namespace SpincBundle

variable (S : SpincBundle T)

/-- The actions of the difference of the connections on spinors in a gauge. -/
theorem turn_stretchForm_mul (hk : x ∈ T.source k) (i : Fin 4) :
    (∀ p, S.plus.turn k x (leftPart (stretchForm G i x) * p) =
      leftPart (gaugeStretchForm G k i x) * S.plus.turn k x p) ∧
    ∀ p, S.minus.turn k x (rightPart (stretchForm G i x) * p) =
      rightPart (gaugeStretchForm G k i x) * S.minus.turn k x p := by
  rw [← turn_mul_stretchForm hk]
  exact spin_conj (T.transpose_mul_turn k x) (transpose_stretchForm i x)
    (ρ := (MetricBundle.trivial T ℝ).forms.turn k x) (fun v => rfl)
    (S.isParallelPairing_clifford.turn hk)

variable (G) in
/-- The change of the connection on the positive spinors. -/
theorem isSkewForm_left : (S.plus.stretch G).IsSkewForm fun i x =>
    -(LinearMap.mul ℝ ℍ[ℝ] (leftPart (stretchForm G i x))) where
  contMDiffOn k i p := by
    refine (contMDiffOn_stretchForm (G := G) (-((LinearMap.mul ℝ ℍ[ℝ]).flip p ∘ₗ leftPart)) k
      i).congr fun x hx => Finset.sum_congr rfl fun j _ => congrArg (T.turn k x i j • ·) ?_
    have h := (S.turn_stretchForm_mul (G := G) hx j).1 ((S.plus.turn k x).symm p)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (map_neg (S.plus.turn k x) _).trans (congrArg Neg.neg h)
  inner i x p q := by
    have h := inner_mul_add_inner_mul (q := leftPart (stretchForm G i x)) rfl p q
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, ← neg_add]
    exact neg_eq_zero.2 h

variable (G) in
/-- The change of the connection on the negative spinors. -/
theorem isSkewForm_right : (S.minus.stretch G).IsSkewForm fun i x =>
    -(LinearMap.mul ℝ ℍ[ℝ] (rightPart (stretchForm G i x))) where
  contMDiffOn k i p := by
    refine (contMDiffOn_stretchForm (G := G) (-((LinearMap.mul ℝ ℍ[ℝ]).flip p ∘ₗ rightPart)) k
      i).congr fun x hx => Finset.sum_congr rfl fun j _ => congrArg (T.turn k x i j • ·) ?_
    have h := (S.turn_stretchForm_mul (G := G) hx j).2 ((S.minus.turn k x).symm p)
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact (map_neg (S.minus.turn k x) _).trans (congrArg Neg.neg h)
  inner i x p q := by
    have h := inner_mul_add_inner_mul (q := rightPart (stretchForm G i x)) rfl p q
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, ← neg_add]
    exact neg_eq_zero.2 h

/-- The new connection on the positive spinors in a gauge. -/
theorem form_twist_left (hk : x ∈ T.source k) (i : Fin 4) (p : ℍ[ℝ]) :
    ((S.plus.stretch G).twist (S.isSkewForm_left G)).form k i x p =
      ∑ j, G.toFun x i j • S.plus.form k j x p - leftPart (gaugeStretchForm G k i x) * p := by
  have h := (S.turn_stretchForm_mul (G := G) hk i).1 ((S.plus.turn k x).symm p)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have h1 : (∑ j, G.toFun x i j • S.plus.form k j x) p =
      ∑ j, G.toFun x i j • S.plus.form k j x p := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← h, ← h1, sub_eq_add_neg, ← map_neg]
  rfl

/-- The new connection on the negative spinors in a gauge. -/
theorem form_twist_right (hk : x ∈ T.source k) (i : Fin 4) (p : ℍ[ℝ]) :
    ((S.minus.stretch G).twist (S.isSkewForm_right G)).form k i x p =
      ∑ j, G.toFun x i j • S.minus.form k j x p - rightPart (gaugeStretchForm G k i x) * p := by
  have h := (S.turn_stretchForm_mul (G := G) hk i).2 ((S.minus.turn k x).symm p)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have h1 : (∑ j, G.toFun x i j • S.minus.form k j x) p =
      ∑ j, G.toFun x i j • S.minus.form k j x p := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← h, ← h1, sub_eq_add_neg, ← map_neg]
  rfl

variable (G) in
/-- The spin-c structure for another metric. -/
def stretch : SpincBundle (T.stretch G) where
  plus := (S.plus.stretch G).twist (S.isSkewForm_left G)
  minus := (S.minus.stretch G).twist (S.isSkewForm_right G)
  isParallel_plus := by
    refine ⟨fun {k x} hx p => S.isParallel_plus.turn hx p, fun {k x} hx i p => ?_⟩
    refine (S.form_twist_left hx i _).trans (Eq.trans ?_
      (congrArg (phase Complex.I) (S.form_twist_left hx i p)).symm)
    have h (j : Fin 4) := S.isParallel_plus.form hx j p
    simp only [h, map_sub, map_sum, map_smul]
    simp only [phase_apply, mul_assoc]
  isParallelPairing_clifford := by
    refine ⟨fun {k x} hx v p => S.isParallelPairing_clifford.turn hx v p,
      fun {k x} hx i v p => ?_⟩
    refine (S.form_twist_right hx i _).trans (Eq.trans ?_
      (congrArg (fun q => _ + clifford v q) (S.form_twist_left hx i p)).symm)
    have h (j : Fin 4) := S.isParallelPairing_clifford.form hx j v p
    have h1 (T : MetricFrame I M 4) (k : T.Index) (j : Fin 4) :
        (MetricBundle.trivial T ℝ).forms.form k j x v =
          -WithLp.toLp 2 ((T.connection k j x).mulVec v) := by
      ext a
      rw [MetricBundle.forms_form_apply]
      simp [Matrix.mulVec, dotProduct]
    have h2 := rightPart_mul_clifford (transpose_gaugeStretchForm (G := G) k i x) v p
    have h3 : WithLp.toLp 2 ((gaugeStretchForm G k i x).mulVec v) =
        WithLp.toLp 2 (((T.stretch G).connection k i x).mulVec v) +
          ∑ j, G.toFun x i j • (MetricBundle.trivial T ℝ).forms.form k j x v := by
      have h4 (j : Fin 4) := h1 T k j
      simp only [h4, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, gaugeStretchForm,
        Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, WithLp.toLp_sub, WithLp.toLp_sum,
        WithLp.toLp_smul]
    rw [h2, h1, h3]
    simp only [h, map_add, map_sub, map_neg, map_sum, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_add,
      Finset.sum_add_distrib]
    abel

/-- The covariant derivatives of positive spinors for the other metric. -/
theorem deriv_stretch_plus (i : Fin 4) (f : M → ℍ[ℝ]) (x : M) : (S.stretch G).plus.deriv i f x =
    ∑ j, G.toFun x i j • S.plus.deriv j f x - leftPart (stretchForm G i x) * f x := by
  refine (MetricBundle.deriv_twist (S.isSkewForm_left G) i f x).trans ?_
  rw [MetricBundle.deriv_stretch, sub_eq_add_neg]
  rfl

/-- The covariant derivatives of negative spinors for the other metric. -/
theorem deriv_stretch_minus (i : Fin 4) (f : M → ℍ[ℝ]) (x : M) : (S.stretch G).minus.deriv i f x =
    ∑ j, G.toFun x i j • S.minus.deriv j f x - rightPart (stretchForm G i x) * f x := by
  refine (MetricBundle.deriv_twist (S.isSkewForm_right G) i f x).trans ?_
  rw [MetricBundle.deriv_stretch, sub_eq_add_neg]
  rfl

/-- Where the metric does not change, the covariant derivatives stay the same. -/
theorem covariant_stretch (h : ∀ᶠ y in 𝓝 x, G.toFun y = 1) (a : M → PiLp 2 fun _ : Fin 4 => ℝ)
    (f : M → ℍ[ℝ]) (i : Fin 4) : (S.stretch G).covariant a f i x = S.covariant a f i x := by
  rw [covariant, deriv_stretch_plus, stretchForm_eq_zero h, h.self_of_nhds, covariant]
  simp [Matrix.one_apply]

end SpincBundle

end FurtherProofs.MonopoleKnot
