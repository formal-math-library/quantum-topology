/-
Connections in other frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge

/-!
# Connections in other frames

Other frames of the manifold, other identifications of the fibres and another reference connection
change the one-form of a connection, but not its form in the gauges.  So the curvature is only
turned.

## Main definition

* `FurtherProofs.InstantonKnot.turnForm`: a one-form in other frames.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.localForm_regauge`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_regauge`: connections in other frames.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_localForm_eq`: connections for another
  reference connection.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace MeasureTheory Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- An imaginary quaternion is determined by its commutators. -/
theorem eq_of_forall_lie {p q : ℍ[ℝ]} (hp : p.re = 0) (hq : q.re = 0)
    (h : ∀ v : ℍ[ℝ], ⁅p, v⁆ = ⁅q, v⁆) : p = q := by
  refine sub_eq_zero.1 (QuaternionBundle.eq_zero_of_forall_lie (by simp [hp, hq]) fun v => ?_)
  have h1 := h v
  rw [Ring.lie_def, Ring.lie_def] at h1
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h1, sub_self]

/-- The one-form `A` in the frames which are turned by `S`, for the identifications of the fibres
which are changed by `U`. -/
def turnForm (S : M → Matrix (Fin n) (Fin n) ℝ) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => U x (∑ l, S x i l • A x l)

namespace QuaternionBundle

variable {S : M → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel M] fun x => S x i j)
  (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
  (hU : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun x => F.turn k x ((U x).symm p))
  (hmul : ∀ x p q, U x (p * q) = U x p * U x q)

theorem potential_regauge (k : T.Index) (i : Fin n) (x : M) :
    (F.regauge hS hm U hU hmul).potential k i x = ∑ l, S x i l • F.potential k l x := by
  refine eq_of_forall_lie rfl ?_ fun v => ?_
  · rw [← PropertyP.realPart_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ => by
      rw [map_smul, PropertyP.realPart_apply, re_potential, smul_zero]
  · have h : (F.regauge hS hm U hU hmul).form k i x v = ∑ l, S x i l • F.form k l x v := by
      show (∑ l, S x i l • F.form k l x) v = _
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    refine ((form_apply (F.regauge hS hm U hU hmul) k i x v).symm.trans h).trans ?_
    simp only [form_apply, Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

/-- **Connections in other frames** have the same form in the gauges. -/
theorem localForm_regauge (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k : T.Index) :
    (F.regauge hS hm U hU hmul).localForm k (turnForm S U A) = F.localForm k A := by
  funext i x
  have h : (F.regauge hS hm U hU hmul).localForm k (turnForm S U A) i x =
      ∑ j, (T.turn k x * (S x)ᵀ) i j • ∑ l, S x j l • (F.potential k l x + F.turn k x (A x l)) := by
    refine Finset.sum_congr rfl fun j _ => congrArg ((T.turn k x * (S x)ᵀ) i j • ·) ?_
    have h1 : (F.regauge hS hm U hU hmul).turn k x (turnForm S U A x j) =
        F.turn k x (∑ l, S x j l • A x l) :=
      congrArg (F.turn k x) ((U x).symm_apply_apply _)
    rw [potential_regauge, h1, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_add]
  rw [h, sum_smul_sum_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS x), mul_one]
  rfl

/-- **Connections for another reference connection** have the same form in the gauges. -/
theorem exists_localForm_eq {G : QuaternionBundle T} (hG : G.turn = F.turn)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ∃ B, ∀ k, G.localForm k B = F.localForm k A := by
  have hs (k : T.Index) (x : M) (p : ℍ[ℝ]) : ((F.turn k x).symm p).re = p.re := by
    rw [← F.re_turn k x, LinearIsometryEquiv.apply_symm_apply]
  have hsm (k : T.Index) (x : M) (p q : ℍ[ℝ]) : (F.turn k x).symm (p * q) =
      (F.turn k x).symm p * (F.turn k x).symm q :=
    (F.turn k x).injective (by simp [F.turn_mul])
  refine ⟨fun x => WithLp.toLp 2 fun i => A x i + (F.turn (T.index x) x).symm
    (F.potential (T.index x) i x - G.potential (T.index x) i x), fun k => ?_⟩
  funext i x
  set l := T.index (x : M)
  have h1 (j : Fin n) : F.turn k x ((F.turn l x).symm (F.potential l j x - G.potential l j x)) =
      F.potential k j x - G.potential k j x := by
    refine eq_of_forall_lie (by simp [hs]) (by simp) fun v => ?_
    set p := F.turn l x ((F.turn k x).symm v)
    have hp : F.turn k x ((F.turn l x).symm p) = v := by simp [p]
    have h2 := F.turn_form k l j x p x.2 (T.mem_source_index _)
    have h3 := G.turn_form k l j x p x.2 (T.mem_source_index _)
    rw [hG, hp, form_apply, form_apply] at h3
    rw [hp, form_apply, form_apply] at h2
    have h4 : ⁅F.turn k x ((F.turn l x).symm (F.potential l j x - G.potential l j x)), v⁆ =
        F.turn k x ((F.turn l x).symm ⁅F.potential l j x, p⁆) -
          F.turn k x ((F.turn l x).symm ⁅G.potential l j x, p⁆) := by
      conv_lhs => rw [← hp]
      simp only [Ring.lie_def, ← F.turn_mul, ← hsm, ← map_sub]
      congr 2
      noncomm_ring
    rw [h4, h2, h3]
    simp only [Ring.lie_def]
    noncomm_ring
  refine Finset.sum_congr rfl fun j _ => congrArg (T.turn k x i j • ·) ?_
  have h2 : G.turn k x = F.turn k x := by rw [hG]
  rw [h2]
  show G.potential k j x + F.turn k x (A x j + (F.turn l x).symm _) = _
  rw [map_add, h1]
  abel

variable [FiniteDimensional ℝ E]

/-- **The curvature in other frames.** -/
theorem curvature_regauge (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) (x : M) :
    (F.regauge hS hm U hU hmul).curvature (turnForm S U A) i j x =
      U x (∑ k, ∑ l, (S x i k * S x j l) • F.curvature A k l x) := by
  set k := T.index x
  set y : T.piece k := ⟨x, T.mem_source_index x⟩
  have h1 : (T.regauge S hS hm).gaugeFrame k = T.gaugeFrame k := by
    funext i y
    show ∑ j, (T.turn k y * (S y)ᵀ) i j • ∑ l, S y j l • T.frame l (y : M) = _
    rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS y), mul_one]
    rfl
  have h2 {e : Fin n → (y : T.piece k) → TangentSpace I y} (he : IsLocalFrameOn I E ∞ e univ)
      (h : e = T.gaugeFrame k) (B : Fin n → T.piece k → ℍ[ℝ]) (a b : Fin n) (z : T.piece k) :
      PropertyP.curvature he B a b z =
        PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) B a b z := by
    subst h
    rfl
  set C : Fin n → Fin n → ℍ[ℝ] := fun a b =>
    PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) a b y
  have h3 (a b : Fin n) : PropertyP.curvature ((T.regauge S hS hm).isLocalFrameOn_gaugeFrame k)
      ((F.regauge hS hm U hU hmul).localForm k (turnForm S U A)) a b y = C a b := by
    rw [localForm_regauge]
    exact h2 _ h1 _ a b y
  have h4 : (F.regauge hS hm U hU hmul).curvature (turnForm S U A) i j x =
      U x ((F.turn k x).symm (∑ a, ∑ b, ((T.turn k x * (S x)ᵀ) a i * (T.turn k x * (S x)ᵀ) b j) •
        C a b)) := by
    simp only [← h3]
    rfl
  have h5 (p q : Fin n) : F.curvature A p q x =
      (F.turn k x).symm (∑ a, ∑ b, (T.turn k x a p * T.turn k x b q) • C a b) := rfl
  rw [h4]
  simp only [h5, ← map_smul, ← map_sum]
  congr 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun p _ => (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => congrArg (· • C a b) ?_))))
  ring

/-- **Connections for another reference connection** have the same curvature. -/
theorem exists_isConnection_curvature_eq {G : QuaternionBundle T}
    (hG : G.turn = F.turn) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    ∃ B, G.IsConnection B ∧ G.curvature B = F.curvature A := by
  obtain ⟨B, hB⟩ := F.exists_localForm_eq hG A
  refine ⟨B, isConnection_iff.2 fun k => ?_, ?_⟩
  · rw [hB k]
    exact isConnection_iff.1 hA k
  · funext i j x
    rw [curvature, curvature, hB, hG]

/-- Connections in other frames. -/
theorem isConnection_regauge {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) : (F.regauge hS hm U hU hmul).IsConnection (turnForm S U A) :=
  isConnection_iff.2 fun k => by
    have h := isConnection_iff.1 hA k
    rw [← F.localForm_regauge hS hm U hU hmul A k] at h
    exact h

end QuaternionBundle

end FurtherProofs.InstantonKnot
