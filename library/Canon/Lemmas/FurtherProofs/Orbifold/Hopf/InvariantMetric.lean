/-
Riemannian metrics which are kept by a finite group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrthonormalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# Invariant metrics

A finite group which acts on a manifold and keeps an orientation keeps a Riemannian metric: the mean
of the metrics to which its elements carry a given one.

## Main result

* `FurtherProofs.Orbifold.exists_forall_isIsometry`: the metric.
-/

open scoped Manifold ContDiff Matrix MatrixOrder
open Set Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a composite in the frames. -/
theorem derivMatrix_comp (T : InstantonKnot.MetricFrame I M n) {r s : M → M} {x : M}
    (hr : MDifferentiableAt I I r (s x)) (hs : MDifferentiableAt I I s x) :
    T.derivMatrix T (r ∘ s) x = T.derivMatrix T s x * T.derivMatrix T r (s x) := by
  refine T.eq_of_sum_smul_frame_eq (x := r (s x)) fun i => ?_
  refine (mfderiv_frame_eq_sum T T (r ∘ s) x i).symm.trans ?_
  rw [sum_mul_smul, mfderiv_comp x hr hs]
  refine (congrArg (mfderiv I I r (s x)) (mfderiv_frame_eq_sum T T s x i)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    (map_smul _ _ _).trans (congrArg _ (mfderiv_frame_eq_sum T T r (s x) l))

/-- **A finite group which keeps an orientation keeps a metric.** -/
theorem exists_forall_isIsometry [T2Space M] [SigmaCompactSpace M] {G : Type} [Group G] [Finite G]
    [MulAction G M] {X : Type*} [TopologicalSpace X] {p : M → X} (h : IsFiniteQuotient I G p)
    (o : Manifold.Orientation I M) (ho : ∀ g : G, o.Preserves o (g • · : M → M))
    (hn : finrank ℝ E = n) (h0 : 0 < n) :
    ∃ T : InstantonKnot.MetricFrame I M n, T.IsOriented o ∧ ∀ g, T.IsIsometry T (h.move g) := by
  have := Fintype.ofFinite G
  obtain ⟨T, hT⟩ := MetricFrame.exists_isOriented o hn h0
  have hs (g : G) : ContMDiff I I ∞ (g • · : M → M) := h.contMDiff_smul g
  have hd (g : G) (x : M) : MDifferentiableAt I I (g • · : M → M) x :=
    (hs g).mdifferentiableAt (by simp)
  let D (g : G) (x : M) : Matrix (Fin n) (Fin n) ℝ := T.derivMatrix T (g • ·) x
  have hD (g : G) (x : M) : 0 < (D g x).det := by
    have h1 : T.IsPositive T (h.move g) := hT.isPositive hT (hs g).contMDiffOn
      (hs g⁻¹).contMDiffOn fun x _ => ho g x
    obtain ⟨B, hB, hB'⟩ := h1.exists_matrix x trivial
    rwa [show D g x = B from T.eq_of_sum_smul_frame_eq fun i =>
      (mfderiv_frame_eq_sum T T _ x i).symm.trans (hB' i)]
  have hm (g k : G) (x : M) : D (g * k) x = D k x * D g (k • x) := by
    refine Eq.trans ?_ (derivMatrix_comp T (hd g (k • x)) (hd k x))
    exact congrArg (fun r => T.derivMatrix T r x) (funext fun y => mul_smul g k y)
  let Q (g : G) : T.Stretch := (1 : T.Stretch).comap (hs g) (hD g)
  let P (x : M) : Matrix (Fin n) (Fin n) ℝ := ∑ g, ((D g x)⁻¹)ᵀ * (D g x)⁻¹
  have hp (g : G) (x : M) : (((D g x)⁻¹)ᵀ * (D g x)⁻¹).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self (D g x)⁻¹
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact (inv_pos.2 (hD g x)).ne'.isUnit)))
  have hQ (g : G) (x : M) : (Q g).toFun x * (Q g).toFun x = ((D g x)⁻¹)ᵀ * (D g x)⁻¹ := by
    have h1 : (1 : T.Stretch).comapMatrix T (g • ·) x = (D g x)⁻¹ := one_mul _
    refine Eq.trans ?_ (CFC.sqrt_mul_sqrt_self _ (hp g x).posSemidef.nonneg)
    rw [← h1]
    rfl
  have hpos (x : M) : (P x).PosDef := Matrix.posDef_sum Finset.univ_nonempty fun g _ => hp g x
  let S : T.Stretch := .ofGram T P hpos fun k i j => by
    refine (contMDiffOn_finsetSum (t := Finset.univ) fun g _ => contMDiffOn_finsetSum
      (t := Finset.univ) fun l _ => ((Q g).contMDiffOn_turned k i l).mul
        ((Q g).contMDiffOn_turned k l j)).congr fun x _ => ?_
    simp only [P, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, ← hQ]
    refine Finset.sum_congr rfl fun g _ => ?_
    show _ = ∑ l, (Q g).turned k x i l * (Q g).turned k x l j
    rw [← Matrix.mul_apply]
    refine congrFun (congrFun ?_ i) j
    calc _ = T.turn k x * (Q g).toFun x * ((T.turn k x)ᵀ * T.turn k x) * (Q g).toFun x *
          (T.turn k x)ᵀ := by
          rw [transpose_mul_of_mem (T.turn_mem k x), mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Stretch.turned, Matrix.mul_assoc]
  have hS (x : M) : (S.toFun x)ᵀ * S.toFun x = P x := by
    have h1 : (CFC.sqrt (P x))ᵀ = CFC.sqrt (P x) := by
      simpa using (posDef_sqrt (hpos x)).isHermitian.eq
    show (CFC.sqrt (P x))ᵀ * CFC.sqrt (P x) = P x
    rw [h1, CFC.sqrt_mul_sqrt_self _ (hpos x).posSemidef.nonneg]
  have hSc (g : G) (x : M) : (S.comap (hs g) (hD g)).toFun x = S.toFun x := by
    refine congrArg CFC.sqrt ?_
    calc (S.comapMatrix T (g • ·) x)ᵀ * S.comapMatrix T (g • ·) x
        = ((D g x)⁻¹)ᵀ * ((S.toFun (g • x))ᵀ * S.toFun (g • x)) * (D g x)⁻¹ := by
          simp only [Stretch.comapMatrix, Matrix.transpose_mul, Matrix.mul_assoc, D]
      _ = ∑ k, ((D (k * g) x)⁻¹)ᵀ * (D (k * g) x)⁻¹ := by
          rw [hS, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hm, Matrix.mul_inv_rev, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = P x := Equiv.sum_comp (Equiv.mulRight g) fun k => ((D k x)⁻¹)ᵀ * (D k x)⁻¹
  refine ⟨T.stretch S, hT.stretch S, fun g => ⟨(hs g).contMDiffOn, (hs g⁻¹).contMDiffOn,
    fun x _ => ⟨S.comapTurn (hs g) (hD g) x, S.comapTurn_mem (hs g) (hD g) x, fun i => ?_⟩⟩⟩
  have h1 := S.comap_mul_derivMatrix (hs g) (hD g) x
  rw [hSc] at h1
  show mfderiv I I (g • · : M → M) x (∑ j, S.toFun x i j • T.frame j x) =
    ∑ l, S.comapTurn (hs g) (hD g) x i l • ∑ j, S.toFun (g • x) l j • T.frame j (g • x)
  rw [← sum_mul_smul, ← h1, sum_mul_smul, map_sum]
  exact Finset.sum_congr rfl fun l _ =>
    (map_smul _ _ _).trans (congrArg _ (mfderiv_frame_eq_sum T T _ x l))

end FurtherProofs.Orbifold
