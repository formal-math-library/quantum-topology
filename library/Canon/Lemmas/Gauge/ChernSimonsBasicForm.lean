/-
The Chern–Simons values of flat connections in the basic invariant form.
-/
import Canon.Gauge.ChernSimonsValues
import Canon.Lemmas.Gauge.BasicForm
import Canon.Lemmas.Gauge.CompactSimpleLieAlgebra
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.Integral.ProductStokes.Core

/-!
# The Chern–Simons values in the basic form

For a compact, simple, simply connected group of matrices the trace form is the Dynkin index times
the basic invariant form, so that dividing the Chern–Simons functional of the trace by the Dynkin
index gives the functional of the basic form.

## Main result

* `Gauge.flatChernSimonsValues_eq_basicForm`: the Chern–Simons values, with the integral of the
  basic form.
-/

open LieAlgebra LieAlgebra.IsKilling
open scoped Manifold ContDiff Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Gauge

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The Dynkin index of a group with simple complexified Lie algebra is not zero. -/
theorem dynkinIndex_ne_zero {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} [IsSimple ℂ L]
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) {T : LieSubalgebra ℂ L}
    {B : LinearMap.BilinForm ℂ L} (hB : T.IsLongRootNormalized B) : dynkinIndex G ≠ 0 := by
  intro h0
  obtain ⟨m, hm, hmB⟩ := FurtherProofs.CompactFactors.exists_trace_mul_eq hB (φ := L.incl)
    Subtype.val_injective
  obtain ⟨h, -, -, -, h2⟩ := (isLeast_apply_self_of_isSl2Triple hB).1
  have h := (hmB h h).symm.trans (trace_mul_eq_dynkinIndex_mul_of_isLongRootNormalized hL hB h h)
  rw [h2, h0] at h
  simp [hm.ne'] at h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a flat connection the two-form `dA + (2 / 3) A ∧ A` has its values in the complexified Lie
algebra. -/
theorem Connection.IsFlat.extDeriv_add_mem {A : Connection I M G} (hA : A.IsFlat)
    {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : lieAlgebra G ⊆ L) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    (Manifold.extDeriv I A.toFun + (2 / 3 : ℝ) • Manifold.wedgeOne I
      (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun) x v ∈ L := by
  set W := Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun
    A.toFun
  have h1 : Manifold.extDeriv I A.toFun x v + W x v = 0 :=
    congrArg (fun f : TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => f v) (hA x)
  have h2 : W x v ∈ L := by
    have hv : v = ![v 0, v 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hv, Manifold.wedgeOne_apply_one]
    exact L.lie_mem (hL (A.mem_lieAlgebra' _ _)) (hL (A.mem_lieAlgebra' _ _))
  have h3 : (Manifold.extDeriv I A.toFun + (2 / 3 : ℝ) • W) x v = (-1 / 3 : ℂ) • W x v := by
    change Manifold.extDeriv I A.toFun x v + (2 / 3 : ℝ) • W x v = _
    rw [eq_neg_of_add_eq_zero_left h1]
    ext i j
    simp
    ring
  exact h3 ▸ L.smul_mem _ h2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [T2Space M]
  [SigmaCompactSpace M]

/-- The Chern–Simons functional of a flat connection, when the trace form is a multiple of another
bilinear form on the complexified Lie algebra. -/
theorem Connection.IsFlat.chernSimons_eq {A : Connection I M G} (hA : A.IsFlat)
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} (hL : lieAlgebra G ⊆ L) {r : ℝ}
    {β : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ}
    (hβ : ∀ X ∈ L, ∀ Y ∈ L, (X * Y).trace = r * β X Y) :
    chernSimons o A = r * (1 / (8 * Real.pi ^ 2) * Manifold.integral I o
      (Manifold.wedgeOne I β A.toFun (Manifold.extDeriv I A.toFun) +
        (2 / 3 : ℝ) • Manifold.wedgeOne I β A.toFun
          (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun))) := by
  rw [chernSimons, mul_left_comm, ← Complex.real_smul, ← Manifold.integral_smul_top o hE.symm]
  congr 2
  funext x
  ext v
  have h0 : chernSimons.form A x v = (Manifold.wedgeOne I
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)) A.toFun (Manifold.extDeriv I A.toFun +
        (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun)
          x v).trace := by
    rw [Manifold.wedgeOne_add_right, Manifold.wedgeOne_smul_right]
    rfl
  rw [← Manifold.wedgeOne_smul_right, ← Manifold.wedgeOne_add_right]
  refine h0.trans (Eq.trans ?_ (congrArg (r • ·)
    (Manifold.wedgeOne_apply β A.toFun _ x v)).symm)
  rw [Manifold.wedgeOne_apply, Matrix.trace_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_smul, smul_comm]
  exact congrArg _ ((hβ _ (hL (A.mem_lieAlgebra' x ![v i])) _
    (hA.extDeriv_add_mem hL x (i.removeNth v))).trans Complex.real_smul.symm)

/-- The Chern–Simons values for the invariant form `B` of the complexified Lie algebra in which the
long roots have square length two.  The wedge products with `B` are taken through a real bilinear
map `β` of all matrices that agrees with `B` on the Lie algebra. -/
theorem flatChernSimonsValues_eq_of_isLongRootNormalized (hG : IsCompactSimplyConnectedSimple G)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)} [IsSimple ℂ L]
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) {T : LieSubalgebra ℂ L}
    {B : LinearMap.BilinForm ℂ L} (hB : T.IsLongRootNormalized B)
    {β : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ}
    (hβ : ∀ X Y : L, β X Y = B X Y) :
    flatChernSimonsValues o G = {c | ∃ (A : Connection I M G) (x : ℝ), A.IsFlat ∧
      1 / (8 * Real.pi ^ 2) * Manifold.integral I o
        (Manifold.wedgeOne I β A.toFun (Manifold.extDeriv I A.toFun) +
          (2 / 3 : ℝ) • Manifold.wedgeOne I β A.toFun
            (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun)) = x ∧
      (x : AddCircle (1 : ℝ)) = c} := by
  have hj := dynkinIndex_ne_zero hL hB
  have htr (X Y : L) : ((X : Matrix (Fin n) (Fin n) ℂ) * Y).trace = dynkinIndex G * β X Y := by
    rw [hβ]
    exact trace_mul_eq_dynkinIndex_mul_of_isLongRootNormalized hL hB X Y
  have hval {A : Connection I M G} (hA : A.IsFlat) := hA.chernSimons_eq hM.2.2 o
    (fun X hX => hL.ge (Submodule.subset_span hX)) (fun X hX Y hY => htr ⟨X, hX⟩ ⟨Y, hY⟩)
  have hj' : (dynkinIndex G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hj
  ext c
  constructor
  · rintro ⟨-, -, A, x, hA, hx, hc⟩
    refine ⟨A, x, hA, ?_, hc⟩
    rw [← hx, flatChernSimonsValues.basic, if_neg hj, hval hA, mul_div_cancel_left₀ _ hj']
  · rintro ⟨A, x, hA, hx, hc⟩
    refine ⟨hG, hM, A, x, hA, ?_, hc⟩
    rw [← hx, flatChernSimonsValues.basic, if_neg hj, hval hA, mul_div_cancel_left₀ _ hj']

/-- **The Chern–Simons values in the basic form.**  Let `G` be a compact, simple, simply connected
group of matrices and `M` a closed manifold of dimension three with the orientation `o`.  The
complexified Lie algebra `L` of `G` is simple.  Let `θ` be its highest root: every root is `θ` minus
a sum of simple roots.  Let `B` be the basic form of `L`, the invariant form in which the coroot of
`θ` has square length two; on the Lie algebra of `G` it is minus the basic inner product.  Then the
Chern–Simons values are the classes in `ℝ / ℤ` of the real numbers
`1 / (8 π²) ∫_M B (A ∧ dA + (2 / 3) A ∧ A ∧ A)` for the flat connections `A`.  The wedge products
with `B` are taken through a real bilinear map `β` of all matrices that agrees with `B` on `L`. -/
theorem flatChernSimonsValues_eq_basicForm (hG : IsCompactSimplyConnectedSimple G)
    (hM : CompactSpace M ∧ I.boundary M = ∅ ∧ Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I M) {L : LieSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    (hL : L.toSubmodule = Submodule.span ℂ (lieAlgebra G)) :
    IsSimple ℂ L ∧ ∀ [IsSimple ℂ L] {T : LieSubalgebra ℂ L} [T.IsCartanSubalgebra]
      {b : (rootSystem T).Base} {θ : T.root} {B : LinearMap.BilinForm ℂ L}
      {β : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ},
      (∀ i, ∃ c : T.root → ℕ, (rootSystem T).root θ =
        (rootSystem T).root i + ∑ j ∈ b.support, c j • (rootSystem T).root j) →
      B.lieInvariant L → B ((rootSystem T).coroot θ) ((rootSystem T).coroot θ) = 2 →
      (∀ X Y : L, β X Y = B X Y) →
      flatChernSimonsValues o G = {c | ∃ (A : Connection I M G) (x : ℝ), A.IsFlat ∧
        1 / (8 * Real.pi ^ 2) * Manifold.integral I o
          (Manifold.wedgeOne I β A.toFun (Manifold.extDeriv I A.toFun) +
            (2 / 3 : ℝ) • Manifold.wedgeOne I β A.toFun
              (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun)) = x ∧
        (x : AddCircle (1 : ℝ)) = c} :=
  ⟨hG.isSimple hL, fun hθ hB h2 hβ => flatChernSimonsValues_eq_of_isLongRootNormalized hG hM
    o hL ((LieSubalgebra.isLongRootNormalized_iff_of_highest hθ hB).2 h2) hβ⟩

end Gauge
