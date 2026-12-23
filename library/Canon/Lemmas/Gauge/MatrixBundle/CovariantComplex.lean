/-
The covariant exterior derivative of a connection on a bundle by transition functions maps forms
with values in the adjoint bundle to such forms, and squares to zero for a flat connection.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.CohomologyInvariance
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz

/-!
# The complex of a flat connection on a bundle by transition functions

Let `A` be a connection on the bundle `P`, given by transition functions with values in a group `G`
of matrices.  The covariant exterior derivative `d_A η = dη + [A ∧ η]` of a form with values in the
adjoint bundle is computed on each member of the cover.  This file proves that the results fit
together to a form with values in the adjoint bundle, and that `d_A (d_A η) = 0` when `A` is flat.

The first part is the gauge covariance of `d_A` at a point, for local forms; on the overlap of two
members of the cover it is applied to the transition functions.

## Main results

* `Gauge.extDeriv_add_wedgeOne_conjForm_apply`: `d_{A'} (u η w) = u (d_A η) w` at a point, for
  `A' = u A w + u dw` and `w = u⁻¹`.
* `Gauge.bracket_mem_span_lieAlgebra`: the span of the Lie algebra is closed under brackets with
  elements of the Lie algebra.
* `Gauge.MatrixBundle.Connection.covariantExtDeriv_mem_adjointForms`: `d_A` maps `Ω^k(M; ad P)` to
  `Ω^(k+1)(M; ad P)`.
* `Gauge.MatrixBundle.Connection.IsFlat.covariantExtDeriv_covariantExtDeriv`: `d_A ∘ d_A = 0` for a
  flat connection.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {k : ℕ}

/-- The product of a function and a form, the product being a continuous bilinear map, is
differentiable at a point, in the chart at this point, when the function and the form are. -/
theorem differentiableWithinAt_formInChart_bilinear_comp (T : U →L[ℝ] V →L[ℝ] W) {f : M → U}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, U) f x)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x)) :
    DifferentiableWithinAt ℝ
      (formInChartB I x fun y => (T (f y)).compContinuousAlternatingMap (η y)) (range I)
      (extChartAt I x x) := by
  rw [formInChart_clm_comp]
  have h1 : DifferentiableWithinAt ℝ (fun z => T (f ((extChartAt I x).symm z))) (range I)
      (extChartAt I x x) :=
    T.differentiableAt.comp_differentiableWithinAt _ hf.differentiableWithinAt_writtenInExtChartAt
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E V W
    (Fin k)).isBoundedBilinearMap.differentiableAt _ |>.comp_differentiableWithinAt _ (h1.prodMk hη)

/-- The exterior derivative of a form with values in a subspace of a finite-dimensional space takes
its values in this subspace, at a point where the form is differentiable. -/
theorem extDeriv_mem_of_forall_mem [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} (h : ∀ x v, η x v ∈ S) {x : M}
    (hη : DifferentiableWithinAt ℝ (formInChartB I x η) (range I) (extChartAt I x x))
    (v : Fin (k + 1) → TangentSpace I x) : extDeriv I η x v ∈ S := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  have h1 := extDeriv_clm_comp_apply (L := fun _ : M => S.subtypeL.comp p)
    mdifferentiableAt_const hη v
  have h2 : (fun y => (S.subtypeL.comp p).compContinuousAlternatingMap (η y)) = η := by
    funext y
    ext w
    exact congrArg Subtype.val (hp ⟨_, h y w⟩)
  rw [h2, mfderiv_const] at h1
  rw [h1]
  exact S.add_mem (S.sum_mem fun i _ => zsmul_mem S.zero_mem _) (p _).2

end Manifold

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

omit [IsManifold I ∞ M] in
/-- The derivative of the inverse: if `u w = 1` near `x` and `w u = 1` at `x`, then
`du = -u dw u` at `x`. -/
theorem mfderiv_eq_neg_mul_mfderiv_mul_of_eventually {u w : M → 𝔸} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x) (hw : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x)
    (huw : ∀ᶠ y in 𝓝 x, u y * w y = 1) (hwu : w x * u x = 1) (a : TangentSpace I x) :
    NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x a) =
      -(u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x a) * u x) := by
  have d1 := (hu.hasMFDerivAt.mul' hw.hasMFDerivAt).mfderiv
  have hid : u * w =ᶠ[𝓝 x] fun _ => (1 : 𝔸) := huw
  have hder := congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L a)
    (d1.symm.trans (hid.mfderiv_eq.trans mfderiv_const))
  have hder' : u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x a) +
      NormedSpace.fromTangentSpace (u x) (mfderiv I 𝓘(ℝ, 𝔸) u x a) * w x = 0 := hder
  have h1 := congrArg (fun X => X * u x) (eq_neg_of_add_eq_zero_right hder')
  simp only [mul_assoc, hwu, mul_one, neg_mul] at h1
  rw [h1, mul_assoc]

/-- Gauge covariance of the covariant exterior derivative at a point `x`: if `u w = 1` near `x`
and `w u = 1` at `x`, and the one-form `a'` is `u a w + u dw` at `x` up to central elements of the
algebra, then `d (u η w) + [a' ∧ u η w] = u (dη + [a ∧ η]) w` at `x`, for every form `η` that is
differentiable at `x`. -/
theorem extDeriv_add_wedgeOne_conjForm_apply {u w : M → 𝔸} {x : M}
    (hux : MDifferentiableAt I 𝓘(ℝ, 𝔸) u x) (hwx : MDifferentiableAt I 𝓘(ℝ, 𝔸) w x)
    (huw : ∀ᶠ y in 𝓝 x, u y * w y = 1) (hwu : w x * u x = 1)
    {a a' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸}
    (ha : ∀ (v : TangentSpace I x) (Y : 𝔸), Commute (a' x ![v] - (u x * a x ![v] * w x +
      u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x v))) Y)
    {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸}
    (hη : DifferentiableWithinAt ℝ (Manifold.formInChartB I x η) (range I) (extChartAt I x x))
    (v : Fin (k + 1) → TangentSpace I x) :
    Manifold.extDeriv I (conjForm u w η) x v +
        Manifold.wedgeOne I (commutator 𝔸) a' (conjForm u w η) x v =
      u x * (Manifold.extDeriv I η x v + Manifold.wedgeOne I (commutator 𝔸) a η x v) * w x := by
  have h1 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸) hux hη v
  have h2 := Manifold.extDeriv_bilinear_comp_apply (ContinuousLinearMap.mul ℝ 𝔸).flip hwx
    (Manifold.differentiableWithinAt_formInChart_bilinear_comp (ContinuousLinearMap.mul ℝ 𝔸)
      hux hη) v
  have e1 : Manifold.extDeriv I (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • (u x * η x (Fin.removeNth i v) *
          NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) +
        (∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
            (-(u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)) * u x) *
              η x (Fin.removeNth i v)) +
          u x * Manifold.extDeriv I η x v) * w x := by
    refine h2.trans ?_
    refine congrArg₂ (· + ·) rfl (congrArg (fun X : 𝔸 => X * w x) (h1.trans ?_))
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) rfl
    rw [← mfderiv_eq_neg_mul_mfderiv_mul_of_eventually hux hwx huw hwu (v i)]
    rfl
  have e2 : Manifold.wedgeOne I (commutator 𝔸) a' (conjForm u w η) x v =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        ((u x * a x ![v i] * w x +
            u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i))) *
          (u x * η x (Fin.removeNth i v) * w x) -
        u x * η x (Fin.removeNth i v) * w x * (u x * a x ![v i] * w x +
          u x * NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))) := by
    refine (Manifold.wedgeOne_apply (commutator 𝔸) a' (conjForm u w η) x v).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [commutator_apply_apply, conjForm_apply]
    exact congrArg (fun X : 𝔸 => (-1 : ℤ) ^ (i : ℕ) • X)
      (mul_sub_mul_eq_of_commute_sub (ha (v i) _))
  rw [Manifold.wedgeOne_apply (commutator 𝔸) a η x v]
  refine (congrArg₂ (fun X Y : 𝔸 => X + Y) e1 e2).trans ?_
  exact conj_sum_identity Finset.univ (fun i : Fin (k + 1) => (-1 : ℤ) ^ (i : ℕ)) (u x) (w x)
    hwu (fun i => a x ![v i])
    (fun i => NormedSpace.fromTangentSpace (w x) (mfderiv I 𝓘(ℝ, 𝔸) w x (v i)))
    (fun i => η x (Fin.removeNth i v)) (Manifold.extDeriv I η x v)

/-- The bracket of an element of the Lie algebra of `G` with an element of its span lies in the
span: it is the derivative of `exp (t X) Y exp (-t X)` at `t = 0`. -/
theorem bracket_mem_span_lieAlgebra [FiniteDimensional ℝ 𝔸] {X Y : 𝔸} (hX : X ∈ lieAlgebra G)
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    X * Y - Y * X ∈ Submodule.span ℝ (lieAlgebra G) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  let c : ℝ → 𝔸 := fun t => NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X)
  have hmem : ∀ t, c t ∈ Submodule.span ℝ (lieAlgebra G) := fun t => by
    have h := units_conj_mem_span_lieAlgebra (G := G)
      (Units.mk (NormedSpace.exp (t • X)) (NormedSpace.exp (t • -X))
        (by rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
              add_neg_cancel, NormedSpace.exp_zero])
        (by rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
              neg_add_cancel, NormedSpace.exp_zero])) (hX t)
      (show NormedSpace.exp (t • -X) ∈ G by
        rw [smul_neg, ← neg_smul]
        exact hX (-t)) hY
    exact h
  have hd : HasDerivAt c (X * Y - Y * X) 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ)
    refine ((h1.mul_const Y).mul h2).congr_deriv ?_
    simp [sub_eq_add_neg]
  have ht := hd.tendsto_slope_zero
  refine (Submodule.span ℝ (lieAlgebra G)).closed_of_finiteDimensional.mem_of_tendsto ht ?_
  exact Eventually.of_forall fun t => Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem _) (hmem _))

namespace MatrixBundle

variable {P : MatrixBundle I M G} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- A form is smooth on a member of the cover, read in every chart, exactly when it is smooth at
every point of this member, read in the chart at the point. -/
theorem contDiffOn_chartDomain_iff {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V} {i : P.ι} :
    (∀ x₀, ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ η) (P.chartDomain i x₀)) ↔
      ∀ x ∈ P.baseSet i,
        ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x η) (range I) (extChartAt I x x) := by
  refine ⟨fun h x hx => ?_, fun h x₀ z hz => ?_⟩
  · have hmem : extChartAt I x x ∈ P.chartDomain i x :=
      ⟨mem_extChartAt_target x, by simpa using hx⟩
    refine (h x _ hmem).mono_of_mem_nhdsWithin
      (inter_mem (extChartAt_target_mem_nhdsWithin x) ?_)
    exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      ((P.isOpen_baseSet i).mem_nhds (by simpa using hx)))
  · exact (Manifold.contDiffWithinAt_formInChart x₀ hz.1 (h _ hz.2)).mono fun _ hz' =>
      extChartAt_target_subset_range x₀ hz'.1

/-- On a member of the cover `d_A η` is `dη + [A ∧ η]`. -/
theorem Connection.covariantExtDeriv_apply (A : P.Connection)
    (η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) {i : P.ι} {x : M}
    (hx : x ∈ P.baseSet i) :
    A.covariantExtDeriv η i x = Manifold.extDeriv I (η i) x +
      Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i) x :=
  if_pos hx

/-- The form `d_A η` is smooth on the members of the cover when `η` is. -/
theorem Connection.contDiffWithinAt_covariantExtDeriv (A : P.Connection)
    {η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} {i : P.ι}
    (hη : ∀ x ∈ P.baseSet i,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (η i)) (range I) (extChartAt I x x))
    {x : M} (hx : x ∈ P.baseSet i) :
    ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (A.covariantExtDeriv η i)) (range I)
      (extChartAt I x x) := by
  have h1 : Manifold.formInChartB I x (A.covariantExtDeriv η i)
      =ᶠ[𝓝[range I] (extChartAt I x x)]
      Manifold.formInChartB I x (Manifold.extDeriv I (η i) +
        Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i)) := by
    refine Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) ?_
    rw [extChartAt_to_inv]
    filter_upwards [(P.isOpen_baseSet i).mem_nhds hx] with y hy
    exact A.covariantExtDeriv_apply η hy
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ h1 (h1.self_of_nhdsWithin (mem_range_self _))
  rw [Manifold.formInChart_add]
  refine (Manifold.contDiffWithinAt_formInChart_extDeriv (P.isOpen_baseSet i) hη hx).add ?_
  have h2 : Manifold.formInChartB I x (Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i)) =
      fun z => ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E 𝔸
        (Manifold.wedgeOneCurried (E := E) (k := k) (commutator 𝔸)
          (Manifold.formInChartB I x (A.form i) z) (Manifold.formInChartB I x (η i) z)) := by
    funext z
    rw [Manifold.formInChart_wedgeOne, Manifold.wedgeOneAt_eq_alternatizeUncurryFin]
    rfl
  rw [h2]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E 𝔸).contDiff.comp_contDiffWithinAt
    (((Manifold.wedgeOneCurried (E := E) (k := k) (commutator 𝔸)).contDiff.comp_contDiffWithinAt
      (contDiffOn_chartDomain_iff.1 (A.smoothOn i) x hx)).clm_apply (hη x hx))

/-- **The covariant exterior derivative of a form with values in the adjoint bundle is again such
a form**: `d_A` maps `Ω^k(M; ad P)` to `Ω^(k+1)(M; ad P)`. -/
theorem Connection.covariantExtDeriv_mem_adjointForms [FiniteDimensional ℝ 𝔸] (A : P.Connection)
    {η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : η ∈ P.adjointForms k) :
    A.covariantExtDeriv η ∈ P.adjointForms (k + 1) := by
  have hs : ∀ i, ∀ x ∈ P.baseSet i,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (η i)) (range I) (extChartAt I x x) :=
    fun i => contDiffOn_chartDomain_iff.1 (hη.1 i)
  refine ⟨fun i => contDiffOn_chartDomain_iff.2 fun x hx =>
    A.contDiffWithinAt_covariantExtDeriv (hs i) hx, fun i x v => ?_, fun i x hx => if_neg hx,
    fun i j x hx v => ?_⟩
  · by_cases hx : x ∈ P.baseSet i
    · rw [A.covariantExtDeriv_apply η hx]
      have hw : Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i) x v ∈
          Submodule.span ℝ (lieAlgebra G) := by
        rw [Manifold.wedgeOne_apply]
        exact Submodule.sum_mem _ fun l _ => zsmul_mem
          (bracket_mem_span_lieAlgebra (A.mem_lieAlgebra i x hx _) (hη.2.1 i x _)) _
      exact Submodule.add_mem _ (Manifold.extDeriv_mem_of_forall_mem _ (hη.2.1 i)
        ((hs i x hx).differentiableWithinAt (by simp)) v) hw
    · rw [show A.covariantExtDeriv η i x = 0 from if_neg hx]
      exact Submodule.zero_mem _
  · have ho : P.baseSet i ∩ P.baseSet j ∈ 𝓝 x :=
      ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx
    have heq : ∀ᶠ y in 𝓝 x,
        η j y = conjForm (P.transition j i) (P.transition i j) (η i) y := by
      filter_upwards [ho] with y hy
      exact ContinuousAlternatingMap.ext fun w => hη.2.2.2 i j y hy w
    have hd : ∀ {l m}, x ∈ P.baseSet l ∩ P.baseSet m →
        MDifferentiableAt I 𝓘(ℝ, 𝔸) (P.transition l m) x := fun {l m} h =>
      ((P.contMDiffOn_transition l m).contMDiffAt
        (((P.isOpen_baseSet l).inter (P.isOpen_baseSet m)).mem_nhds h)).mdifferentiableAt (by simp)
    rw [A.covariantExtDeriv_apply η hx.1, A.covariantExtDeriv_apply η hx.2,
      Manifold.extDeriv_congr_of_eventuallyEq heq,
      Manifold.wedgeOne_congr (commutator 𝔸) rfl heq.self_of_nhds]
    refine extDeriv_add_wedgeOne_conjForm_apply (hd hx.symm) (hd hx) ?_ ?_ (fun w Y => ?_)
      ((hs i x hx.1).differentiableWithinAt (by simp)) v
    · filter_upwards [ho] with y hy
      rw [P.transition_mul j i j y ⟨hy.symm, hy.2⟩, P.transition_self j y hy.2]
    · rw [P.transition_mul i j i x ⟨hx, hx.1⟩, P.transition_self i x hx.1]
    · rw [A.compatible i j x hx w, sub_self]
      exact Commute.zero_left Y

/-- **`d_A ∘ d_A = 0` for a flat connection** `A` on the bundle `P`: the forms with values in the
adjoint bundle with the maps `d_A` make a complex. -/
theorem Connection.IsFlat.covariantExtDeriv_covariantExtDeriv {A : P.Connection} (hA : A.IsFlat)
    {η : P.ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸} (hη : η ∈ P.adjointForms k) :
    A.covariantExtDeriv (A.covariantExtDeriv η) = 0 := by
  funext i x
  by_cases hx : x ∈ P.baseSet i
  swap
  · exact if_neg hx
  have hs : ∀ y ∈ P.baseSet i,
      ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I y (η i)) (range I) (extChartAt I y y) :=
    contDiffOn_chartDomain_iff.1 (hη.1 i)
  have ha := contDiffOn_chartDomain_iff.1 (A.smoothOn i) x hx
  set z₀ : E := extChartAt I x x with hz₀
  have hzr : z₀ ∈ range I := mem_range_self _
  set a : E → E [⋀^Fin 1]→L[ℝ] 𝔸 := Manifold.formInChartB I x (A.form i) with ha'
  set c : E → E [⋀^Fin k]→L[ℝ] 𝔸 := Manifold.formInChartB I x (η i) with hc'
  set ax : E [⋀^Fin 1]→L[ℝ] 𝔸 := A.form i x with hax'
  set cx : E [⋀^Fin k]→L[ℝ] 𝔸 := η i x with hcx'
  have hax : a z₀ = ax := Manifold.formInChart_extChartAt_self (A.form i) x
  have hcx : c z₀ = cx := Manifold.formInChart_extChartAt_self (η i) x
  have heq : Manifold.formInChartB I x (A.covariantExtDeriv η i) =ᶠ[𝓝[range I] z₀] fun z =>
      extDerivWithin c (range I) z + Manifold.wedgeOneAt (commutator 𝔸) (a z) (c z) := by
    have h1 : Manifold.formInChartB I x (A.covariantExtDeriv η i) =ᶠ[𝓝[range I] z₀]
        Manifold.formInChartB I x (Manifold.extDeriv I (η i) +
          Manifold.wedgeOne I (commutator 𝔸) (A.form i) (η i)) := by
      refine Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) ?_
      rw [extChartAt_to_inv]
      filter_upwards [(P.isOpen_baseSet i).mem_nhds hx] with y hy
      exact A.covariantExtDeriv_apply η hy
    filter_upwards [h1, Manifold.formInChart_extDeriv_eventuallyEq (P.isOpen_baseSet i) hs hx]
      with z hz hz'
    rw [hz, Manifold.formInChart_add, Pi.add_apply, hz', Manifold.formInChart_wedgeOne]
  have hflat : ∀ u v : E, fderivWithin ℝ a (range I) z₀ u ![v] -
      fderivWithin ℝ a (range I) z₀ v ![u] + commutator 𝔸 (a z₀ ![u]) (a z₀ ![v]) = 0 := by
    intro u v
    rw [← Manifold.extDerivWithin_apply_pair, hax]
    refine (congrArg (Manifold.extDeriv I (A.form i) x ![u, v] + ·) (Manifold.wedgeOne_apply_one
      (I := I) (ContinuousLinearMap.mul ℝ 𝔸) (A.form i) (A.form i) x u v).symm).trans ?_
    exact congrArg (fun F : TangentSpace I x [⋀^Fin 2]→L[ℝ] 𝔸 => F ![u, v]) (hA i x hx)
  have hself : A.covariantExtDeriv η i x =
      extDerivWithin c (range I) z₀ + Manifold.wedgeOneAt (commutator 𝔸) ax cx :=
    A.covariantExtDeriv_apply η hx
  rw [A.covariantExtDeriv_apply _ hx]
  change extDerivWithin (Manifold.formInChartB I x (A.covariantExtDeriv η i)) (range I) z₀ +
    Manifold.wedgeOneAt (commutator 𝔸) ax (A.covariantExtDeriv η i x) = 0
  rw [heq.extDerivWithin_eq_of_mem hzr, hself, ← hax, ← hcx]
  refine Manifold.extDerivWithin_add_wedgeOneAt_twice (commutator 𝔸) ?_
    (ha.differentiableWithinAt (by simp)) ((hs x hx).of_le ENat.LEInfty.out) I.uniqueDiffOn
    (I.range_subset_closure_interior hzr) hzr hflat
  intro X Y Z
  simp only [commutator_apply_apply]
  noncomm_ring

end MatrixBundle

end Gauge

end
