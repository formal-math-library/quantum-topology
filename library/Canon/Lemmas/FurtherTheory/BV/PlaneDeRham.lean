/-
The de Rham complex of the plane and second order operators with variable coefficients.
-/
import Canon.FieldTheory.BV.Fields
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Elliptic complexes and generalised Laplacians in several variables

On `ℝⁿ` the operators `∑ L_i ∂_i` have order one and the operators `-∑ a_i ∂_i²`, `a_i` smooth and
positive, are generalised Laplacians, with the metric `∑ a_i ξ_i²` and no other.  On the plane the
de Rham complex `Ω⁰ → Ω¹ → Ω²` is elliptic, it is not when its second map is left out, and the
square of its rolled-up operator `d + d*` is the Laplacian on forms, a generalised Laplacian.

## Main results

* `FurtherTheory.BVExamples.isGeneralisedLaplacian_diagLaplace`: variable coefficients.
* `FurtherTheory.BVExamples.metric_diagLaplace`: the metric is read off from the coefficients.
* `FurtherTheory.BVExamples.isEllipticComplex_planeDeRham`: the de Rham complex of the plane.
* `FurtherTheory.BVExamples.not_isEllipticComplex_truncatedDeRham`: exactness in the middle.
* `FurtherTheory.BVExamples.isGeneralisedLaplacian_planeDirac_sq`: the square of `d + d*`.
-/

open scoped Manifold ContDiff Matrix
open BVTheory

noncomputable section

namespace FurtherTheory.BVExamples

/-- The space `ℝⁿ`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

variable {n N : ℕ}

/-- The trivial bundle on `ℝⁿ` with basis vectors of the given degrees. -/
abbrev euclideanBundle (n : ℕ) {N : ℕ} (deg : Fin N → ℤ) : FieldBundle n (Rn n) where
  size := N
  degree := deg
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := mul_one 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ a b h := Matrix.one_apply_ne fun hab => h (by rw [hab])

theorem projectField_euclideanBundle (deg : Fin N → ℤ) (u : Rn n → Fin N → ℝ) :
    (euclideanBundle n deg).projectField u = u :=
  funext fun _ => Matrix.one_mulVec _

/-- The partial derivative along the `i`-th axis. -/
def partialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : Fin n)
    (u : Rn n → V) (x : Rn n) : V :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

section Calculus

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem contDiff_partialDeriv {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    ContDiff ℝ ∞ (partialDeriv i u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialDeriv_add {u v : Rn n → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (i : Fin n) :
    partialDeriv i (u + v) = partialDeriv i u + partialDeriv i v := by
  funext x
  simp [partialDeriv, fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]

theorem partialDeriv_smul {f : Rn n → ℝ} {u : Rn n → V} (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    partialDeriv i (f • u) = f • partialDeriv i u + partialDeriv i f • u := by
  funext x
  simp [partialDeriv, fderiv_smul (hf.differentiable (by simp) x) (hu.differentiable (by simp) x)]

theorem partialDeriv_const (c : V) (i : Fin n) : partialDeriv (n := n) i (fun _ => c) = 0 := by
  funext x
  simp [partialDeriv]

theorem partialDeriv_const_smul (c : ℝ) {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    partialDeriv i (c • u) = c • partialDeriv i u := by
  funext x
  simp [partialDeriv, fderiv_const_smul (hu.differentiable (by simp) x)]

theorem partialDeriv_comp (L : V →L[ℝ] W) {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (i : Fin n) :
    partialDeriv i (fun y => L (u y)) = fun x => L (partialDeriv i u x) := by
  funext x
  have := (L.hasFDerivAt.comp x (hu.differentiable (by simp) x).hasFDerivAt).fderiv
  simp [partialDeriv, Function.comp_def] at this ⊢
  rw [this]
  rfl

theorem partialDeriv_comm {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    partialDeriv i (partialDeriv j u) = partialDeriv j (partialDeriv i u) := by
  funext x
  have h : ∀ a b : Fin n, partialDeriv a (partialDeriv b u) x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := fun a b =>
    congrFun (partialDeriv_comp (ContinuousLinearMap.apply ℝ V (EuclideanSpace.single b 1))
      (hu.fderiv_right (m := ∞) (by simp)) a) x
  rw [h, h]
  exact hu.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (OrderTop.le_top _))
    _ _

/-- The operator `u ↦ ∑ L_i ∂_i (P u)`. -/
def firstOrder {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (L : Fin n → (U →L[ℝ] W))
    (P : V →L[ℝ] U) (u : Rn n → V) : Rn n → W :=
  fun x => ∑ i, L i (partialDeriv i (fun y => P (u y)) x)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (L : Fin n → (U →L[ℝ] W))
  (P : V →L[ℝ] U)

theorem firstOrder_apply {u : Rn n → V} (hu : ContDiff ℝ ∞ u) (x : Rn n) :
    firstOrder L P u x = ∑ i, L i (P (partialDeriv i u x)) :=
  Finset.sum_congr rfl fun i _ => by rw [partialDeriv_comp P hu i]

theorem commutator_firstOrder {f : Rn n → ℝ} {u : Rn n → V} (hf : ContDiff ℝ ∞ f)
    (hu : ContDiff ℝ ∞ u) :
    BVTheory.commutator f (firstOrder L P) u =
      fun x => ∑ i, partialDeriv i f x • L i (P (u x)) := by
  funext x
  simp [BVTheory.commutator, firstOrder_apply L P (hf.smul hu), firstOrder_apply L P hu,
    partialDeriv_smul hf hu, Finset.smul_sum, Finset.sum_add_distrib]

/-- The operators `∑ L_i ∂_i` have order one. -/
theorem isDiffOpOfOrder_firstOrder : IsDiffOpOfOrder (𝓡 n) 1 (firstOrder L P) where
  contMDiff_apply u hu := by
    have hu' := contMDiff_iff_contDiff.mp hu
    refine contMDiff_iff_contDiff.mpr ?_
    rw [show firstOrder L P u = fun x => ∑ i, L i (P (partialDeriv i u x)) from
      funext (firstOrder_apply L P hu')]
    exact ContDiff.sum fun i _ => (L i).contDiff.comp
      (P.contDiff.comp (contDiff_partialDeriv hu' i))
  map_add u v hu hv := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hv' := contMDiff_iff_contDiff.mp hv
    funext x
    rw [Pi.add_apply, firstOrder_apply L P (show ContDiff ℝ ∞ (u + v) from hu'.add hv') x,
      firstOrder_apply L P hu' x, firstOrder_apply L P hv' x]
    simp [partialDeriv_add hu' hv', Finset.sum_add_distrib]
  map_smul c u hu := by
    have hu' := contMDiff_iff_contDiff.mp hu
    funext x
    rw [Pi.smul_apply, firstOrder_apply L P (show ContDiff ℝ ∞ (c • u) from hu'.const_smul c) x,
      firstOrder_apply L P hu' x]
    simp [partialDeriv_const_smul c hu', Finset.smul_sum]
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    obtain ⟨f, g, rfl⟩ := List.length_eq_two.mp hl
    have hf := contMDiff_iff_contDiff.mp (hfs f (by simp))
    have hg := contMDiff_iff_contDiff.mp (hfs g (by simp))
    have hu' := contMDiff_iff_contDiff.mp hu
    show BVTheory.commutator g (firstOrder L P) (f • u) -
      f • BVTheory.commutator g (firstOrder L P) u = 0
    rw [commutator_firstOrder L P hg (hf.smul hu'), commutator_firstOrder L P hg hu']
    funext x
    simp [Finset.smul_sum, smul_comm (f x)]

end Calculus

/-- The operator `-∑ a_i ∂_i²`. -/
def diagLaplace (deg : Fin N → ℤ) (a : Fin n → Rn n → ℝ) : FieldOp (euclideanBundle n deg) :=
  fun u x => -∑ i, a i x • partialDeriv i (partialDeriv i u) x

section Laplacian

variable {a : Fin n → Rn n → ℝ} {deg : Fin N → ℤ}

theorem commutator_diagLaplace {g : Rn n → ℝ} {v : Rn n → Fin N → ℝ} (hg : ContDiff ℝ ∞ g)
    (hv : ContDiff ℝ ∞ v) :
    BVTheory.commutator g (diagLaplace deg a) v = fun x => -∑ i, a i x •
      (partialDeriv i (partialDeriv i g) x • v x +
        (2 * partialDeriv i g x) • partialDeriv i v x) := by
  funext x
  simp only [BVTheory.commutator, diagLaplace, Pi.sub_apply, Pi.smul_apply', smul_neg,
    Finset.smul_sum]
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_smul hg hv i, partialDeriv_add (hg.smul (contDiff_partialDeriv hv i))
      ((contDiff_partialDeriv hg i).smul hv) i,
    partialDeriv_smul hg (contDiff_partialDeriv hv i) i,
    partialDeriv_smul (contDiff_partialDeriv hg i) hv i]
  simp only [Pi.add_apply, Pi.smul_apply']
  module

theorem commutator_commutator_diagLaplace {f g : Rn n → ℝ} {v : Rn n → Fin N → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hv : ContDiff ℝ ∞ v) :
    BVTheory.commutator f (BVTheory.commutator g (diagLaplace deg a)) v =
      fun x => (-2 * ∑ i, a i x * (partialDeriv i f x * partialDeriv i g x)) • v x := by
  show BVTheory.commutator g (diagLaplace deg a) (f • v) -
    f • BVTheory.commutator g (diagLaplace deg a) v = _
  rw [commutator_diagLaplace hg (hf.smul hv), commutator_diagLaplace hg hv]
  funext x
  simp only [Pi.sub_apply, Pi.smul_apply', smul_neg, Finset.smul_sum, Finset.mul_sum,
    Finset.sum_smul]
  rw [sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_smul hf hv i]
  simp only [Pi.add_apply, Pi.smul_apply']
  module

theorem isDiffOpOfOrder_diagLaplace (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    IsDiffOpOfOrder (𝓡 n) 2 (diagLaplace deg a) where
  contMDiff_apply u hu := contMDiff_iff_contDiff.mpr <| ContDiff.neg <| ContDiff.sum fun i _ =>
    (ha i).smul (contDiff_partialDeriv (contDiff_partialDeriv (contMDiff_iff_contDiff.mp hu) i) i)
  map_add u v hu hv := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hv' := contMDiff_iff_contDiff.mp hv
    funext x
    simp [diagLaplace, partialDeriv_add hu' hv',
      partialDeriv_add (contDiff_partialDeriv hu' _) (contDiff_partialDeriv hv' _),
      Finset.sum_add_distrib, add_comm]
  map_smul c u hu := by
    have hu' := contMDiff_iff_contDiff.mp hu
    funext x
    simp [diagLaplace, partialDeriv_const_smul c hu',
      partialDeriv_const_smul c (contDiff_partialDeriv hu' _), Finset.smul_sum, smul_comm c]
  iteratedCommutator_eq_zero fs hl hfs u hu := by
    obtain ⟨f, g, h, rfl⟩ := List.length_eq_three.mp hl
    have hf := contMDiff_iff_contDiff.mp (hfs f (by simp))
    have hg := contMDiff_iff_contDiff.mp (hfs g (by simp))
    have hh := contMDiff_iff_contDiff.mp (hfs h (by simp))
    have hu' := contMDiff_iff_contDiff.mp hu
    show BVTheory.commutator g (BVTheory.commutator h (diagLaplace deg a)) (f • u) -
      f • BVTheory.commutator g (BVTheory.commutator h (diagLaplace deg a)) u = 0
    rw [commutator_commutator_diagLaplace hg hh (hf.smul hu'),
      commutator_commutator_diagLaplace hg hh hu']
    funext x
    simp [smul_comm (f x)]

theorem symbol_diagLaplace {f : Rn n → ℝ} (hf : ContDiff ℝ ∞ f) (x : Rn n) (v : Fin N → ℝ) :
    (diagLaplace deg a).symbol 2 f x v =
      (-2 * ∑ i, a i x * (partialDeriv i f x * partialDeriv i f x)) • v :=
  congrFun (commutator_commutator_diagLaplace hf hf contDiff_const) x

/-- The inner product `∑ a_i ξ_i²` on covectors. -/
def diagForm (a : Fin n → Rn n → ℝ) (x : Rn n) : QuadraticForm ℝ (Rn n →L[ℝ] ℝ) :=
  ∑ i, a i x • (QuadraticMap.sq (R := ℝ)).comp
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ) : Rn n)).toLinearMap

theorem diagForm_apply (x : Rn n) (φ : Rn n →L[ℝ] ℝ) :
    diagForm a x φ =
      ∑ i, a i x * (φ (EuclideanSpace.single i 1) * φ (EuclideanSpace.single i 1)) := by
  simp [diagForm, sum_apply]

/-- `-∑ a_i ∂_i²` with smooth positive coefficients is a generalised Laplacian. -/
theorem isGeneralisedLaplacian_diagLaplace (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hpos : ∀ i x, 0 < a i x) : IsGeneralisedLaplacian (diagLaplace deg a) where
  isFieldOperator :=
    { isDiffOp := ⟨2, isDiffOpOfOrder_diagLaplace ha⟩
      apply_projectField := fun u _ => by rw [projectField_euclideanBundle]
      projectField_apply := fun u _ => projectField_euclideanBundle _ _
      apply_eq_zero := fun u hu c x h => by
        have hu' := contMDiff_iff_contDiff.mp hu
        have hz : (fun y => u y c) = fun _ => (0 : ℝ) := funext fun y => h y c (add_zero _)
        have hc : ∀ i (w : Rn n → Fin N → ℝ), ContDiff ℝ ∞ w →
            (fun y => w y c) = (fun _ => (0 : ℝ)) →
              (fun y => partialDeriv i w y c) = fun _ => (0 : ℝ) := fun i w hw hwz => by
          have := partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) c)
            hw i
          simp only [ContinuousLinearMap.proj_apply] at this
          rw [← this, hwz, partialDeriv_const]
          rfl
        have hz2 : ∀ i, partialDeriv i (partialDeriv i u) x c = 0 := fun i =>
          congrFun (hc i _ (contDiff_partialDeriv hu' i) (hc i u hu' hz)) x
        simp [diagLaplace, hz2] }
  isDiffOp := isDiffOpOfOrder_diagLaplace ha
  exists_metric x := by
    refine ⟨diagForm a x, fun φ hφ => ?_, fun f hf v => ?_⟩
    · refine lt_of_lt_of_eq ?_ (diagForm_apply x (φ : Rn n →L[ℝ] ℝ)).symm
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hpos i x).le (mul_self_nonneg _)) ?_
      by_contra hne
      push Not at hne
      refine hφ (show (φ : Rn n →L[ℝ] ℝ) = 0 from ContinuousLinearMap.coe_injective
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_))
      have h0 := hne i (Finset.mem_univ i)
      have := le_antisymm h0 (mul_nonneg (hpos i x).le (mul_self_nonneg _))
      simp [(hpos i x).ne'] at this ⊢
      exact this
    · rw [symbol_diagLaplace (contMDiff_iff_contDiff.mp hf), mfderiv_eq_fderiv,
        show (euclideanBundle n deg).proj x = 1 from rfl, Matrix.one_mulVec]
      exact congrArg (fun t => (-2 * t) • v) (diagForm_apply (a := a) x (fderiv ℝ f x)).symm

/-- The metric of `-∑ a_i ∂_i²` takes the value `a_i` on the `i`-th coordinate covector: it is
that of the operator and not a fixed Euclidean one. -/
theorem metric_diagLaplace (x : Rn n) (i : Fin n) (c : Fin N)
    (g : QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ))
    (hg : ∀ f : Rn n → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ v : Fin N → ℝ,
      (diagLaplace deg a).symbol 2 f x v = (-2 * g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • v) :
    g (EuclideanSpace.proj (𝕜 := ℝ) i : Rn n →L[ℝ] ℝ) = a i x := by
  have hp : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) i : Rn n →L[ℝ] ℝ) :=
    ContinuousLinearMap.contDiff _
  have h := congrFun (hg _ (contMDiff_iff_contDiff.mpr hp) (Pi.single c 1)) c
  rw [symbol_diagLaplace hp, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h
  rw [Finset.sum_eq_single i] at h
  · have h1 : partialDeriv i (EuclideanSpace.proj (𝕜 := ℝ) i : Rn n →L[ℝ] ℝ) x = 1 := by
      simp only [partialDeriv, ContinuousLinearMap.fderiv]
      simp
    rw [h1] at h
    linarith
  · intro j _ hj
    simp only [partialDeriv, ContinuousLinearMap.fderiv]
    simp [hj.symm]
  · simp

end Laplacian

section Congr

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Rn n) M] {E : FieldBundle n M}

/-- Operators that agree on smooth maps have the same iterated commutators there. -/
theorem iteratedCommutator_congr {A B : (X → V) → X → W}
    (h : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A u = B u) (fs : List (X → ℝ))
    (hfs : ∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) {u : X → V} (hu : ContMDiff IX 𝓘(ℝ, V) ∞ u) :
    iteratedCommutator fs A u = iteratedCommutator fs B u := by
  induction fs generalizing u with
  | nil => exact h u hu
  | cons f fs ih =>
    have hfs' : ∀ g ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ g := fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    change BVTheory.commutator f (iteratedCommutator fs A) u =
      BVTheory.commutator f (iteratedCommutator fs B) u
    simp only [BVTheory.commutator, ih hfs' ((hfs f List.mem_cons_self).smul hu), ih hfs' hu]

/-- Being a generalised Laplacian depends only on the values on smooth maps. -/
theorem isGeneralisedLaplacian_congr {D D' : FieldOp E} (hD : IsGeneralisedLaplacian D)
    (h : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → D u = D' u)
    (hproj : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → D' (E.projectField u) = D' u) :
    IsGeneralisedLaplacian D' := by
  have hd : IsDiffOpOfOrder (𝓡 n) 2 D' :=
    { contMDiff_apply := fun u hu => h u hu ▸ hD.isDiffOp.contMDiff_apply u hu
      map_add := fun u v hu hv => by
        rw [← h _ (hu.add hv), ← h _ hu, ← h _ hv]; exact hD.isDiffOp.map_add u v hu hv
      map_smul := fun c u hu => by
        have hcu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (c • u) :=
          (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu
        rw [← h _ hcu, ← h _ hu]
        exact hD.isDiffOp.map_smul c u hu
      iteratedCommutator_eq_zero := fun fs hl hfs u hu => by
        rw [← iteratedCommutator_congr h fs hfs hu]
        exact hD.isDiffOp.iteratedCommutator_eq_zero fs hl hfs u hu }
  refine ⟨⟨⟨2, hd⟩, hproj, fun u hu => ?_, fun u hu a x hz => ?_⟩, hd, fun x => ?_⟩
  · rw [← h u hu]; exact hD.isFieldOperator.projectField_apply u hu
  · rw [← h u hu]; exact hD.isFieldOperator.apply_eq_zero u hu a x hz
  · obtain ⟨g, hg, hs⟩ := hD.exists_metric x
    refine ⟨g, hg, fun f hf v => ?_⟩
    rw [← hs f hf v]
    exact (congrFun (iteratedCommutator_congr h (List.replicate 2 f)
      (fun k hk => (List.eq_of_mem_replicate hk) ▸ hf) contMDiff_const) x).symm

end Congr

/-- Functions, one-forms and two-forms on the plane: `f, a dx + b dy, w dx ∧ dy`. -/
abbrev planeForms : FieldBundle 2 (Rn 2) := euclideanBundle 2 ![0, 1, 1, 2]

/-- The part of degree `p` of a value in the four components. -/
def degreePart (p : ℤ) : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  ContinuousLinearMap.pi fun c : Fin 4 =>
    if (![0, 1, 1, 2] : Fin 4 → ℤ) c = p then ContinuousLinearMap.proj (R := ℝ) c else 0

theorem degreePart_apply (p : ℤ) (v : Fin 4 → ℝ) (c : Fin 4) :
    degreePart p v c = if (![0, 1, 1, 2] : Fin 4 → ℤ) c = p then v c else 0 := by
  unfold degreePart
  split_ifs <;> simp [*]

/-- The coefficients of `d`: `∂_x` and `∂_y` with the maps of degree one they come with. -/
def deRhamCoeff (t : ℝ) : Fin 2 → (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  ![ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4), 0,
      t • ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)],
    ContinuousLinearMap.pi ![0, 0, ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4),
      -(t • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4))]]

theorem deRhamCoeff_zero (t : ℝ) (v : Fin 4 → ℝ) : deRhamCoeff t 0 v = ![0, v 0, 0, t * v 2] := by
  ext c
  fin_cases c <;> simp [deRhamCoeff]

theorem deRhamCoeff_one (t : ℝ) (v : Fin 4 → ℝ) : deRhamCoeff t 1 v = ![0, 0, v 0, -(t * v 1)] := by
  ext c
  fin_cases c <;> simp [deRhamCoeff]

/-- `d` with its second map multiplied by `t`: the de Rham complex at `t = 1`, its first map alone
at `t = 0`. -/
def deRhamScaled (t : ℝ) : FieldOp planeForms :=
  firstOrder (deRhamCoeff t) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))

/-- The de Rham differential of the plane. -/
abbrev planeDeRham : FieldOp planeForms := deRhamScaled 1

theorem onDegree_deRhamScaled (t : ℝ) (p : ℤ) :
    FieldOp.onDegree (deRhamScaled t) p = firstOrder (deRhamCoeff t) (degreePart p) := by
  funext u
  have : (fun x c => if planeForms.degree c = p then u x c else 0) =
      fun y => degreePart p (u y) := by
    funext x c
    exact (degreePart_apply p (u x) c).symm
  show deRhamScaled t _ = _
  rw [this]
  rfl

theorem symbol_deRhamScaled (t : ℝ) {f : Rn 2 → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℤ) (x : Rn 2)
    (v : Fin 4 → ℝ) :
    (FieldOp.onDegree (deRhamScaled t) p).symbol 1 f x v =
      ![0, partialDeriv 0 f x * degreePart p v 0, partialDeriv 1 f x * degreePart p v 0,
        t * (partialDeriv 0 f x * degreePart p v 2 - partialDeriv 1 f x * degreePart p v 1)] := by
  rw [onDegree_deRhamScaled]
  refine (congrFun (commutator_firstOrder (deRhamCoeff t) (degreePart p) hf contDiff_const)
    x).trans ?_
  rw [Fin.sum_univ_two, deRhamCoeff_zero, deRhamCoeff_one]
  ext c
  fin_cases c <;> simp
  ring

theorem isFieldOperator_deRhamScaled (t : ℝ) : IsFieldOperator 1 (deRhamScaled t) where
  isDiffOp := ⟨1, isDiffOpOfOrder_firstOrder _ _⟩
  apply_projectField u _ := by rw [projectField_euclideanBundle]
  projectField_apply u _ := projectField_euclideanBundle _ _
  apply_eq_zero u hu a x h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hc : ∀ (i : Fin 2) (c : Fin 4), (![0, 1, 1, 2] : Fin 4 → ℤ) c + 1 =
        (![0, 1, 1, 2] : Fin 4 → ℤ) a → partialDeriv i u x c = 0 := fun i c hca => by
      have e := congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => ℝ) c) hu' i) x
      simp only [ContinuousLinearMap.proj_apply] at e
      rw [← e, show (fun y => u y c) = fun _ => (0 : ℝ) from funext fun y => h y c hca,
        partialDeriv_const]
      rfl
    show firstOrder (deRhamCoeff t) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) u x a = 0
    rw [firstOrder_apply _ _ hu', Fin.sum_univ_two, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, deRhamCoeff_zero, deRhamCoeff_one]
    fin_cases a
    · simp
    · simp [hc 0 0 rfl]
    · simp [hc 1 0 rfl]
    · simp [hc 0 2 rfl, hc 1 1 rfl]

theorem deRhamScaled_deRhamScaled (t : ℝ) {u : Rn 2 → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    deRhamScaled t (deRhamScaled t u) = 0 := by
  have h := contMDiff_iff_contDiff.mp
    ((isDiffOpOfOrder_firstOrder (deRhamCoeff t)
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))).contMDiff_apply u (contMDiff_iff_contDiff.mpr hu))
  have hcomp : ∀ (c : Fin 4) (j : Fin 2) (x : Rn 2), partialDeriv j (deRhamScaled t u) x c =
      partialDeriv j (fun y => deRhamScaled t u y c) x := fun c j x =>
    (congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c)
      h j) x).symm
  have hval : ∀ y, deRhamScaled t u y =
      deRhamCoeff t 0 (partialDeriv 0 u y) + deRhamCoeff t 1 (partialDeriv 1 u y) := fun y => by
    rw [deRhamScaled, firstOrder_apply _ _ hu, Fin.sum_univ_two]
    rfl
  funext x a
  show firstOrder (deRhamCoeff t) (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)) (deRhamScaled t u) x a = 0
  rw [firstOrder_apply _ _ (show ContDiff ℝ ∞ (deRhamScaled t u) from h), Fin.sum_univ_two,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, deRhamCoeff_zero, deRhamCoeff_one]
  have h0 : ∀ j, partialDeriv j (deRhamScaled t u) x 0 = 0 := fun j => by
    rw [hcomp 0 j x, show (fun y => deRhamScaled t u y 0) = fun _ => (0 : ℝ) from funext fun y => by
      simp [hval y, deRhamCoeff_zero, deRhamCoeff_one], partialDeriv_const]
    rfl
  have h12 : partialDeriv 0 (deRhamScaled t u) x 2 = partialDeriv 1 (deRhamScaled t u) x 1 := by
    rw [hcomp 2 0 x, hcomp 1 1 x,
      show (fun y => deRhamScaled t u y 2) = fun y => partialDeriv 1 u y 0 from funext fun y => by
        simp [hval y, deRhamCoeff_zero, deRhamCoeff_one],
      show (fun y => deRhamScaled t u y 1) = fun y => partialDeriv 0 u y 0 from funext fun y => by
        simp [hval y, deRhamCoeff_zero, deRhamCoeff_one]]
    have e : ∀ i j : Fin 2, partialDeriv j (fun y => partialDeriv i u y 0) x =
        partialDeriv j (partialDeriv i u) x 0 := fun i j =>
      congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)
        (contDiff_partialDeriv hu i) j) x
    rw [e, e, partialDeriv_comm hu 0 1]
  fin_cases a <;> simp [h0, h12]

/-- The de Rham complex of the plane is elliptic: in particular it is exact at one-forms. -/
theorem isEllipticComplex_planeDeRham : IsEllipticComplex planeDeRham where
  isFieldOperator := isFieldOperator_deRhamScaled 1
  apply_apply u hu := deRhamScaled_deRhamScaled 1 (contMDiff_iff_contDiff.mp hu)
  exists_orders := by
    refine ⟨fun _ => 1, fun p => ?_, fun x f hf hdf p v _ hv h0 => ?_⟩
    · rw [onDegree_deRhamScaled]
      exact isDiffOpOfOrder_firstOrder _ _
    · have hf' := contMDiff_iff_contDiff.mp hf
      set ξ := partialDeriv 0 f x with hξ
      set η := partialDeriv 1 f x with hη
      have hS : ξ * ξ + η * η ≠ 0 := by
        intro hS
        refine hdf ?_
        have h1 : ξ = 0 ∧ η = 0 := mul_self_add_mul_self_eq_zero.mp hS
        rw [mfderiv_eq_fderiv]
        show (fderiv ℝ f x : Rn 2 →L[ℝ] ℝ) = 0
        refine ContinuousLinearMap.coe_injective
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_)
        fin_cases i
        · simpa [hξ, partialDeriv] using h1.1
        · simpa [hη, partialDeriv] using h1.2
      rw [symbol_deRhamScaled 1 hf' p x v, ← hξ, ← hη] at h0
      refine ⟨![(ξ * v 1 + η * v 2) / (ξ * ξ + η * η), -(η * v 3) / (ξ * ξ + η * η),
        ξ * v 3 / (ξ * ξ + η * η), 0], ?_⟩
      rw [symbol_deRhamScaled 1 hf' (p - 1) x, ← hξ, ← hη]
      have e1 := congrFun h0 1
      have e2 := congrFun h0 2
      have e3 := congrFun h0 3
      simp only [degreePart_apply] at e1 e2 e3
      simp at e1 e2 e3
      rcases eq_or_ne p 0 with rfl | hp0
      · have : v 0 = 0 := by
          rcases e1 with h | h
          · rcases e2 with h' | h'
            · exact absurd (by rw [h, h']; ring) hS
            · exact h'
          · exact h
        have h1 : v 1 = 0 := hv (1 : Fin 4) (by decide)
        have h2 : v 2 = 0 := hv (2 : Fin 4) (by decide)
        have h3 : v 3 = 0 := hv (3 : Fin 4) (by decide)
        ext c
        fin_cases c <;> simp [degreePart_apply, this, h1, h2, h3]
      rcases eq_or_ne p 1 with rfl | hp1
      · have e : ξ * v 2 - η * v 1 = 0 := by simpa using e3
        have h0' : v 0 = 0 := hv (0 : Fin 4) (by decide)
        have h3 : v 3 = 0 := hv (3 : Fin 4) (by decide)
        ext c
        fin_cases c <;> simp [degreePart_apply, h0', h3]
        · rw [← mul_div_assoc, div_eq_iff hS]
          linear_combination η * e
        · rw [← mul_div_assoc, div_eq_iff hS]
          linear_combination -ξ * e
      rcases eq_or_ne p 2 with rfl | hp2
      · ext c
        have h0' : v 0 = 0 := hv (0 : Fin 4) (by decide)
        have h1 : v 1 = 0 := hv (1 : Fin 4) (by decide)
        have h2 : v 2 = 0 := hv (2 : Fin 4) (by decide)
        fin_cases c <;> simp [degreePart_apply, h0', h1, h2]
        have hS' : ξ ^ 2 + η ^ 2 ≠ 0 := by simpa [sq] using hS
        field_simp
        ring
      have hz : ∀ c : Fin 4, v c = 0 := fun c => hv c (by fin_cases c <;> simp <;> omega)
      have h0q : (0 : ℤ) ≠ p - 1 := by omega
      have h1q : (1 : ℤ) ≠ p - 1 := by omega
      ext c
      fin_cases c <;> simp [degreePart_apply, hz, h0q, h1q]

/-- With its second map replaced by zero the de Rham complex is not elliptic: it is not exact at
one-forms. -/
theorem not_isEllipticComplex_truncatedDeRham : ¬IsEllipticComplex (deRhamScaled 0) := by
  rintro ⟨-, -, r, hr, h⟩
  let f : Rn 2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hd0 : partialDeriv 0 f 0 = 1 := by
    simp only [partialDeriv, ContinuousLinearMap.fderiv]
    simp [f]
  have hd1 : partialDeriv 1 f 0 = 0 := by
    simp only [partialDeriv, ContinuousLinearMap.fderiv]
    simp [f]
  have hne : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f 0 ≠ 0 := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    intro h
    have : f (EuclideanSpace.single 0 1) = (0 : Rn 2 →L[ℝ] ℝ) (EuclideanSpace.single 0 1) :=
      congrArg (fun φ : Rn 2 →L[ℝ] ℝ => φ (EuclideanSpace.single 0 1)) h
    simp [f] at this
  have hzero : FieldOp.onDegree (deRhamScaled 0) 1 = fun _ => 0 := by
    funext u x
    rw [onDegree_deRhamScaled]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hv0 : ∀ y, degreePart 1 (u y) 0 = 0 := fun y => by simp [degreePart_apply]
    have h0 : partialDeriv i (fun y => degreePart 1 (u y)) x 0 = 0 := by
      by_cases hd : DifferentiableAt ℝ (fun y => degreePart 1 (u y)) x
      · have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.comp x
          hd.hasFDerivAt).fderiv
        simp [Function.comp_def, hv0] at this
        exact (congrArg (fun φ : Rn 2 →L[ℝ] ℝ => φ (EuclideanSpace.single i 1)) this).symm
      · simp [partialDeriv, fderiv_zero_of_not_differentiableAt hd]
    fin_cases i
    · ext c
      fin_cases c <;> simp [deRhamCoeff_zero]
      simpa using h0
    · ext c
      fin_cases c <;> simp [deRhamCoeff_one]
      simpa using h0
  have hnil : ∀ (fs : List (Rn 2 → ℝ)) (u : Rn 2 → Fin 4 → ℝ),
      iteratedCommutator fs (fun _ : Rn 2 → Fin 4 → ℝ => (0 : Rn 2 → Fin 4 → ℝ)) u = 0 := by
    intro fs
    induction fs with
    | nil => intro u; rfl
    | cons g fs ih =>
      intro u
      change BVTheory.commutator g (iteratedCommutator fs _) u = 0
      simp [BVTheory.commutator, ih]
  obtain ⟨w, hw⟩ := h 0 f (contMDiff_iff_contDiff.mpr hf) hne 1 ![0, 0, 1, 0]
    (Matrix.one_mulVec _) (fun c hc => by fin_cases c <;> simp_all)
    (by rw [hzero]; exact congrFun (hnil _ _) 0)
  simp only [show (1 : ℤ) - 1 = 0 from rfl] at hw
  match hm : r 0 with
  | 0 =>
    rw [hm] at hw
    have e : FieldOp.onDegree (deRhamScaled 0) 0 (fun _ => w) (0 : Rn 2) = 0 := by
      rw [onDegree_deRhamScaled, firstOrder_apply _ _ contDiff_const]
      simp [partialDeriv_const]
    simpa using congrFun (e.symm.trans hw) 2
  | 1 =>
    rw [hm, symbol_deRhamScaled 0 hf, hd0, hd1] at hw
    simpa using congrFun hw 2
  | k + 2 =>
    rw [hm] at hw
    have hk : ∀ (k : ℕ) (u : Rn 2 → Fin 4 → ℝ), ContDiff ℝ ∞ u →
        iteratedCommutator (List.replicate (k + 2) (f : Rn 2 → ℝ))
          (FieldOp.onDegree (deRhamScaled 0) 0) u = 0 := by
      intro k
      induction k with
      | zero =>
        intro u hu
        rw [onDegree_deRhamScaled]
        exact (isDiffOpOfOrder_firstOrder (deRhamCoeff 0) (degreePart 0)).iteratedCommutator_eq_zero
          _ rfl (fun g hg => by
            rw [List.eq_of_mem_replicate hg]; exact contMDiff_iff_contDiff.mpr hf) u
          (contMDiff_iff_contDiff.mpr hu)
      | succ k ih =>
        intro u hu
        change BVTheory.commutator f (iteratedCommutator (List.replicate (k + 2) (f : Rn 2 → ℝ))
          (FieldOp.onDegree (deRhamScaled 0) 0)) u = 0
        simp [BVTheory.commutator, ih u hu, ih _ (hf.smul hu)]
    simpa using congrFun ((congrFun (hk k _ contDiff_const) 0).symm.trans hw) 2

/-- The coefficients of `d + d*` on the forms of the plane. -/
def diracCoeff : Fin 2 → (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  ![ContinuousLinearMap.pi ![-ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4),
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4),
      -ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4),
      ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4)],
    ContinuousLinearMap.pi ![-ContinuousLinearMap.proj (R := ℝ) (2 : Fin 4),
      ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4),
      ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4),
      -ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)]]

/-- The rolled-up operator `d + d*` of the de Rham complex of the plane. -/
def planeDirac : FieldOp planeForms :=
  firstOrder diracCoeff (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))

/-- The square of `d + d*` is the Laplacian on forms. -/
theorem planeDirac_sq {u : Rn 2 → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) :
    planeDirac (planeDirac u) = diagLaplace ![0, 1, 1, 2] (fun _ _ => 1) u := by
  have h := contMDiff_iff_contDiff.mp
    ((isDiffOpOfOrder_firstOrder diracCoeff
      (ContinuousLinearMap.id ℝ (Fin 4 → ℝ))).contMDiff_apply u (contMDiff_iff_contDiff.mpr hu))
  funext x
  show firstOrder _ _ (planeDirac u) x = -∑ i, (1 : ℝ) • partialDeriv i (partialDeriv i u) x
  have hd : ∀ j, partialDeriv j (planeDirac u) x =
      diracCoeff 0 (partialDeriv j (partialDeriv 0 u) x) +
        diracCoeff 1 (partialDeriv j (partialDeriv 1 u) x) := fun j => by
    have e : planeDirac u = (fun y => diracCoeff 0 (partialDeriv 0 u y)) +
        fun y => diracCoeff 1 (partialDeriv 1 u y) := funext fun y => by
      rw [planeDirac, firstOrder_apply _ _ hu, Fin.sum_univ_two]
      rfl
    rw [e, partialDeriv_add (u := fun y => diracCoeff 0 (partialDeriv 0 u y))
      (v := fun y => diracCoeff 1 (partialDeriv 1 u y))
      ((diracCoeff 0).contDiff.comp (contDiff_partialDeriv hu 0))
      ((diracCoeff 1).contDiff.comp (contDiff_partialDeriv hu 1)) j,
      partialDeriv_comp _ (contDiff_partialDeriv hu 0),
      partialDeriv_comp _ (contDiff_partialDeriv hu 1)]
    rfl
  rw [firstOrder_apply _ _ (show ContDiff ℝ ∞ (planeDirac u) from h), Fin.sum_univ_two,
    Fin.sum_univ_two, hd, hd, partialDeriv_comm hu 1 0]
  ext c
  fin_cases c <;> simp [diracCoeff] <;> ring

/-- `(d + d*)²` is a generalised Laplacian on the forms of the plane. -/
theorem isGeneralisedLaplacian_planeDirac_sq :
    IsGeneralisedLaplacian (fun u => planeDirac (planeDirac u) : FieldOp planeForms) :=
  isGeneralisedLaplacian_congr (E := planeForms)
    (isGeneralisedLaplacian_diagLaplace (deg := ![0, 1, 1, 2]) (a := fun _ _ => 1)
      (fun _ => contDiff_const) fun _ _ => one_pos)
    (fun _ hu => (planeDirac_sq (contMDiff_iff_contDiff.mp hu)).symm)
    fun _ _ => by rw [projectField_euclideanBundle]

end FurtherTheory.BVExamples
