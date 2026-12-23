/-
The value of a one-form on a tangent vector, in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfFrames

/-!
# The value of a one-form on a tangent vector

A one-form with values in a bundle is a function which gives its values on the frame.  Its value on
any tangent vector is the combination with the coefficients of the vector.  Along a smooth map into
the manifold the values on a smooth vector field are as smooth as the form.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.coeff`: the coefficients of a tangent vector.
* `FurtherProofs.InstantonKnot.MetricFrame.value`: the value of a one-form.

## Main results

* `FurtherProofs.InstantonKnot.contMDiffAt_coeff_comp`: coefficients in smooth frames along maps.
* `FurtherProofs.InstantonKnot.MetricBundle.turn_value`: the value in a gauge.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The coefficients in a smooth frame of a smooth vector field along a smooth map. -/
theorem contMDiffAt_coeff_comp [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    {e : ι → (x : M) → TangentSpace I x} {u : Set M} (he : IsLocalFrameOn I E ∞ e u)
    (hu : IsOpen u) {q : N → M} {v : (p : N) → TangentSpace I (q p)} {p₀ : N} (hp₀ : q p₀ ∈ u)
    (hv : ContMDiffAt I' (I.prod 𝓘(ℝ, E)) ∞ (fun p => (⟨q p, v p⟩ : TangentBundle I M)) p₀)
    (j : ι) : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (fun p => he.coeff j (q p) (v p)) p₀ := by
  set t := trivializationAt E (TangentSpace I) (q p₀) with ht
  set b := Module.finBasis ℝ E
  have ht₀ : q p₀ ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' (q p₀)
  have hq : ContMDiffAt I' I ∞ q p₀ := (Bundle.contMDiffAt_totalSpace.1 hv).1
  have h1 (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞
      (fun p => he.coeff j (q p) (t.localFrame b i (q p))) p₀ :=
    (contMDiffAt_coeff he hu hp₀ (contMDiffAt_localFrame_of_mem ∞ t b i ht₀) j).comp p₀ hq
  have h2 (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞
      (fun p => b.repr (t ⟨q p, v p⟩).2 i) p₀ :=
    (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp p₀
      (Bundle.contMDiffAt_totalSpace.1 hv).2
  refine (contMDiffAt_finsetSum fun i (_ : i ∈ Finset.univ) =>
    (h2 i).smul (h1 i)).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds ht₀)] with p hp
  have h3 := t.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := fun _ => (v p : E)) hp
  have h4 (i : Fin (Module.finrank ℝ E)) : t.localFrameCoeff I b i (q p) (v p) =
      b.repr (t ⟨q p, v p⟩).2 i := t.localFrameCoeff_eq_coeff (s := fun _ => (v p : E)) hp
  conv_lhs => rw [show v p = _ from h3]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (· • _) (h4 i)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricFrame

variable (T : MetricFrame I M n)

/-- The coefficient of a tangent vector at the `i`-th vector of the frame. -/
def coeff (i : Fin n) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  ∑ k, T.turn (T.index x) x k i • (T.isLocalFrameOn (T.index x)).coeff k x

/-- A tangent vector is the combination of the frame with its coefficients. -/
theorem sum_coeff_smul (x : M) (v : TangentSpace I x) : ∑ i, T.coeff i x v • T.frame i x = v := by
  have h := (T.isLocalFrameOn (T.index x)).coeff_sum_eq (fun _ => (v : E)) (T.mem_source_index x)
  refine Eq.trans ?_ h.symm
  simp only [coeff, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul, Finset.smul_sum,
    smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
    rw [mul_comm, mul_smul]

/-- The coefficients in a gauge. -/
theorem coeff_gauge {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n)
    (v : TangentSpace I x) :
    (T.isLocalFrameOn k).coeff i x v = ∑ j, T.turn k x i j * T.coeff j x v := by
  have h1 (j : Fin n) : T.frame j x = ∑ m, T.turn k x m j • ∑ l, T.turn k x m l • T.frame l x := by
    have h := congrFun (T.transpose_mul_turn k x) j
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ =>
      congrArg (· • T.frame l x) (congrFun h l).symm)
    simp [Matrix.one_apply]
  have h2 (j : Fin n) : (T.isLocalFrameOn k).coeff i x (T.frame j x) = T.turn k x i j := by
    rw [h1, map_sum]
    refine (Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (T.turn k x m j • ·)
      ((T.isLocalFrameOn k).coeff_self hk i m))).trans ?_
    simp
  conv_lhs => rw [← T.sum_coeff_smul x v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h2, smul_eq_mul, mul_comm]

/-- The value of a one-form on a tangent vector. -/
def value (a : PiLp 2 fun _ : Fin n => V) (x : M) : TangentSpace I x →ₗ[ℝ] V :=
  ∑ i, (T.coeff i x).smulRight (a i)

theorem value_apply (a : PiLp 2 fun _ : Fin n => V) (x : M) (v : TangentSpace I x) :
    T.value a x v = ∑ i, T.coeff i x v • a i := by
  simp [value]

end MetricFrame

variable {T : MetricFrame I M n}

/-- The value of a one-form in a gauge. -/
theorem MetricBundle.turn_value [CompleteSpace E] [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {k : T.Index} {x : M} (hk : x ∈ T.source k) (a : M → PiLp 2 fun _ : Fin n => V)
    (v : TangentSpace I x) :
    F.turn k x (T.value (a x) x v) =
      ∑ i, (T.isLocalFrameOn k).coeff i x v • F.forms.read k a x i := by
  have h1 (i : Fin n) : F.forms.read k a x i = ∑ j, T.turn k x i j • F.turn k x (a x j) :=
    F.forms_turn_apply k x (a x) i
  have h2 : F.turn k x (∑ j, T.coeff j x v • a x j) =
      ∑ j, T.coeff j x v • F.turn k x (a x j) := by simp only [map_sum, map_smul]
  rw [T.value_apply, h2]
  simp only [h1, T.coeff_gauge hk, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h3 : (T.turn k x).transpose.mulVec ((T.turn k x).mulVec fun m => T.coeff m x v) =
      fun m => T.coeff m x v := by
    rw [Matrix.mulVec_mulVec, T.transpose_mul_turn, Matrix.one_mulVec]
  refine (congrFun h3 j).symm.trans ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

end FurtherProofs.InstantonKnot
