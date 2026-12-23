/-
Parallel symbols between metric bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol

/-!
# Parallel symbols

A differential operator of first order `u ↦ ∑ i, γ i (∇ i u)` between two metric bundles is given by
its symbol `γ`, a map of the one-forms with values in the one bundle to the other.  The operators of
Riemannian geometry, such as the exterior derivative and the Dirac operator, have parallel symbols.
The formal adjoint then has the parallel symbol `-(γ i)†`.

## Main definitions

* `FurtherProofs.InstantonKnot.symbolMap`: a symbol as a map of one-forms.
* `FurtherProofs.InstantonKnot.IsParallelSymbol`: parallel symbols.

## Main results

* `FurtherProofs.InstantonKnot.isParallelSymbol_iff`: the map of one-forms is parallel.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.adjoint`: the symbol of the formal adjoint.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The map of one-forms which belongs to a symbol. -/
def symbolMap (γ : Fin n → V →L[ℝ] W) : (PiLp 2 fun _ : Fin n => V) →L[ℝ] W :=
  ∑ i, γ i ∘L PiLp.proj 2 (fun _ : Fin n => V) i

@[simp]
theorem symbolMap_apply (γ : Fin n → V →L[ℝ] W) (a : PiLp 2 fun _ : Fin n => V) :
    symbolMap γ a = ∑ i, γ i (a i) := by
  simp [symbolMap]

/-- The adjoint of the map of one-forms. -/
theorem adjoint_symbolMap_apply [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (γ : Fin n → V →L[ℝ] W) (q : W) (i : Fin n) :
    ContinuousLinearMap.adjoint (symbolMap γ) q i = ContinuousLinearMap.adjoint (γ i) q := by
  classical
  refine ext_inner_right ℝ fun p => ?_
  have h := ContinuousLinearMap.adjoint_inner_left (symbolMap γ)
    (WithLp.toLp 2 (Pi.single i p) : PiLp 2 fun _ : Fin n => V) q
  rw [PiLp.inner_apply, symbolMap_apply] at h
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa [Pi.single_apply, apply_ite] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M n} {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin n → V →L[ℝ] W}

/-- The symbol `γ` is turned by the gauges in the same way as the frame of the manifold, and it is
parallel for the connections. -/
structure IsParallelSymbol (F : MetricBundle T V) (F' : MetricBundle T W)
    (γ : Fin n → V →L[ℝ] W) : Prop where
  turn {k : T.Index} {x : M} (hk : x ∈ T.source k) (i : Fin n) (p : V) :
    F'.turn k x (γ i p) = ∑ j, T.turn k x j i • γ j (F.turn k x p)
  form {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin n) (p : V) :
    F'.form k i x (γ j p) = γ j (F.form k i x p) - ∑ m, T.connection k i x m j • γ m p

/-- The adjoint of a parallel linear map is parallel. -/
theorem IsParallel.adjoint [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {L : V →L[ℝ] W}
    (hL : IsParallel F F' L) : IsParallel F' F (ContinuousLinearMap.adjoint L : W →L[ℝ] V) where
  turn {k x} hk q := ext_inner_right ℝ fun p => by
    obtain ⟨p, rfl⟩ := (F.turn k x).surjective p
    have h := hL.turn hk p
    simp only [ContinuousLinearMap.coe_coe] at h ⊢
    rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, ← h, LinearIsometryEquiv.inner_map_map]
  form {k x} hk i q := ext_inner_right ℝ fun p => by
    have h := hL.form hk i p
    simp only [ContinuousLinearMap.coe_coe] at h ⊢
    rw [ContinuousLinearMap.adjoint_inner_left, eq_neg_of_add_eq_zero_left (F.inner_form k i x _ p),
      ContinuousLinearMap.adjoint_inner_left, ← h,
      eq_neg_of_add_eq_zero_left (F'.inner_form k i x q _)]

/-- **A symbol is parallel if its map of one-forms is so.** -/
theorem isParallelSymbol_iff [CompleteSpace E] [FiniteDimensional ℝ V] :
    IsParallelSymbol F F' γ ↔ IsParallel F.forms F' (symbolMap γ) := by
  classical
  refine ⟨fun h => ⟨fun {k x} hk a => ?_, fun {k x} hk i a => ?_⟩,
    fun h => ⟨fun {k x} hk i p => ?_, fun {k x} hk i j p => ?_⟩⟩
  · simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, map_sum, h.turn hk,
      F.forms_turn_apply, map_smul]
    exact Finset.sum_comm
  · simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, map_sum, h.form hk,
      F.forms_form_apply, map_sub, map_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  · have h1 := h.turn hk (WithLp.toLp 2 (Pi.single i p) : PiLp 2 fun _ : Fin n => V)
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, F.forms_turn_apply] at h1
    simpa [Pi.single_apply, apply_ite] using h1
  · have h1 := h.form hk i (WithLp.toLp 2 (Pi.single j p) : PiLp 2 fun _ : Fin n => V)
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, F.forms_form_apply] at h1
    simpa [Pi.single_apply, apply_ite, Finset.sum_sub_distrib] using h1

/-- **The symbol of the formal adjoint is parallel.** -/
theorem IsParallelSymbol.adjoint [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : IsParallelSymbol F F' γ) :
    IsParallelSymbol F' F fun i => -ContinuousLinearMap.adjoint (γ i) where
  turn {k x} hk i q := ext_inner_right ℝ fun p => by
    obtain ⟨p, rfl⟩ := (F.turn k x).surjective p
    rw [LinearIsometryEquiv.inner_map_map, _root_.neg_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, ← (F'.turn k x).inner_map_map, h.turn hk, inner_sum,
      sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, _root_.neg_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, mul_neg]
  form {k x} hk i j q := ext_inner_right ℝ fun p => by
    rw [_root_.neg_apply, map_neg, inner_neg_left,
      eq_neg_of_add_eq_zero_left (F.inner_form k i x _ p), ContinuousLinearMap.adjoint_inner_left,
      neg_neg, inner_sub_left, _root_.neg_apply, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, eq_neg_of_add_eq_zero_left (F'.inner_form k i x q _),
      neg_neg, h.form hk, inner_sub_right, sum_inner, inner_sum]
    have h1 (m : Fin n) :
        ⟪T.connection k i x m j • (-ContinuousLinearMap.adjoint (γ m)) q, p⟫ =
          -⟪q, T.connection k i x m j • γ m p⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, _root_.neg_apply, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, mul_neg]
    simp only [h1, Finset.sum_neg_distrib, sub_neg_eq_add, sub_add_cancel]

end FurtherProofs.InstantonKnot
