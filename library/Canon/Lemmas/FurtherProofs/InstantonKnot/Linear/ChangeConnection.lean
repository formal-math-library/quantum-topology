/-
The index of an operator of Dirac type does not depend on the connection.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Vanishing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ClosedField

/-!
# The index for different connections

On a closed manifold two connections on one bundle differ by a bounded field.  So the sections of
class `L²_1` are the same, and an operator of Dirac type has the same index for both connections.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.index_eq_of_gradient`: the index.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F G : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W}
  {Q : M → V →L[ℝ] PiLp 2 fun _ : Fin n => V}

/-- **The index does not depend on the connection.**  The bundles `F` and `G` have the same smooth
sections, and their covariant derivatives differ by the field `Q`. -/
theorem IsParallelSymbol.index_eq_of_gradient (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
    (hFG : ∀ u, F.IsSmooth u ↔ G.IsSmooth u)
    (hQ : ∀ u, F.IsSmooth u → F.forms.IsSmooth fun x => Q x (u x))
    (hG : ∀ u, F.IsSmooth u → ∀ x, G.gradient u x = F.gradient u x + Q x (u x)) :
    (G.diracOperator γ 0).toLinearMap.index = (F.diracOperator γ 0).toLinearMap.index := by
  obtain ⟨C, hC⟩ := exists_norm_field_le hQ
  set c : ℝ≥0 := max 1 C.toNNReal
  have hc : C ≤ c := (Real.le_coe_toNNReal C).trans (by exact_mod_cast le_max_right _ _)
  have h1c : 1 ≤ c := le_max_left _ _
  have h1c' : (1 : ℝ) ≤ c := by exact_mod_cast h1c
  have hvol : T.volume ≤ (c : ℝ≥0∞) • T.volume := Measure.le_iff.2 fun s _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_left zero_le (by exact_mod_cast h1c)
  have hid (x : M) : ‖ContinuousLinearMap.id ℝ V‖ ≤ c := ContinuousLinearMap.norm_id_le.trans h1c'
  have hQ' (u : M → V) (x : M) : ‖Q x (u x)‖ ≤ c * ‖u x‖ :=
    (Q x).le_of_opNorm_le ((hC x).trans hc) _
  have hY : IsJetField F G (fun _ => .id ℝ V) c :=
    ⟨hvol, h1c, (hFG _).1, hid, fun {u} x hu => by
      refine ((congrArg norm (hG u hu x)).trans_le (norm_add_le _ _)).trans ?_
      nlinarith [hQ' u x, norm_nonneg (F.gradient u x)]⟩
  have hZ : IsJetField G F (fun _ => .id ℝ V) c :=
    ⟨hvol, h1c, (hFG _).2, hid, fun {u} x hu => by
      refine ((congrArg norm (eq_sub_of_add_eq (hG u ((hFG u).2 hu) x).symm)).trans_le
        (norm_sub_le _ _)).trans ?_
      nlinarith [hQ' u x, norm_nonneg (G.gradient u x)]⟩
  obtain ⟨e, -, -, he, -, -⟩ := hY.exists_jetEquiv hZ (fun _ _ => rfl) fun _ _ => rfl
  have hB : MemLp (fun x => symbolMap γ ∘L Q x) ∞ T.volume :=
    (ContinuousLinearMap.compL ℝ V (PiLp 2 fun _ : Fin n => V) W (symbolMap γ)).comp_memLp'
      (memLp_top_field hQ)
  have key : G.diracOperator γ 0 ∘L (e : F.jets →L[ℝ] G.jets) -
      (ContinuousLinearEquiv.refl ℝ (Lp W 2 T.volume) : _ →L[ℝ] _) ∘L F.diracOperator γ 0 =
        fieldMulL T.volume _ hB ∘L F.jetValue := by
    refine ContinuousLinearMap.ext fun J => ?_
    refine jets_induction (isClosed_eq (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _)) (fun J w _ hJ => Lp.ext ?_) J
    filter_upwards [Lp.coeFn_sub (G.diracOperator γ 0 (e J)) (F.diracOperator γ 0 J),
      (he J w hJ).coeFn_diracOperator γ, hJ.coeFn_diracOperator γ,
      coeFn_fieldMulL hB (F.jetValue J), hJ.fst_ae_eq] with x h1 h2 h3 h4 h5
    refine h1.trans ((congrArg₂ (· - ·) h2 h3).trans (Eq.trans ?_ h4.symm))
    have h6 : F.jetValue J x = w x := h5
    have h7 := congrArg (symbolMap γ) (hG w hJ.isSmooth x)
    rw [map_add, symbolMap_apply, symbolMap_apply γ (F.gradient w x)] at h7
    rw [h6]
    exact sub_eq_iff_eq_add'.2 h7
  refine (FloerAnalysis.isFredholm_index_eq_of_intertwine (h.isFredholm_of_compactSpace hγ 0).1 e
    (.refl ℝ _) ?_).2
  rw [key]
  exact F.isCompactOperator_jetValue.clm_comp (fieldMulL T.volume _ hB)

end FurtherProofs.InstantonKnot
