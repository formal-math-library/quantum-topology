/-
Metrics which are prescribed along a piece of a manifold, with a given connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatSections

/-!
# Metrics which are prescribed along a piece, with a given connection

Let a map of bundles over an open piece of a manifold keep the connections, but not the metrics.
Then there is another description of the bundle over the whole manifold, with the same connection,
which is identified with the bundle over the piece near a given closed part of it.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.exists_extension`: the description.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}

/-- **A metric which is prescribed along a piece.**  A map of bundles over the piece `j` which keeps
the connections is, near the closed part `C`, an identification with another description of the
bundle, and this is flat where the bundle is flat. -/
theorem IsBundleMap.exists_extension [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (h : F'.IsBundleMap F j U B 0) (hj : T'.IsPositive T j) {C : Set M}
    (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U₁ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set N)
      (hs : IsOpen s), T₁.IsPositive T (.refl M) ∧ (∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) ∧
        F.IsCovered F₁.toMetricBundle (.refl M) U₁ ∧ C ⊆ (j.restrOpen s hs).target ∧
          F'.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            ∀ y, (∀ᶠ z in 𝓝 y, ∀ i k, F.curvatureMap i k z = 0) →
              ∀ i k, F₁.curvatureMap i k y = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨φ, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := I)
    (n := (⊤ : ℕ∞)) j.open_target.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCj)
  obtain ⟨O, hO, hCO, hO1⟩ := eventually_nhdsSet_iff_exists.1 h1
  obtain ⟨G, -, hG⟩ := MetricFrame.exists_isIsometry_stretch hj φ.contMDiff (fun y => (h2 y).1)
    (fun y => (h2 y).2) fun y hy => by_contra fun h =>
      notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy
  have hs := j.isOpen_inter_preimage hO
  obtain ⟨S, hS, hm, U₁, hU₁, hm₁, hiso, hU, -⟩ :=
    exists_isIsomorphism_regauge (F := F.stretch G) (hG hs fun x hx => hO1 _ hx.2.2) h.map_mul
      fun k l x hx => h.isCovered k l x hx.1
  set F₁ := (F.stretch G).regauge hS hm U₁ hU₁ hm₁
  have hder (i : Fin n) (f : M → ℍ[ℝ]) (y : M) : F₁.deriv i (fun y => U₁ y (f y)) y =
      U₁ y (∑ l, (S y * G.toFun y) i l • F.deriv l f y) := by
    rw [sum_mul_smul]
    refine ((F.stretch G).toMetricBundle.deriv_regauge hS hm U₁ hU₁ i f y).trans
      (congrArg (U₁ y) (Finset.sum_congr rfl fun l _ => congrArg (S y i l • ·) ?_))
    exact F.toMetricBundle.deriv_stretch G l f y
  refine ⟨_, F₁, U₁, _, hs, ?_, hm₁, fun k l x _ hk hl => ?_, fun y hy => ⟨hCj hy,
    j.map_target (hCj hy), ?_⟩, MetricBundle.isIdentification_of_forall hiso.toIsIdentification
      fun f x hx hf => ?_, fun y hy i k => ?_⟩
  · refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨S x * G.toFun x, ?_,
      fun i => ?_⟩⟩
    · rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2, one_mul]
      exact G.det_pos x
    · show mfderiv I I id x (∑ l, S x i l • ∑ m, G.toFun x l m • T.frame m x) = _
      rw [mfderiv_id, ← sum_mul_smul]
      rfl
  · refine (F.contMDiffAt_change hk hl).congr_of_eventuallyEq (.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    show F.turn k y ((U₁ y).symm (U₁ y ((F.turn l y).symm p))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  · rw [mem_preimage, j.right_inv (hCj hy)]
    exact hCO hy
  · set f₀ : M → ℍ[ℝ] := fun y => (U₁ y).symm (f y)
    have hf₀ : F.IsSmoothAt f₀ (j x) := hf
    have h3 : f ∘ j =ᶠ[𝓝 x] fun y => (U y).symm (f₀ (j y)) := by
      filter_upwards [(j.restrOpen _ hs).open_source.mem_nhds hx] with y hy
      rw [← hU y hy]
      exact ((U₁ (j y)).apply_symm_apply _).symm
    have h4 : B x = S (j x) * G.toFun (j x) := T.eq_of_sum_smul_frame_eq fun i => by
      rw [← h.mfderiv_frame i hx.1, sum_mul_smul]
      exact hiso.mfderiv_frame i x hx
    refine ⟨(h.isSmoothAt_comp hx.1 hf₀).congr_of_eventuallyEq h3, fun i => ?_⟩
    have h5 : f = fun y => U₁ y (f₀ y) := funext fun y => ((U₁ y).apply_symm_apply _).symm
    show F'.deriv i (f ∘ j) x = F₁.deriv i f (j x)
    rw [MetricBundle.deriv_congr_of_eventuallyEq h3, h.deriv_comp i hx.1 hf₀.isDiffAt, h4,
      ← show U₁ (j x) = (U x).symm from hU x hx, h5, hder]
    simp [f₀, Ring.lie_def]
  · refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨f, hf, hf0⟩ := MetricBundle.exists_gradient_eq_zero hy ((U₁ y).symm p)
    have h3 : F₁.IsSmoothAt (fun z => U₁ z (f z)) y :=
      ContMDiffAt.congr_of_eventuallyEq hf0.self_of_nhds.1 (.of_forall
        (congrFun ((F.stretch G).toMetricBundle.read_regauge hS hm U₁ hU₁ (T.index y) f)))
    have h4 : F₁.gradient (fun z => U₁ z (f z)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hf0] with z hz
      refine PiLp.ext fun i => (hder i f z).trans ?_
      have h5 (l : Fin n) : F.deriv l f z = 0 := congrArg (· l) hz.2
      simp [h5]
    have h5 := MetricBundle.extDeriv_gradient h3 i k
    rw [hf, LinearIsometryEquiv.apply_symm_apply] at h5
    have h6 := notMem_tsupport_iff_eventuallyEq.2 h4
    rw [← h5, MetricBundle.extDeriv, MetricBundle.deriv_eq_zero_of_notMem_tsupport _ h6,
      MetricBundle.deriv_eq_zero_of_notMem_tsupport _ h6]
    simp

end FurtherProofs.InstantonKnot.QuaternionBundle
