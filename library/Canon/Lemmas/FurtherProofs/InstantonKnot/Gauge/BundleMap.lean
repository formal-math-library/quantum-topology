/-
Isomorphisms of bundles which need not keep the metrics and the connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FormMap
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap.Basic

/-!
# Maps of bundles

An isomorphism of two bundles of quaternion algebras over a partial diffeomorphism carries sections,
one-forms and connections of the second bundle to the first one.  The frames need not correspond, so
one-forms are multiplied with matrices, and the reference connections differ by a one-form.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap F' F j U B b`: maps of bundles with
  the matrices `B` and the difference `b` of the connections.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isBundleMap`: every isomorphism of bundles
  is such a map.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.isSmoothAt_form`: smooth one-forms are
  carried to smooth ones.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.gaugeTransform_eq`: gauge transforms
  correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.stretch`: other metrics.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.symm`: inverses.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

theorem formMap_apply_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : Matrix (Fin n) (Fin n) ℝ) (U : V ≃ₗᵢ[ℝ] V) (a : PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    formMap B (U : V →L[ℝ] V) a i = U (∑ l, B i l • a l) := by
  rw [formMap_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul U _ _).symm

/-- Automorphisms of the quaternions keep real parts. -/
theorem re_apply_of_map_mul {U : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ p q, U (p * q) = U p * U q) (p : ℍ[ℝ]) :
    (U p).re = p.re := by
  have h1 : U 1 = 1 := (mul_eq_left₀ (show U 1 ≠ 0 by simp)).1 (by rw [← hU, mul_one])
  have h2 : ⟪U p, U 1⟫ = ⟪p, 1⟫ := U.inner_map_map p 1
  rw [h1, Quaternion.inner_def, Quaternion.inner_def] at h2
  simpa using h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : N}

/-- The isomorphisms `U x` of the fibres over `x` and `j x` are a map of bundles over the partial
diffeomorphism `j`.  The frames correspond with the matrices `B` and the connections up to the
one-form `b`. -/
structure IsBundleMap (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph N M) (U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : N → Matrix (Fin n) (Fin n) ℝ)
    (b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop where
  contMDiffOn : ContMDiffOn I' I ∞ j j.source
  contMDiffOn_symm : ContMDiffOn I I' ∞ j.symm j.target
  mfderiv_frame {x : N} (i : Fin n) : x ∈ j.source →
    mfderiv I' I j x (T'.frame i x) = ∑ l, B x i l • T.frame l (j x)
  map_mul (x : N) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCovered : F'.IsCovered F.toMetricBundle j U
  re_eq_zero (x : N) (i : Fin n) : (b x i).re = 0
  deriv_comp {x : N} {φ : M → ℍ[ℝ]} (i : Fin n) : x ∈ j.source → F.IsDiffAt φ (j x) →
    F'.deriv i (fun y => (U y).symm (φ (j y))) x =
      (U x).symm (∑ l, B x i l • F.deriv l φ (j x)) - ⁅b x i, (U x).symm (φ (j x))⁆

section Covered

/-- Sections in the gauges. -/
private theorem readMap_read (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph N M) (U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (φ : M → ℍ[ℝ]) (k : T.Index)
    (l : T'.Index) (y : N) :
    F'.readMap F.toMetricBundle j U k l y (F'.read l (fun y => (U y).symm (φ (j y))) y) =
      F.read k φ (j y) := by
  simp [MetricBundle.readMap, MetricBundle.read]

private theorem read_eq (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph N M) (U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (φ : M → ℍ[ℝ]) (k : T.Index)
    (l : T'.Index) (y : N) : F'.read l (fun y => (U y).symm (φ (j y))) y =
      (F'.readMap F.toMetricBundle j U k l y).inverse (F.read k φ (j y)) := by
  rw [MetricBundle.readMap, ContinuousLinearMap.inverse_equiv]
  simp [MetricBundle.read]

variable (hj : ContMDiffOn I' I ∞ j j.source) (hU : F'.IsCovered F.toMetricBundle j U)
  (hx : x ∈ j.source)
include hU hx

/-- The inverse of an isomorphism in the gauges. -/
private theorem contMDiffAt_inverse {k : T.Index} {l : T'.Index} (hk : j x ∈ T.source k)
    (hl : x ∈ T'.source l) : ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun y => (F'.readMap F.toMetricBundle j U k l y).inverse) x := by
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j U k l x) := contDiffAt_map_inverse _
  exact h1.comp_contMDiffAt (hU k l x hx hk hl)

include hj

/-- Smooth sections are carried to smooth sections. -/
private theorem isSmoothAt_comp {φ : M → ℍ[ℝ]} (hφ : F.IsSmoothAt φ (j x)) :
    F'.IsSmoothAt (fun y => (U y).symm (φ (j y))) x :=
  ((contMDiffAt_inverse hU hx (T.mem_source_index _) (T'.mem_source_index x)).clm_apply
    (hφ.comp x (hj.contMDiffAt (j.open_source.mem_nhds hx)))).congr_of_eventuallyEq
      (.of_forall fun y => read_eq F' F j U φ _ _ y)

private theorem isDiffAt_comp {φ : M → ℍ[ℝ]} (hφ : F.IsDiffAt φ (j x)) :
    F'.IsDiffAt (fun y => (U y).symm (φ (j y))) x :=
  (((contMDiffAt_inverse hU hx (T.mem_source_index _)
    (T'.mem_source_index x)).mdifferentiableAt (by simp)).clm_apply (MDifferentiableAt.comp x hφ
      ((hj.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt
        (by simp)))).congr_of_eventuallyEq (.of_forall fun y => read_eq F' F j U φ _ _ y)

/-- The difference of the connections at a point. -/
private theorem exists_shift (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)) :
    ∃ c : PiLp 2 fun _ : Fin n => ℍ[ℝ], (∀ i, (c i).re = 0) ∧ ∀ φ : M → ℍ[ℝ], ∀ i,
      F.IsDiffAt φ (j x) → F'.deriv i (fun y => (U y).symm (φ (j y))) x =
        (U x).symm (∑ l, B i l • F.deriv l φ (j x)) - ⁅c i, (U x).symm (φ (j x))⁆ := by
  set k := T.index (j x)
  set l := T'.index x
  have hk : j x ∈ T.source k := T.mem_source_index _
  have hl : x ∈ T'.source l := T'.mem_source_index x
  set τ := F'.readMap F.toMetricBundle j U k l with hτ
  have hτd : MDifferentiableAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) τ x :=
    (hU k l x hx hk hl).mdifferentiableAt (by simp)
  have hτmul (y : N) (p q : ℍ[ℝ]) : τ y (p * q) = τ y p * τ y q := by
    have h1 (p q : ℍ[ℝ]) :
        (F'.turn l y).symm (p * q) = (F'.turn l y).symm p * (F'.turn l y).symm q :=
      (F'.turn l y).injective (by simp [F'.turn_mul])
    simp only [hτ, MetricBundle.readMap, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_trans, Function.comp_apply, h1, hmul,
      F.turn_mul]
  -- the differences in the gauges
  let τ' (i : Fin n) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := frameDeriv T'.frame i τ x
  have hτ' (i : Fin n) (p q : ℍ[ℝ]) : τ' i (p * q) = τ' i p * τ x q + τ x p * τ' i q := by
    have h1 (p : ℍ[ℝ]) := (hτd.clm_apply (mdifferentiableAt_const (c := p)))
    have h2 := frameDeriv_fun_bilin T'.frame i (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (h1 p) (h1 q)
    simp only [frameDeriv_fun_apply_const T'.frame i hτd, ContinuousLinearMap.mul_apply',
      ← hτmul] at h2
    exact h2
  set W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U x).trans (F.turn k (j x)) with hW
  have hWmul (p q : ℍ[ℝ]) : W (p * q) = W p * W q := by
    simp only [hW, LinearIsometryEquiv.coe_trans, Function.comp_apply, hmul, F.turn_mul]
  have hτW (p : ℍ[ℝ]) : τ x (F'.turn l x p) = W p := by
    simp [hτ, MetricBundle.readMap, hW]
  let D (i : Fin n) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
    (F'.turn l x).symm.toLinearEquiv.toLinearMap ∘ₗ F'.form l i x ∘ₗ
        (F'.turn l x).toLinearEquiv.toLinearMap -
      W.symm.toLinearEquiv.toLinearMap ∘ₗ ((τ' i).toLinearMap ∘ₗ
        (F'.turn l x).toLinearEquiv.toLinearMap +
          (∑ m, B i m • F.form k m (j x)) ∘ₗ W.toLinearEquiv.toLinearMap)
  have hWD (i : Fin n) (p : ℍ[ℝ]) : W (D i p) = τ x (F'.form l i x (F'.turn l x p)) -
      (τ' i (F'.turn l x p) + ∑ m, B i m • F.form k m (j x) (W p)) := by
    have h1 : D i p = (F'.turn l x).symm (F'.form l i x (F'.turn l x p)) -
        W.symm (τ' i (F'.turn l x p) + (∑ m, B i m • F.form k m (j x)) (W p)) := rfl
    rw [h1, map_sub, LinearIsometryEquiv.apply_symm_apply, ← hτW,
      LinearIsometryEquiv.apply_symm_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hD (i : Fin n) (p q : ℍ[ℝ]) : D i (p * q) = D i p * q + p * D i q := by
    refine W.injective ?_
    rw [map_add, hWmul, hWmul, hWD, hWD, hWD, F'.turn_mul, F'.form_mul, map_add, hτmul, hτmul, hτ',
      hτW, hτW, hWmul]
    simp only [F.form_mul, smul_add, Finset.sum_add_distrib, sub_mul, mul_sub, add_mul, mul_add,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    abel
  refine ⟨WithLp.toLp 2 fun i => -innerPart (D i), fun i => neg_zero, fun φ i hφ => ?_⟩
  have h1 : (U x).symm (∑ m, B i m • F.deriv m φ (j x)) -
      ⁅-innerPart (D i), (U x).symm (φ (j x))⁆ =
        (U x).symm (∑ m, B i m • F.deriv m φ (j x)) + D i ((U x).symm (φ (j x))) := by
    rw [eq_lie_innerPart (hD i), Ring.lie_def, Ring.lie_def]
    noncomm_ring
  refine Eq.trans ?_ h1.symm
  set ψ : N → ℍ[ℝ] := fun y => (U y).symm (φ (j y)) with hψ
  have hψd : F'.IsDiffAt ψ x := isDiffAt_comp hj hU hx hφ
  have h2 := frameDeriv_fun_apply T'.frame i hτd ((MetricBundle.isDiffAt_iff hl).1 hψd)
  have h3 : frameDeriv T'.frame i (fun y => τ y (F'.read l ψ y)) x =
      ∑ m, B i m • frameDeriv T.frame m (F.read k φ) (j x) := by
    have h4 : (fun y => τ y (F'.read l ψ y)) = F.read k φ ∘ j :=
      funext fun y => readMap_read F' F j U φ k l y
    have h5 := mfderiv_comp x ((MetricBundle.isDiffAt_iff hk).1 hφ)
      ((hj.contMDiffAt (j.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    rw [h4]
    refine (congrArg (fun L : TangentSpace I' x →L[ℝ] ℍ[ℝ] => L (T'.frame i x)) h5).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read k φ) (j x)) (hB i)).trans ?_
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun m _ => map_smul _ _ _)
  refine W.injective ?_
  have h6 : W (ψ x) = F.read k φ (j x) := by
    simp [hW, hψ, MetricBundle.read]
  have h7 : W ((U x).symm (∑ m, B i m • F.deriv m φ (j x))) =
      ∑ m, B i m • (frameDeriv T.frame m (F.read k φ) (j x) +
        F.form k m (j x) (F.read k φ (j x))) := by
    simp only [hW, LinearIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, map_sum, map_smul, MetricBundle.turn_deriv hk hφ]
  rw [map_add, ← hτW, MetricBundle.turn_deriv hl hψd, map_add, h7, hWD, h6]
  simp only [smul_add, Finset.sum_add_distrib, ← h3, h2]
  simp only [τ', MetricBundle.read]
  abel

end Covered

/-- **Isomorphisms of bundles** are maps of bundles. -/
theorem exists_isBundleMap (hj : T'.IsPositive T j) (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F'.IsCovered F.toMetricBundle j U) : ∃ B b, IsBundleMap F' F j U B b := by
  have h (x : N) : ∃ (B : Matrix (Fin n) (Fin n) ℝ) (b : PiLp 2 fun _ : Fin n => ℍ[ℝ]),
      (∀ i, (b i).re = 0) ∧ (x ∈ j.source →
        (∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B i l • T.frame l (j x)) ∧
        ∀ φ : M → ℍ[ℝ], ∀ i, F.IsDiffAt φ (j x) → F'.deriv i (fun y => (U y).symm (φ (j y))) x =
          (U x).symm (∑ l, B i l • F.deriv l φ (j x)) - ⁅b i, (U x).symm (φ (j x))⁆) := by
    by_cases hx : x ∈ j.source
    · obtain ⟨B, -, hB⟩ := hj.exists_matrix x hx
      obtain ⟨b, hb, hb'⟩ := exists_shift hj.contMDiffOn hU hx hmul hB
      exact ⟨B, b, hb, fun _ => ⟨hB, hb'⟩⟩
    · exact ⟨1, 0, fun _ => rfl, fun h => absurd h hx⟩
  choose B b hb h using h
  exact ⟨B, b, hj.contMDiffOn, hj.contMDiffOn_symm, fun i hx => (h _ hx).1 i, hmul, hU, hb,
    fun i hx => (h _ hx).2 _ i⟩

/-- The imaginary quaternion of a derivation of the quaternions, as a linear map. -/
private def innerPartMap : (ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] where
  toFun := innerPart
  map_add' _ _ := Quaternion.ext _ _ (add_zero 0).symm (add_div _ _ _) (add_div _ _ _)
    (add_div _ _ _)
  map_smul' _ _ := Quaternion.ext _ _ (mul_zero _).symm (mul_div_assoc _ _ _) (mul_div_assoc _ _ _)
    (mul_div_assoc _ _ _)

/-- Sums of imaginary quaternions are imaginary. -/
theorem re_sum_eq_zero {f : Fin n → ℍ[ℝ]} (hf : ∀ i, (f i).re = 0) : (∑ i, f i).re = 0 :=
  (map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) f Finset.univ).trans
    (Finset.sum_eq_zero fun i _ => hf i)

namespace IsBundleMap

variable {B : N → Matrix (Fin n) (Fin n) ℝ} {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : IsBundleMap F' F j U B b)
include h

theorem contMDiffAt (hx : x ∈ j.source) : ContMDiffAt I' I ∞ j x :=
  h.contMDiffOn.contMDiffAt (j.open_source.mem_nhds hx)

/-- Smooth sections are carried to smooth sections. -/
theorem isSmoothAt_comp {φ : M → ℍ[ℝ]} (hx : x ∈ j.source) (hφ : F.IsSmoothAt φ (j x)) :
    F'.IsSmoothAt (fun y => (U y).symm (φ (j y))) x :=
  QuaternionBundle.isSmoothAt_comp h.contMDiffOn h.isCovered hx hφ

/-- **Smooth one-forms are carried to smooth one-forms.** -/
theorem isSmoothAt_form [CompleteSpace E] [CompleteSpace E'] {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hx : x ∈ j.source) (ha : F.forms.IsSmoothAt a (j x)) :
    F'.forms.IsSmoothAt (fun y => formMap (B y) (U y).symm (a (j y))) x := by
  set k := T.index (j x)
  set l := T'.index x
  have hk : j x ∈ T.source k := T.mem_source_index _
  have hl : x ∈ T'.source l := T'.mem_source_index x
  have h1 : j.target ∩ j.symm ⁻¹' T'.source l ∩ T.source k ∈ 𝓝 (j x) :=
    ((j.isOpen_inter_preimage_symm (T'.isOpen_source l)).inter (T.isOpen_source k)).mem_nhds
      ⟨⟨j.map_source hx, by rwa [mem_preimage, j.left_inv hx]⟩, hk⟩
  have h2 (i p : Fin n) : ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (fun y => T'.pushMatrix T j k l (j y) i p) x :=
    ((MetricFrame.contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k l i p).contMDiffAt
      h1).comp x (h.contMDiffAt hx)
  have h3 (p : Fin n) : ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y =>
      (F'.readMap F.toMetricBundle j U k l y).inverse (F.forms.read k a (j y) p)) x :=
    (contMDiffAt_inverse h.isCovered hx hk hl).clm_apply
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) p : _ →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp x
        (ha.comp x (h.contMDiffAt hx)))
  refine ((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2
    fun i => contMDiffAt_finsetSum fun p (_ : p ∈ Finset.univ) =>
      (h2 i p).smul (h3 p))).congr_of_eventuallyEq ?_
  filter_upwards [j.open_source.mem_nhds hx, (h.contMDiffAt hx).continuousAt.preimage_mem_nhds
    ((T.isOpen_source k).mem_nhds hk)] with y hy hyk
  refine PiLp.ext fun i => ?_
  set w : Fin n → ℍ[ℝ] := fun m => F'.turn l y ((U y).symm (a (j y) m)) with hw
  have h4 (p : Fin n) : (F'.readMap F.toMetricBundle j U k l y).inverse
      (F.forms.read k a (j y) p) = ∑ m, T.turn k (j y) p m • w m := by
    rw [MetricBundle.readMap, ContinuousLinearMap.inverse_equiv, MetricBundle.read,
      MetricBundle.forms_turn_apply]
    simp [hw]
  have h5 : F'.forms.read l (fun y => formMap (B y) (U y).symm (a (j y))) y i =
      ∑ q, T'.turn l y i q • ∑ m, B y q m • w m := by
    rw [MetricBundle.read, MetricBundle.forms_turn_apply]
    simp [hw, formMap_apply]
  have h6 : T'.pushMatrix T j k l (j y) = T'.turn l y * B y * (T.turn k (j y))ᵀ := by
    have h7 := MetricFrame.pushMatrix_eq l hyk fun i =>
      (push_apply (T'.frame i) hy).trans (h.mfderiv_frame i hy)
    rwa [j.left_inv hy] at h7
  refine h5.trans (Eq.symm ?_)
  show ∑ p, T'.pushMatrix T j k l (j y) i p • (F'.readMap F.toMetricBundle j U k l y).inverse
    (F.forms.read k a (j y) p) = _
  simp only [h4, h6, ← sum_mul_smul]
  rw [Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k _), mul_one]

/-- **The difference of the connections is smooth.** -/
theorem isSmoothAt_shift [CompleteSpace E] [CompleteSpace E'] (hx : x ∈ j.source) :
    F'.forms.IsSmoothAt b x := by
  set k := T.index (j x)
  set l := T'.index x
  have hk : j x ∈ T.source k := T.mem_source_index _
  have hl : x ∈ T'.source l := T'.mem_source_index x
  have hj := (h.contMDiffAt hx).continuousAt
  -- the sections of a gauge
  let ψ (c : ℍ[ℝ]) (y : N) : ℍ[ℝ] := (F'.turn l y).symm c
  let φ (c : ℍ[ℝ]) (z : M) : ℍ[ℝ] := U (j.symm z) (ψ c (j.symm z))
  have hψ (c : ℍ[ℝ]) : F'.IsSmoothAt (ψ c) x :=
    (MetricBundle.isSmoothAt_iff hl).2 ((contMDiffAt_const (c := c)).congr_of_eventuallyEq
      (.of_forall fun y => (F'.turn l y).apply_symm_apply c))
  have hφ (c : ℍ[ℝ]) : F.IsSmoothAt (φ c) (j x) := by
    refine (MetricBundle.isSmoothAt_iff hk).2 ((((h.isCovered k l x hx hk hl).clm_apply
      (contMDiffAt_const (c := c))).comp_of_eq (h.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds (j.map_source hx))) (j.left_inv hx)).congr_of_eventuallyEq ?_)
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with z hz
    simp [MetricBundle.read, MetricBundle.readMap, φ, ψ, j.right_inv hz]
  have hψφ (c : ℍ[ℝ]) {y : N} (hy : y ∈ j.source) :
      ψ c =ᶠ[𝓝 y] fun y => (U y).symm (φ c (j y)) := by
    filter_upwards [j.open_source.mem_nhds hy] with z hz
    simp [φ, j.left_inv hz]
  have h1 (c : ℍ[ℝ]) := (h.isSmoothAt_form hx (hφ c).gradient).add
    ((hψ c).gradient.smul (contMDiffAt_const (c := (-1 : ℝ))))
  let β (a : Fin n) (y : N) : ℍ[ℝ] := F'.forms.read l b y a
  have hβ0 (a : Fin n) (y : N) : (β a y).re = 0 :=
    re_sum_eq_zero fun i => by simp [h.re_eq_zero]
  -- the commutators with the difference
  let D (a : Fin n) (y : N) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) (β a y)
  have hD (a : Fin n) (y : N) (c : ℍ[ℝ]) : D a y c = ⁅β a y, c⁆ := by
    simp [D, Ring.lie_def]
  have h2 (a : Fin n) : ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ (D a) x := by
    refine contMDiffAt_clm_of_apply fun c => ?_
    refine ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) a : _ →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp x
      (h1 c)).congr_of_eventuallyEq ?_
    filter_upwards [j.open_source.mem_nhds hx, hj.eventually (hφ c).eventually_isDiffAt]
      with y hy hyd
    have h3 (i : Fin n) : formMap (B y) (U y).symm (F.gradient (φ c) (j y)) i +
        (-1 : ℝ) • F'.deriv i (ψ c) y = ⁅b y i, ψ c y⁆ := by
      rw [MetricBundle.deriv_congr_of_eventuallyEq (hψφ c hy), h.deriv_comp i hy hyd,
        ← (hψφ c hy).eq_of_nhds, formMap_apply_eq]
      simp only [MetricBundle.gradient_apply, neg_smul, one_smul]
      abel
    rw [hD]
    have h4 : ⁅β a y, c⁆ = ∑ i, T'.turn l y a i • F'.turn l y ⁅b y i, ψ c y⁆ := by
      simp only [turn_lie, ψ, LinearIsometryEquiv.apply_symm_apply]
      rw [show β a y = ∑ i, T'.turn l y a i • F'.turn l y (b y i) from rfl]
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
        smul_sub, Finset.sum_sub_distrib]
    rw [h4]
    exact Finset.sum_congr rfl fun i _ => congrArg (T'.turn l y a i • F'.turn l y ·) (h3 i).symm
  let L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] := innerPartMap ∘ₗ ContinuousLinearMap.coeLM ℝ
  have h5 (a : Fin n) (y : N) : β a y = L (D a y) := by
    refine sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun c => ?_)
    · rw [Quaternion.re_sub, hβ0]
      exact sub_zero _
    · have h6 := eq_lie_innerPart (D := (D a y : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])) (fun p q => by
        simp only [ContinuousLinearMap.coe_coe, hD, Ring.lie_def]
        noncomm_ring) c
      rw [ContinuousLinearMap.coe_coe, hD] at h6
      rw [Ring.lie_def] at h6 ⊢
      rw [sub_mul, mul_sub, sub_sub_sub_comm, h6]
      exact sub_self _
  have h6 (a : Fin n) : ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ]) ∞ (β a) x := by
    rw [funext (h5 a)]
    exact L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x (h2 a)
  exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x (contMDiffAt_pi_space.2 h6)

/-- The matrices of an isometry are rotations. -/
theorem mem_specialOrthogonalGroup (hj : T'.IsIsometry T j) (hx : x ∈ j.source) :
    B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨R, hR, hR'⟩ := hj.exists_turn x hx
  rwa [T.eq_of_sum_smul_frame_eq fun i => (h.mfderiv_frame i hx).symm.trans (hR' i)]

/-- **Gauge transforms correspond.** -/
theorem gaugeTransform_eq {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} (hx : x ∈ j.source)
    (hu : F.IsDiffAt u (j x)) (h0 : u (j x) ≠ 0) :
    F'.gaugeTransform (fun y => (U y).symm (u (j y)))
        (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      formMap (B x) (U x).symm (F.gaugeTransform u A (j x)) + b x := by
  ext i : 1
  have hmul (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  have h1 : (U x).symm (u (j x)) ≠ 0 := by simpa using h0
  have h2 : (U x).symm 1 = 1 :=
    (mul_eq_left₀ (show (U x).symm 1 ≠ 0 by simp)).1 (by rw [← hmul, mul_one])
  have h3 : (U x).symm (u (j x))⁻¹ = ((U x).symm (u (j x)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← hmul, inv_mul_cancel₀ h0, h2])
  have h4 : ∑ l, B x i l • F.gaugeTransform u A (j x) l =
      (u (j x))⁻¹ * (∑ l, B x i l • A (j x) l) * u (j x) +
        (u (j x))⁻¹ * ∑ l, B x i l • F.deriv l u (j x) := by
    simp only [gaugeTransform_apply, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [gaugeTransform_apply, PiLp.add_apply, PiLp.add_apply, h.deriv_comp i hx hu, formMap_apply_eq,
    formMap_apply_eq, h4, map_add, hmul, hmul, hmul, h3, Ring.lie_def, mul_add, mul_sub, mul_sub,
    inv_mul_cancel_left₀ h1, add_mul]
  noncomm_ring

/-- **Other metrics** on the two manifolds. -/
theorem stretch (G' : T'.Stretch) (G : T.Stretch) {R : N → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x ∈ j.source, G'.toFun x * B x = R x * G.toFun (j x)) :
    IsBundleMap (F'.stretch G') (F.stretch G) j U R (G'.components b) where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame {x} i hx := by
    show mfderiv I' I j x (∑ l, G'.toFun x i l • T'.frame l x) =
      ∑ l, R x i l • ∑ m, G.toFun (j x) l m • T.frame m (j x)
    rw [← sum_mul_smul, ← hR x hx, sum_mul_smul, map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul (mfderiv I' I j x) _ _).trans
      (congrArg (_ • ·) (h.mfderiv_frame l hx))
  map_mul := h.map_mul
  isCovered := h.isCovered
  re_eq_zero x i := re_sum_eq_zero fun l => by simp [h.re_eq_zero]
  deriv_comp {x φ} i hx hφ := by
    have h1 : (F'.stretch G').deriv i (fun y => (U y).symm (φ (j y))) x =
        ∑ l, G'.toFun x i l • F'.deriv l (fun y => (U y).symm (φ (j y))) x :=
      F'.toMetricBundle.deriv_stretch G' i _ x
    have h2 (l : Fin n) : (F.stretch G).deriv l φ (j x) =
        ∑ m, G.toFun (j x) l m • F.deriv m φ (j x) := F.toMetricBundle.deriv_stretch G l φ (j x)
    have h3 : ⁅G'.components b x i, (U x).symm (φ (j x))⁆ =
        ∑ l, G'.toFun x i l • ⁅b x l, (U x).symm (φ (j x))⁆ := by
      simp only [G'.components_apply, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    rw [h1, h3]
    simp only [h.deriv_comp _ hx hφ, h2, ← sum_mul_smul, ← hR x hx, smul_sub,
      Finset.sum_sub_distrib]
    rw [sum_mul_smul, map_sum]
    simp only [map_smul]

/-- The matrices have a positive determinant if the orientations agree. -/
theorem det_pos (hj : T'.IsPositive T j) (hx : x ∈ j.source) : 0 < (B x).det := by
  obtain ⟨B', hB', h1⟩ := hj.exists_matrix x hx
  rwa [T.eq_of_sum_smul_frame_eq fun i => (h.mfderiv_frame i hx).symm.trans (h1 i)]

private theorem mfderiv_symm_frame (hj : T'.IsPositive T j) (hx : x ∈ j.source) (i : Fin n) :
    mfderiv I I' j.symm (j x) (T.frame i (j x)) = ∑ l, (B x)⁻¹ i l • T'.frame l x := by
  have h1 : j.symm ∘ j =ᶠ[𝓝 x] id := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    exact j.left_inv hy
  have h2 := mfderiv_comp x ((h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds
    (j.map_source hx))).mdifferentiableAt (by simp)) ((h.contMDiffAt hx).mdifferentiableAt
      (by simp))
  rw [h1.mfderiv_eq, mfderiv_id] at h2
  have h3 (m : Fin n) : mfderiv I I' j.symm (j x) (mfderiv I' I j x (T'.frame m x)) =
      T'.frame m x :=
    (congrArg (fun L : TangentSpace I' x →L[ℝ] TangentSpace I' x => L (T'.frame m x)) h2).symm
  have h4 : T.frame i (j x) = ∑ m, (B x)⁻¹ i m • mfderiv I' I j x (T'.frame m x) := by
    simp only [h.mfderiv_frame _ hx]
    rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ (h.det_pos hj hx).ne'.isUnit]
    simp [Matrix.one_apply]
  rw [h4, map_sum]
  exact Finset.sum_congr rfl fun m _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h3 m))

/-- **The inverse of a map of bundles.** -/
theorem symm (hj : T'.IsPositive T j) : IsBundleMap F F' j.symm (fun y => (U (j.symm y)).symm)
    (fun y => (B (j.symm y))⁻¹)
    fun y => -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y)) where
  contMDiffOn := h.contMDiffOn_symm
  contMDiffOn_symm := by simpa using h.contMDiffOn
  mfderiv_frame {y} i hy := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    rw [h.mfderiv_symm_frame hj hx, j.left_inv hx]
  map_mul y p q := (U (j.symm y)).injective (by simp [h.map_mul])
  isCovered := MetricBundle.IsCovered.symm h.isCovered h.contMDiffOn_symm
  re_eq_zero y i := by
    rw [PiLp.neg_apply, Quaternion.re_neg, formMap_apply_eq, re_apply_of_map_mul (h.map_mul _),
      re_sum_eq_zero fun l => by simp [h.re_eq_zero], neg_zero]
  deriv_comp {y φ} i hy hφ := by
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
    set ψ : M → ℍ[ℝ] := fun z => U (j.symm z) (φ (j.symm z))
    have hψ : F.IsDiffAt ψ (j x) := isDiffAt_comp (F' := F) (F := F')
      (U := fun y => (U (j.symm y)).symm) h.contMDiffOn_symm
        (MetricBundle.IsCovered.symm h.isCovered h.contMDiffOn_symm) hy hφ
    have h1 : (fun y => (U y).symm (ψ (j y))) =ᶠ[𝓝 x] φ := by
      filter_upwards [j.open_source.mem_nhds hx] with z hz
      simp [ψ, j.left_inv hz]
    have hlie (p q : ℍ[ℝ]) : U x ⁅p, q⁆ = ⁅U x p, U x q⁆ := by
      rw [Ring.lie_def, Ring.lie_def, map_sub, h.map_mul, h.map_mul]
    have h2 (l : Fin n) : ∑ m, B x l m • F.deriv m ψ (j x) =
        U x (F'.deriv l φ x) + ⁅U x (b x l), U x (φ x)⁆ := by
      have h3 := h.deriv_comp l hx hψ
      rw [MetricBundle.deriv_congr_of_eventuallyEq h1, h1.eq_of_nhds] at h3
      rw [h3, map_sub, LinearIsometryEquiv.apply_symm_apply, hlie, sub_add_cancel]
    have h3 : F.deriv i ψ (j x) = ∑ l, (B x)⁻¹ i l • ∑ m, B x l m • F.deriv m ψ (j x) := by
      rw [← sum_mul_smul, Matrix.nonsing_inv_mul _ (h.det_pos hj hx).ne'.isUnit]
      simp [Matrix.one_apply]
    show F.deriv i ψ (j x) = U (j.symm (j x)) (∑ l, (B (j.symm (j x)))⁻¹ i l •
      F'.deriv l φ (j.symm (j x))) - ⁅(-formMap (B (j.symm (j x)))⁻¹
        (U (j.symm (j x)) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm (j x)))) i,
          U (j.symm (j x)) (φ (j.symm (j x)))⁆
    rw [j.left_inv hx, h3]
    simp only [h2, smul_add, Finset.sum_add_distrib, map_sum, map_smul, PiLp.neg_apply,
      formMap_apply_eq, Ring.lie_def, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    abel

omit h in
/-- One-forms and connections along the frames of other metrics. -/
theorem components_eq {G' : T'.Stretch} {G : T.Stretch} {R : N → Matrix (Fin n) (Fin n) ℝ}
    (hR : G'.toFun x * B x = R x * G.toFun (j x)) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    G'.components (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      formMap (R x) (U x).symm (G.components A (j x)) + G'.components b x := by
  ext i : 1
  have h1 : ∑ l, R x i l • ∑ m, G.toFun (j x) l m • A (j x) m =
      ∑ l, G'.toFun x i l • ∑ m, B x l m • A (j x) m := by
    rw [← sum_mul_smul, ← hR, sum_mul_smul]
  simp only [PiLp.add_apply, formMap_apply_eq, MetricFrame.Stretch.components_apply, smul_add,
    Finset.sum_add_distrib, h1, map_sum, map_smul]

end IsBundleMap

end QuaternionBundle

end FurtherProofs.InstantonKnot
