/-
The only solution off a tube is carried along isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCore
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OnlySolution
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Pairing

/-!
# The only solution off a tube is carried along isometries

Let an isomorphism of two bundles of quaternion algebras over closed four-manifolds be given over an
isometry, which carries a flat tube with its gauges to another one.  It carries connections to
connections, and the equation with the term of the parallel circles, the charge and the gauge
transformations correspond.  So the second equation has only one solution off the tube if the first
one has.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.IsOnlySolution.exists_of_isIsometry`
-/

open scoped Manifold ContDiff Quaternion Topology Laplacian
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle (IsBundleMap)

/-- Isomorphisms of the quaternions preserve real parts. -/
private theorem re_apply {W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hW : ∀ p q, W (p * q) = W p * W q) (p : ℍ[ℝ]) :
    (W p).re = p.re := by
  have h1 : W 1 = 1 := (mul_eq_left₀ (show W 1 ≠ 0 by simp)).1 (by rw [← hW, mul_one])
  have h2 := W.inner_map_map p 1
  rw [h1, Quaternion.inner_def, Quaternion.inner_def] at h2
  simpa using h2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4} {F' : QuaternionBundle T'}
  {ψ : M' ≃ₜ M} {V : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {S : M' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : M' → FormSpace} {A : M → FormSpace}

/-- A connection on `M` as one on `M'`. -/
private def carried (ψ : M' ≃ₜ M) (V : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (S : M' → Matrix (Fin 4) (Fin 4) ℝ)
    (b : M' → FormSpace) (A : M → FormSpace) (x : M') : FormSpace :=
  formMap (S x) (V x).symm (A (ψ x)) + b x

section Map

variable (h : IsBundleMap F' F ψ.toOpenPartialHomeomorph V S b)
include h

private theorem symm_mul (x : M') (p q : ℍ[ℝ]) : (V x).symm (p * q) = (V x).symm p * (V x).symm q :=
  (V x).injective (by simp [h.map_mul])

private theorem isConnection_carried [CompleteSpace E] [CompleteSpace E'] (hA : F.IsConnection A) :
    F'.IsConnection (carried ψ V S b A) := by
  refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
  · exact (h.isSmoothAt_form (mem_univ x) (hA.1.isSmoothAt (ψ x))).add
      (h.isSmoothAt_shift (mem_univ x))
  · have h1 : (∑ l, S x i l • A (ψ x) l).re = 0 := by
      simp [Fin.sum_univ_four, hA.2]
    rw [carried, PiLp.add_apply, Quaternion.re_add, h.re_eq_zero, formMap_apply_eq,
      re_apply (symm_mul h x), h1, add_zero]

private theorem mem_gaugeGroup_carried {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    (fun x => (V x).symm (u (ψ x))) ∈ F'.gaugeGroup :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_comp (mem_univ x) (hu.1.isSmoothAt _),
    fun x => by simp [hu.2]⟩

private theorem gaugeTransform_carried {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    F'.gaugeTransform (fun x => (V x).symm (u (ψ x))) (carried ψ V S b A) =
      carried ψ V S b (F.gaugeTransform u A) :=
  funext fun x => h.gaugeTransform_eq (mem_univ x) (hu.1.isDiffAt _)
    (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _)

private theorem defect_carried (A : M → FormSpace) {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) (x : M') :
    F'.defect (carried ψ V S b A) (carried ψ V S b 0) (fun x => (V x).symm (f (ψ x))) x =
      formMap (S x) (V x).symm (F.defect A 0 f (ψ x)) := by
  ext i : 1
  have h1 : F'.deriv i (fun x => (V x).symm (f (ψ x))) x =
      (V x).symm (∑ l, S x i l • F.deriv l f (ψ x)) - ⁅b x i, (V x).symm (f (ψ x))⁆ :=
    h.deriv_comp i (mem_univ x) (hf.isDiffAt (ψ x))
  have h2 : ∑ l, S x i l • F.defect A 0 f (ψ x) l = ∑ l, S x i l • F.deriv l f (ψ x) +
      (∑ l, S x i l • A (ψ x) l) * f (ψ x) := by
    simp [QuaternionBundle.defect_apply, Finset.sum_add_distrib, Finset.sum_mul]
  have h3 : carried ψ V S b A x i = (V x).symm (∑ l, S x i l • A (ψ x) l) + b x i :=
    congrArg (· + b x i) (formMap_apply_eq _ _ _ _)
  have h4 : carried ψ V S b 0 x i = b x i := by simp [carried]
  rw [QuaternionBundle.defect_apply, formMap_apply_eq, h1, h2, h3, h4, map_add, symm_mul h,
    Ring.lie_def]
  noncomm_ring

/-- The inverse is a map of bundles, too. -/
private theorem exists_symm (hψ : T'.IsPositive T ψ.toOpenPartialHomeomorph) :
    ∃ S' b', IsBundleMap F F' ψ.symm.toOpenPartialHomeomorph (fun y => (V (ψ.symm y)).symm) S' b' :=
  QuaternionBundle.exists_isBundleMap hψ.symm (fun y => symm_mul h (ψ.symm y))
    (h.isCovered.symm h.contMDiffOn_symm)

/-- Every one-form is carried from one, and connections are carried from connections. -/
private theorem exists_carried_eq [CompleteSpace E] [CompleteSpace E']
    (hψ : T'.IsPositive T ψ.toOpenPartialHomeomorph) (A' : M' → FormSpace) :
    ∃ A, carried ψ V S b A = A' ∧ (F'.IsConnection A' → F.IsConnection A) := by
  obtain ⟨S', b', h'⟩ := exists_symm h hψ
  have h1 (y : M) : S' y * S (ψ.symm y) = 1 := by
    refine T.eq_of_sum_smul_frame_eq (x := y) fun i => ?_
    have h2 (m : Fin 4) : (mfderiv I' I ψ (ψ.symm y) (T'.frame m (ψ.symm y)) : E) =
        ∑ l, S (ψ.symm y) m l • (T.frame l y : E) :=
      (h.mfderiv_frame m (mem_univ _)).trans (congrArg
        (fun z => (∑ l, S (ψ.symm y) m l • (T.frame l z : E) : E)) (ψ.apply_symm_apply y))
    have h3 : mfderiv I I (ψ ∘ ψ.symm) y = _ :=
      mfderiv_comp y ((h.contMDiffAt (mem_univ (ψ.symm y))).mdifferentiableAt (by simp))
        ((h'.contMDiffAt (mem_univ y)).mdifferentiableAt (by simp))
    rw [show ψ ∘ ψ.symm = id from funext ψ.apply_symm_apply, mfderiv_id] at h3
    have h5 : (mfderiv I' I ψ (ψ.symm y) (mfderiv I I' ψ.symm y (T.frame i y)) : E) =
        T.frame i y := (congrArg (fun L : E →L[ℝ] E => L (T.frame i y)) h3).symm
    have h6 : mfderiv I I' ψ.symm y (T.frame i y) = ∑ m, S' y i m • T'.frame m (ψ.symm y) :=
      h'.mfderiv_frame i (mem_univ y)
    rw [h6, map_sum] at h5
    have h7 : ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • T.frame l y = T.frame i y := by
      simp [Matrix.one_apply]
    rw [sum_mul_smul, h7]
    refine Eq.trans ?_ h5
    exact Finset.sum_congr rfl fun m _ => (congrArg (S' y i m • ·) (h2 m).symm).trans
      (map_smul (mfderiv I' I ψ (ψ.symm y)) _ _).symm
  refine ⟨fun y => formMap (S' y) (V (ψ.symm y)) (A' (ψ.symm y) - b (ψ.symm y)),
    funext fun x => ?_, fun hA' => ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩⟩
  · rw [carried, formMap_formMap, ψ.symm_apply_apply]
    have h2 : S x * S' (ψ x) = 1 := by
      have h3 := h1 (ψ x)
      rw [ψ.symm_apply_apply] at h3
      exact mul_eq_one_comm.1 h3
    have h3 : ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L (V x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) = .id ℝ _ := by
      ext p <;> simp
    rw [h2, h3, formMap_one_id]
    exact sub_add_cancel _ _
  · exact h'.isSmoothAt_form (a := fun x => A' x - b x) (mem_univ y)
      ((hA'.1.sub (MetricBundle.isSmooth_iff.2 fun x =>
        h.isSmoothAt_shift (mem_univ x))).isSmoothAt _)
  · have h2 : (∑ l, S' y i l • (A' (ψ.symm y) l - b (ψ.symm y) l)).re = 0 := by
      simp [Fin.sum_univ_four, hA'.2, h.re_eq_zero]
    rw [formMap_apply_eq]
    exact (re_apply (h.map_mul _) _).trans h2

end Map

/-- One-forms in two gauges in which the fibres correspond. -/
private theorem sum_smul_formMap {P P' B : Matrix (Fin 4) (Fin 4) ℝ} {W W' Z : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hP : P' * B = P) (hW : ∀ p, W (Z p) = W' p) (a : FormSpace) (i : Fin 4) :
    ∑ j, P' i j • W' (formMap B (Z.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a j) = ∑ l, P i l • W (a l) := by
  rw [← hP, sum_mul_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (P' i j • ·) ?_
  rw [formMap_apply_eq, ← hW, LinearIsometryEquiv.apply_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ => map_smul _ _ _

section Tube

variable {ℓ c ρ R : ℝ} {U : FlatTube T ℓ c (-1) ρ} {U' : FlatTube T' ℓ c (-1) ρ}
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The frames of the tubes correspond. -/
private theorem turn_mul (h : IsBundleMap F' F ψ.toOpenPartialHomeomorph V S b) (hℓ : 0 < ℓ)
    (hU : ∀ v ∈ tubeDomain (-1) ρ, ψ (U'.map v) = U.map v) (hv : v ∈ tubeDomain (-1) ρ) :
    T'.turn U'.gauge (U'.map v) * S (U'.map v) = T.turn U.gauge (ψ (U'.map v)) := by
  refine T.eq_of_sum_smul_frame_eq (x := ψ (U'.map v)) fun i => ?_
  have h1 : U.map =ᶠ[𝓝 v] ψ ∘ U'.map := by
    filter_upwards [(isOpen_tubeDomain (-1) ρ).mem_nhds hv] with w hw using (hU w hw).symm
  have h2 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I (ψ ∘ U'.map) v = _ :=
    mfderiv_comp v ((h.contMDiffAt (mem_univ (U'.map v))).mdifferentiableAt (by simp))
      ((U'.contMDiffAt_map hv).mdifferentiableAt (by simp))
  have h3 := U.mfderiv_map i hv
  rw [h1.mfderiv_eq, h2] at h3
  have h4 : (mfderiv I' I ψ (U'.map v) (c • T'.gauge U'.gauge i (U'.map v)) : E) =
      c • T.gauge U.gauge i (ψ (U'.map v)) :=
    (congrArg (mfderiv I' I ψ (U'.map v)) (U'.mfderiv_map i hv)).symm.trans
      (h3.trans (congrArg (fun y => (c • T.gauge U.gauge i y : E)) (hU v hv).symm))
  refine smul_right_injective (M := E) (U.scale_ne_zero hℓ hv) (Eq.trans ?_ h4)
  rw [map_smul]
  refine congrArg (c • ·) ?_
  rw [MetricFrame.gauge, map_sum, sum_mul_smul]
  exact Finset.sum_congr rfl fun j _ => (congrArg (_ • ·)
    (h.mfderiv_frame j (mem_univ _)).symm).trans (map_smul (mfderiv I' I ψ (U'.map v)) _ _).symm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M]

/-- Connections along the circles of the tubes correspond. -/
private theorem alongCurve_carried (h : IsBundleMap F' F ψ.toOpenPartialHomeomorph V S b)
    (hℓ : 0 < ℓ) (hU : ∀ v ∈ tubeDomain (-1) ρ, ψ (U'.map v) = U.map v)
    (hU' : ∀ x ∈ U'.core R, ∀ p, F.turn U.gauge (ψ x) (V x p) = F'.turn U'.gauge x p)
    (hR : R < ρ) (hv : ‖v.2‖ ≤ R) (A : M → FormSpace) :
    (F'.alongCurve U'.gauge (carried ψ V S b A) fun s => U'.map (v.1 + s, v.2)) =
      F.alongCurve U.gauge A fun s => U.map (v.1 + s, v.2) := by
  have hv' : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], hv.trans_lt hR⟩
  funext s
  set x := U'.map (v.1 + s, v.2)
  have hx : ψ x = U.map (v.1 + s, v.2) := hU _ hv'
  have hd (f : M → ℍ[ℝ]) (hf : F.IsSmooth f) :
      (F'.alongCurve U'.gauge (carried ψ V S b A) (fun s => U'.map (v.1 + s, v.2)) s -
        F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s) * F.read U.gauge f (ψ x) =
      F.read U.gauge f (ψ x) *
        (F'.alongCurve U'.gauge (carried ψ V S b 0) (fun s => U'.map (v.1 + s, v.2)) s -
        F.alongCurve U.gauge 0 (fun s => U.map (v.1 + s, v.2)) s) := by
    have h1 : F'.IsSmooth fun x => (V x).symm (f (ψ x)) :=
      MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_comp (mem_univ x) (hf.isSmoothAt _)
    have h2 (t : ℝ) : F'.read U'.gauge (fun x => (V x).symm (f (ψ x))) (U'.map (v.1 + t, v.2)) =
        F.read U.gauge f (U.map (v.1 + t, v.2)) := by
      rw [← hU _ (show (v.1 + t, v.2) ∈ _ from hv'), MetricBundle.read, MetricBundle.read,
        ← hU' (U'.map (v.1 + t, v.2)) ⟨(v.1 + t, v.2), hv, rfl⟩,
        LinearIsometryEquiv.apply_symm_apply]
    have h3 := U'.hasDerivAt_read hv' h1 (carried ψ V S b A) (carried ψ V S b 0) s
    rw [funext h2] at h3
    have h4 := h3.unique (U.hasDerivAt_read hv' hf A 0 s)
    have h5 : F'.forms.read U'.gauge (F'.defect (carried ψ V S b A) (carried ψ V S b 0)
        fun x => (V x).symm (f (ψ x))) x 0 = F.forms.read U.gauge (F.defect A 0 f) (ψ x) 0 := by
      rw [MetricBundle.read, defect_carried h A hf]
      exact sum_smul_formMap (turn_mul (v := (v.1 + s, v.2)) h hℓ hU hv')
        (hU' x ⟨(v.1 + s, v.2), hv, rfl⟩) _ 0
    rw [h5, hx, h2] at h4
    rw [hx, sub_mul, mul_sub]
    refine sub_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h4.symm))
    abel
  set α := F'.alongCurve U'.gauge (carried ψ V S b A) (fun s => U'.map (v.1 + s, v.2)) s -
    F.alongCurve U.gauge A (fun s => U.map (v.1 + s, v.2)) s
  set β := F'.alongCurve U'.gauge (carried ψ V S b 0) (fun s => U'.map (v.1 + s, v.2)) s -
    F.alongCurve U.gauge 0 (fun s => U.map (v.1 + s, v.2)) s with hβ
  have hq (q : ℍ[ℝ]) : α * q = q * β := by
    have hk : ψ x ∈ T.source U.gauge := hx ▸ U.map_mem (v := (v.1 + s, v.2)) hv'
    obtain ⟨f, hf, hfw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.toMetricBundle)
      (isClosed_singleton (x := ψ x)) (T.isOpen_source U.gauge) (singleton_subset_iff.2 hk)
        (w := fun y => (F.turn U.gauge y).symm q) fun y hy => (MetricBundle.isSmoothAt_iff hy).2
          ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
            (.of_forall fun z => (F.turn U.gauge z).apply_symm_apply q))
    have h1 := hd f hf
    rwa [MetricBundle.read, (hfw _ rfl).eq_of_nhds, LinearIsometryEquiv.apply_symm_apply] at h1
  have h1 : α = β := by simpa using hq 1
  have h2 : β.re = 0 := by
    rw [hβ, Quaternion.re_sub, (U'.isImaginaryPath_alongCurve hv'
      (isConnection_carried h F.isConnection_zero)).re,
      (U.isImaginaryPath_alongCurve hv' F.isConnection_zero).re, sub_zero]
  refine sub_eq_zero.1 (h1.trans (QuaternionBundle.eq_zero_of_forall_lie h2 fun q => ?_))
  rw [Ring.lie_def, ← h1, hq, h1, sub_self]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M] in
/-- Parts of the tubes correspond. -/
private theorem mem_image_iff (hU : ∀ v ∈ tubeDomain (-1) ρ, ψ (U'.map v) = U.map v)
    {Z : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hZ : ∀ v ∈ Z, ‖v.2‖ < ρ) (x : M') :
    ψ x ∈ U.map '' Z ↔ x ∈ U'.map '' Z := by
  have h1 (v) (hv : v ∈ Z) : ψ (U'.map v) = U.map v :=
    hU v ⟨by linarith [norm_nonneg v.2], hZ v hv⟩
  refine ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, ψ.injective ((h1 v hv).trans h)⟩, ?_⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨v, hv, (h1 v hv).symm⟩

omit [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M] in
private theorem turn_circleTerm (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T) (r : ℝ)
    (A : M → FormSpace) {x : M} (hx : x ∈ U.shell R) :
    F.values.turn U.gauge x (U.circleTerm F R r A x) = WithLp.toLp 2 (Pi.single 1
      (-(Δ (tubePotential R) (U.coord x).2) • rotationAxis r (U.holonomy F A x))) := by
  rw [FlatTube.circleTerm, MetricBundle.ofGauge, indicator_of_mem hx,
    LinearIsometryEquiv.apply_symm_apply]

variable (h : IsBundleMap F' F ψ.toOpenPartialHomeomorph V S b) (hℓ : 0 < ℓ)
  (hU : ∀ v ∈ tubeDomain (-1) ρ, ψ (U'.map v) = U.map v)
  (hU' : ∀ x ∈ U'.core R, ∀ p, F.turn U.gauge (ψ x) (V x p) = F'.turn U'.gauge x p) (hR : R < ρ)
include h hℓ hU hU' hR

/-- The terms of the circles agree in the gauges. -/
private theorem read_circleTerm_carried (r : ℝ) (A : M → FormSpace) (hv : v ∈ tubeDomain (-1) ρ) :
    F'.values.read U'.gauge (U'.circleTerm F' R r (carried ψ V S b A)) (U'.map v) =
      F.values.read U.gauge (U.circleTerm F R r A) (ψ (U'.map v)) := by
  have h1 := mem_image_iff hU (Z := {v | R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R})
    (fun v hv => hv.2.trans_lt hR) (U'.map v)
  rw [MetricBundle.read, MetricBundle.read]
  by_cases hx : U'.map v ∈ U'.shell R
  · rw [turn_circleTerm U F r A (h1.2 hx), turn_circleTerm U' F' r _ hx, hU v hv,
      U.coord_map_snd hv, U'.coord_map_snd hv, U.holonomy_map hv, U'.holonomy_map hv]
    obtain ⟨w, hw, hwv⟩ := hx
    have h2 : v.2 = w.2 := (((U'.map_eq_iff ⟨by linarith [norm_nonneg w.2], hw.2.trans_lt hR⟩ hv).1
      hwv).1).symm
    rw [alongCurve_carried h hℓ hU hU' hR (h2 ▸ hw.2)]
  · rw [U'.circleTerm_of_notMem _ hx, U.circleTerm_of_notMem _ (mt h1.1 hx), map_zero, map_zero]

/-- The terms of the circles correspond. -/
private theorem circleTerm_carried (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (r : ℝ) (A : M → FormSpace) (x : M') : U'.circleTerm F' R r (carried ψ V S b A) x =
      formMap (PropertyP.valueTurn (S x)) (V x).symm (U.circleTerm F R r A (ψ x)) := by
  have h1 := mem_image_iff hU (Z := {v | R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R})
    (fun v hv => hv.2.trans_lt hR) x
  by_cases hx : x ∈ U'.shell R
  · obtain ⟨v, hv, rfl⟩ := hx
    have hv' : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], hv.2.trans_lt hR⟩
    refine (F'.values.turn U'.gauge (U'.map v)).injective (PiLp.ext fun i => ?_)
    have h2 : PropertyP.valueTurn (T'.turn U'.gauge (U'.map v)) *
        PropertyP.valueTurn (S (U'.map v)) =
          PropertyP.valueTurn (T.turn U.gauge (ψ (U'.map v))) := by
      rw [← valueTurn_mul (T'.turn_mem _ _) (hS _), turn_mul h hℓ hU hv']
    exact (congrArg (fun a : FormSpace => a i)
      (read_circleTerm_carried h hℓ hU hU' hR r A hv')).trans
        (sum_smul_formMap h2 (hU' _ ⟨v, hv.2, rfl⟩) _ i).symm
  · rw [U'.circleTerm_of_notMem _ hx, U.circleTerm_of_notMem _ (mt h1.1 hx), map_zero]

/-- The term is smooth if the other one is. -/
private theorem isSmooth_carried [T2Space M'] (hR0 : 0 < R) {r k : ℝ} {A : M → FormSpace}
    (hA : F.values.IsSmooth fun x => k • U.circleTerm F R r A x) :
    F'.values.IsSmooth fun x => k • U'.circleTerm F' R r (carried ψ V S b A) x := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ U'.shell R
  · obtain ⟨v, hv, rfl⟩ := hx
    have hv' : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], hv.2.trans_lt hR⟩
    have hk : ψ (U'.map v) ∈ T.source U.gauge := (hU v hv').symm ▸ U.map_mem hv'
    refine (MetricBundle.isSmoothAt_iff (U'.map_mem hv')).2 ((((MetricBundle.isSmoothAt_iff hk).1
      (hA.isSmoothAt _)).comp _ (h.contMDiffAt (mem_univ (U'.map v)))).congr_of_eventuallyEq ?_)
    rw [Filter.EventuallyEq, ← U'.map_nhds (U'.scale_ne_zero hℓ hv') hv', Filter.eventually_map]
    filter_upwards [(isOpen_tubeDomain (-1) ρ).mem_nhds hv'] with w hw
    exact (map_smul _ _ _).trans ((congrArg (k • ·)
      (read_circleTerm_carried h hℓ hU hU' hR r A hw)).trans (map_smul _ _ _).symm)
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [(U'.isCompact_shell hℓ (by linarith) hR).isClosed.isOpen_compl.mem_nhds hx]
      with y hy
    rw [U'.circleTerm_of_notMem _ hy, smul_zero, Pi.zero_apply]

end Tube

section Sizes

variable (h : IsBundleMap F' F ψ.toOpenPartialHomeomorph V S b)
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)

/-- Rotations of the frames and isomorphisms of the fibres preserve the norm. -/
private theorem norm_formMap_eq {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (W : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : FormSpace) :
    ‖formMap B (W : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [formMap_apply_eq, LinearIsometryEquiv.norm_map]
  exact PropertyP.sum_norm_sum_smul_sq hB a

include hS in
private theorem norm_carried_sub (A B : M → FormSpace) (x : M') :
    ‖carried ψ V S b A x - carried ψ V S b B x‖ = ‖A (ψ x) - B (ψ x)‖ := by
  rw [carried, carried, add_sub_add_right_eq_sub, ← map_sub,
    norm_formMap_eq (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).1]

include hS in
private theorem carried_eq_iff (A B : M → FormSpace) (x : M') :
    carried ψ V S b A x = carried ψ V S b B x ↔ A (ψ x) = B (ψ x) := by
  rw [← sub_eq_zero, ← norm_eq_zero, norm_carried_sub hS, norm_eq_zero, sub_eq_zero]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M'] [BoundarylessManifold I M]
  [BoundarylessManifold I' M'] {B : M → FormSpace}

include h hS in
private theorem sum_norm_curvature_sub (hA : F.IsConnection A) (hB : F.IsConnection B) (x : M') :
    ∑ i, ∑ j, ‖F'.curvature (carried ψ V S b A) i j x -
        F'.curvature (carried ψ V S b B) i j x‖ ^ 2 =
      ∑ i, ∑ j, ‖F.curvature A i j (ψ x) - F.curvature B i j (ψ x)‖ ^ 2 := by
  refine Eq.trans ?_ (PropertyP.sum_norm_rotated_sq
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).1 _)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 {A : M → FormSpace} (hA : F.IsConnection A) :
      F'.curvature (carried ψ V S b A) i j x =
        (V x).symm (PropertyP.rotated (S x) (fun i j => F.curvature A i j (ψ x)) i j) :=
    h.curvature_eq (fun x _ => hS x) (mem_univ x) (hA.1.isDiffAt _) i j
  rw [h1 hA, h1 hB, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [PropertyP.rotated, smul_sub, Finset.sum_sub_distrib]

include h hS in
/-- The left-hand sides of the equation have the same sizes. -/
private theorem sum_norm_selfDualCurvature_add {ℓ c ρ R r k : ℝ} {U : FlatTube T ℓ c (-1) ρ}
    {U' : FlatTube T' ℓ c (-1) ρ} (hA : F.IsConnection A)
    (hA' : ∀ x, U'.circleTerm F' R r (carried ψ V S b A) x =
      formMap (PropertyP.valueTurn (S x)) (V x).symm (U.circleTerm F R r A (ψ x))) (x : M') :
    ∑ i, ‖F'.selfDualCurvature (carried ψ V S b A) i x +
        (k • U'.circleTerm F' R r (carried ψ V S b A) x) i.succ‖ ^ 2 =
      ∑ i, ‖F.selfDualCurvature A i (ψ x) + (k • U.circleTerm F R r A (ψ x)) i.succ‖ ^ 2 := by
  refine Eq.trans ?_ (PropertyP.sum_norm_selfDualTurn_sq (hS x) _)
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : F'.selfDualCurvature (carried ψ V S b A) i x =
      (V x).symm (∑ k, PropertyP.selfDualTurn (S x) i k • F.selfDualCurvature A k (ψ x)) :=
    h.selfDualCurvature_eq (fun x _ => hS x) (mem_univ x) (hA.1.isDiffAt _) i
  have h2 : U'.circleTerm F' R r (carried ψ V S b A) x i.succ = (V x).symm
      (∑ j, PropertyP.selfDualTurn (S x) i j • U.circleTerm F R r A (ψ x) j.succ) := by
    rw [hA', formMap_apply_eq, ← PropertyP.formTurn_valueTurn_succ]
    rfl
  rw [PiLp.smul_apply, h1, h2, ← map_smul, ← map_add, LinearIsometryEquiv.norm_map]
  simp only [PiLp.smul_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm k]

end Sizes

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] [I'.Boundaryless] [T2Space M'] [CompactSpace M'] [MeasurableSpace M']
  [BorelSpace M'] {ℓ c ρ R r r₀ r₁ η C θ k : ℝ} {B : M → FormSpace} {U : FlatTube T ℓ c (-1) ρ}

/-- **The only solution off a tube is carried along isometries.** -/
theorem FlatTube.IsOnlySolution.exists_of_isIsometry (hℓ : 0 < ℓ) (hR : 0 < R) (hρ : R < ρ)
    (hr₀ : r₀ ≤ R) (hr₁ : 16 * r₁ < ρ)
    (h : U.IsOnlySolution F (fun A x => k • U.circleTerm F R r A x) B r₀ r₁ η C θ)
    (hψ : T'.IsIsometry T ψ.toOpenPartialHomeomorph) (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV' : F'.IsCovered F.toMetricBundle ψ.toOpenPartialHomeomorph V)
    (U' : FlatTube T' ℓ c (-1) ρ) (hU : ∀ v ∈ tubeDomain (-1) ρ, ψ (U'.map v) = U.map v)
    (hU' : ∀ x ∈ U'.core R, ∀ p, F.turn U.gauge (ψ x) (V x p) = F'.turn U'.gauge x p) :
    ∃ B', U'.IsOnlySolution F' (fun A x => k • U'.circleTerm F' R r A x) B' r₀ r₁ η C θ := by
  obtain ⟨S, b, hb⟩ := QuaternionBundle.exists_isBundleMap hψ.isPositive hV hV'
  have hS (x : M') : S x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    hb.mem_specialOrthogonalGroup hψ (mem_univ x)
  have hT (A : M → FormSpace) (x : M') := circleTerm_carried hb hℓ hU hU' hρ hS r A x
  have hcore {s : ℝ} (hs : s < ρ) (x : M') : ψ x ∈ U.core s ↔ x ∈ U'.core s :=
    mem_image_iff hU (fun v hv => lt_of_le_of_lt hv hs) x
  have hint (f : M → ℝ) : ∫ x, f (ψ x) ∂T'.volume = ∫ y, f y ∂T.volume := by
    simpa using (hψ.setIntegral_image (subset_univ univ) f).symm
  have hintc {s : ℝ} (hs : s < ρ) (f : M → ℝ) :
      ∫ x in U'.core s, f (ψ x) ∂T'.volume = ∫ y in U.core s, f y ∂T.volume := by
    have h1 : ψ '' U'.core s = U.core s := by
      ext y
      rw [← ψ.apply_symm_apply y, hcore hs, ψ.injective.mem_set_image]
    rw [← h1]
    exact (hψ.setIntegral_image (subset_univ (U'.core s)) f).symm
  have hcar (A' : M' → FormSpace) := exists_carried_eq hb hψ.isPositive A'
  have hB := isConnection_carried hb h.isConnection
  have hcurv {A : M → FormSpace} (hA : F.IsConnection A) (x : M')
      (h0 : ∀ i j, F.curvature A i j (ψ x) = 0) (i j : Fin 4) :
      F'.curvature (carried ψ V S b A) i j x = 0 := by
    refine (hb.curvature_eq (fun x _ => hS x) (mem_univ x) (hA.1.isDiffAt _) i j).trans ?_
    simp [h0]
  have hcharge {A : M → FormSpace} (hA : F.IsConnection A) (x : M') :
      F'.chargeDensity (carried ψ V S b A) x = F.chargeDensity A (ψ x) :=
    hb.chargeDensity_eq (fun x _ => hS x) (mem_univ x) (hA.1.isDiffAt _)
  have hsum {A : M → FormSpace} (hA : F.IsConnection A) (x : M') :=
    sum_norm_selfDualCurvature_add (k := k) hb hS hA (hT A) x
  have hzero {A : M → FormSpace} (hA : F.IsConnection A) (x : M') :
      (∀ i : Fin 3, F'.selfDualCurvature (carried ψ V S b A) i x +
        (k • U'.circleTerm F' R r (carried ψ V S b A) x) i.succ = 0) ↔
      ∀ i : Fin 3, F.selfDualCurvature A i (ψ x) + (k • U.circleTerm F R r A (ψ x)) i.succ = 0 := by
    have h1 (a : Fin 3 → ℍ[ℝ]) : (∀ i, a i = 0) ↔ ∑ i, ‖a i‖ ^ 2 = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
      simp
    rw [h1, h1, hsum hA]
  refine ⟨carried ψ V S b B, ⟨hB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx i j
    exact hcurv h.isConnection x (fun i j => h.curvature_eq_zero
      ((hcore (hr₀.trans_lt hρ) x).2 hx) i j) i j
  · intro A' hA'
    obtain ⟨A, rfl, hA⟩ := hcar A'
    exact isSmooth_carried hb hℓ hU hU' hρ hR (h.isSmooth_term (hA hA'))
  · intro A' hA' x
    rw [PiLp.smul_apply, U'.circleTerm_apply_zero (by linarith) hρ, smul_zero]
  · intro A' hA' x hx
    obtain ⟨A, rfl, hA⟩ := hcar A'
    have h1 := h.term_eq_zero (hA hA') ((hcore (hr₀.trans_lt hρ) x).2 hx)
    rw [hT, ← map_smul, h1, map_zero]
  · intro A' A₁' hA'
    obtain ⟨A, rfl, -⟩ := hcar A'
    obtain ⟨A₁, rfl, -⟩ := hcar A₁'
    have h1 := h.term_congr (A := A) (A' := A₁) fun y hy => by
      rw [← ψ.apply_symm_apply y, hcore (hr₀.trans_lt hρ)] at hy
      rw [← ψ.apply_symm_apply y, ← carried_eq_iff hS]
      exact hA' _ hy
    funext x
    rw [hT, hT, ← map_smul, ← map_smul, congrFun h1 (ψ x)]
  · intro A' hA'
    obtain ⟨A, rfl, hA⟩ := hcar A'
    have h1 (x : M') : ‖k • U'.circleTerm F' R r (carried ψ V S b A) x‖ ^ 2 =
        ‖k • U.circleTerm F R r A (ψ x)‖ ^ 2 := by
      rw [hT, ← map_smul, norm_formMap_eq ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2
        (valueTurn_mul_transpose (hS x)))]
    simp only [h1]
    exact (hint _).trans_le (h.integral_norm_term_sq_le (hA hA'))
  · simp only [hcharge h.isConnection]
    exact (hint _).trans_le h.integral_chargeDensity_le
  · intro A' hA' ε hε h1
    obtain ⟨A, rfl, hA⟩ := hcar A'
    simp only [hsum (hA hA')] at h1
    obtain ⟨u, hu, h2, h3⟩ := h.exists_gaugeTransform (hA hA') hε ((hint _).symm.trans_le h1)
    refine ⟨_, mem_gaugeGroup_carried hb hu, ?_⟩
    rw [gaugeTransform_carried hb hu]
    simp only [sum_norm_curvature_sub hb hS ((hA hA').gaugeTransform hu) h.isConnection,
      norm_carried_sub hS]
    exact ⟨(hint _).trans_le h2, (hint _).trans_le h3⟩
  · exact fun x => (hzero h.isConnection x).2 (h.equation_eq_zero (ψ x))
  · simp only [hcharge h.isConnection]
    exact (hint _).trans h.integral_chargeDensity
  · intro s hs hs' A' hA' h1 h2
    obtain ⟨A, rfl, hA⟩ := hcar A'
    have hsρ : s < ρ := by linarith
    simp only [hcharge (hA hA')] at h2 ⊢
    rw [hintc hsρ] at h2 ⊢
    obtain ⟨h3, h4, u, hu, h5⟩ := h.isDetermined hs hs' A (hA hA') (fun y hy => by
      rw [← ψ.apply_symm_apply y, hcore hsρ] at hy
      simpa only [ψ.apply_symm_apply] using (hzero (hA hA') (ψ.symm y)).1 (h1 _ hy)) h2
    refine ⟨h3, fun x hx hx' => hcurv (hA hA') x (h4 _ ((hcore (hr₀.trans_lt hρ) x).2 hx)
      (mt (hcore hsρ x).1 hx')), _, mem_gaugeGroup_carried hb hu, fun x hx => ?_⟩
    rw [gaugeTransform_carried hb hu, carried_eq_iff hS]
    exact h5 _ (mt (hcore (by linarith) x).1 hx)
  · intro v hv
    have hv' : v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], by linarith⟩
    rw [U'.holonomy_map hv', alongCurve_carried hb hℓ hU hU' hρ (hv.trans hr₀),
      ← U.holonomy_map hv']
    exact h.re_holonomy hv
  · intro σ σ' w hσ hσσ' hσ' hw
    obtain ⟨S', b', hb'⟩ := exists_symm hb hψ.isPositive
    have hd {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ σ') :
        v ∈ tubeDomain (-1) ρ := ⟨by linarith [norm_nonneg v.2], by linarith [hv.2]⟩
    let w₀ (y : M) : ℍ[ℝ] := V (ψ.symm y) (w (ψ.symm y))
    have hw₀ (x : M') : w₀ (ψ x) = V x (w x) := by simp only [w₀, ψ.symm_apply_apply]
    obtain ⟨g, hg, hg', hgw⟩ := h.exists_extension (w := w₀) hσ hσσ' hσ' fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hw v hv
      rw [← hU v (hd hv)]
      have h4 : F.IsSmoothAt w₀ (ψ (U'.map v)) := hb'.isSmoothAt_comp (mem_univ _) (by
        simpa using h1)
      have h5 : ‖w₀ (ψ (U'.map v))‖ = 1 := by rw [hw₀, LinearIsometryEquiv.norm_map, h2]
      have h6 : F'.gaugeTransform (fun y => (V y).symm (w₀ (ψ y))) (carried ψ V S b B) (U'.map v) =
          carried ψ V S b (F.gaugeTransform w₀ B) (U'.map v) :=
        hb.gaugeTransform_eq (mem_univ _) h4.isDiffAt (norm_ne_zero_iff.1 (h5.trans_ne one_ne_zero))
      simp only [hw₀, LinearIsometryEquiv.symm_apply_apply] at h6
      exact ⟨h4, h5, (carried_eq_iff hS _ _ _).1 (h6.symm.trans h3)⟩
    refine ⟨_, mem_gaugeGroup_carried hb hg, by rw [gaugeTransform_carried hb hg, hg'],
      fun v hv => ?_⟩
    rw [hU v (hd hv), hgw v hv, ← hU v (hd hv), hw₀, LinearIsometryEquiv.symm_apply_apply]

end FurtherProofs.InstantonKnot
