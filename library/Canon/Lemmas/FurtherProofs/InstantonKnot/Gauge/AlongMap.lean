/-
Sections and forms along maps into the domain of a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Gauges along maps

Along a smooth map from a vector space to a manifold, sections and one-forms with values in a bundle
are functions and one-forms on the vector space in a gauge.  Covariant derivatives and the curvature
are computed there.

## Main definition

* `FurtherProofs.InstantonKnot.IsPieceMap W q r`: on the set `W` the map `q` has its values in the
  domain of a gauge.

## Main results

* `FurtherProofs.InstantonKnot.IsPieceMap.formPullback_read`: one-forms.
* `FurtherProofs.InstantonKnot.IsPieceMap.fderiv_read`: derivatives of sections.
* `FurtherProofs.InstantonKnot.IsPieceMap.formCurvature_localForm`: the curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (formPullback formPullback_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {T : MetricFrame I N n} {k : T.Index} {W : Set V} {q : V → N} {r : V → T.piece k} {z : V}

/-- The coefficients in the frame of a gauge on its domain. -/
theorem MetricFrame.coeff_gaugeFrame_eq [FiniteDimensional ℝ E] (x : T.piece k) (i : Fin n)
    (w : E) : (T.isLocalFrameOn_gaugeFrame k).coeff i x w =
      (T.isLocalFrameOn k).coeff i (x : N) w := by
  let b : Module.Basis (Fin n) ℝ E := (T.isLocalFrameOn k).toBasisAt x.2
  let b' : Module.Basis (Fin n) ℝ E := (T.isLocalFrameOn_gaugeFrame k).toBasisAt (mem_univ x)
  have hb : b' = b := Module.Basis.eq_of_apply_eq fun i =>
    ((T.isLocalFrameOn_gaugeFrame k).toBasisAt_coe (mem_univ x) i).trans
      ((T.isLocalFrameOn k).toBasisAt_coe x.2 i).symm
  have h1 : (T.isLocalFrameOn_gaugeFrame k).coeff i x w = b'.coord i w :=
    (T.isLocalFrameOn_gaugeFrame k).coeff_apply_of_mem (mem_univ x) (fun _ => w) i
  have h2 : (T.isLocalFrameOn k).coeff i (x : N) w = b.coord i w :=
    (T.isLocalFrameOn k).coeff_apply_of_mem x.2 (fun _ => w) i
  rw [h1, h2, hb]

/-- Two-forms in a gauge on tangent vectors. -/
theorem MetricFrame.sum_coeff_mul_coeff {W : Type*} [AddCommGroup W] [Module ℝ W] {x : N}
    (hk : x ∈ T.source k) (X : Fin n → Fin n → W) (v w : TangentSpace I x) :
    ∑ i, ∑ j, ((T.isLocalFrameOn k).coeff i x v * (T.isLocalFrameOn k).coeff j x w) •
        ∑ p, ∑ q, (T.turn k x i p * T.turn k x j q) • X p q =
      ∑ p, ∑ q, (T.coeff p x v * T.coeff q x w) • X p q := by
  have h1 (Y : Fin n → Fin n → W) : ∑ i, ∑ j, ((T.isLocalFrameOn k).coeff i x v *
      (T.isLocalFrameOn k).coeff j x w) • Y i j = ∑ p, ∑ q, (T.coeff p x v * T.coeff q x w) •
        ∑ i, ∑ j, (T.turn k x i p * T.turn k x j q) • Y i j := by
    simp only [T.coeff_gauge hk, Finset.sum_mul_sum, Finset.sum_smul, Finset.smul_sum, smul_smul,
      ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Function.Involutive.toPerm (fun y : Fin n × Fin n × Fin n × Fin n =>
      (y.2.2.1, y.2.2.2, y.1, y.2.1)) fun _ => rfl) _ _ fun y => congrArg (· • _) (by
        rw [mul_mul_mul_comm, mul_comm]; rfl)
  simp only [h1, T.sum_turn_sum_turn]

/-- The map `r` to the domain of a gauge is the map `q` on the open set `W`. -/
structure IsPieceMap (W : Set V) (q : V → N) (r : V → T.piece k) : Prop where
  isOpen : IsOpen W
  contMDiffOn : ContMDiffOn 𝓘(ℝ, V) I ∞ r W
  coe_eq {z : V} : z ∈ W → (r z : N) = q z

namespace IsPieceMap

variable (h : IsPieceMap W q r) (hz : z ∈ W)
include h hz

theorem eventuallyEq : Subtype.val ∘ r =ᶠ[𝓝 z] q := by
  filter_upwards [h.isOpen.mem_nhds hz] with y hy using h.coe_eq hy

theorem mem_source : q z ∈ T.source k := h.coe_eq hz ▸ (r z).2

theorem contMDiffAt : ContMDiffAt 𝓘(ℝ, V) I ∞ r z :=
  h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hz)

theorem mfderiv_eq (v : V) : (mfderiv 𝓘(ℝ, V) I r z v : E) = mfderiv 𝓘(ℝ, V) I q z v := by
  have h1 := mfderiv_comp (I' := I) z
    ((contMDiff_subtype_val (n := 1) (U := T.piece k)).mdifferentiableAt one_ne_zero)
    ((h.contMDiffAt hz).mdifferentiableAt (by simp))
  rw [mfderiv_opens_subtype_val, (h.eventuallyEq hz).mfderiv_eq] at h1
  exact (congrArg (fun L : V →L[ℝ] E => L v) h1).symm

variable [FiniteDimensional ℝ E]

private theorem coeff_mfderiv (i : Fin n) (v : V) :
    (T.isLocalFrameOn_gaugeFrame k).coeff i (r z) (mfderiv 𝓘(ℝ, V) I r z v) =
      (T.isLocalFrameOn k).coeff i (r z : N) (mfderiv 𝓘(ℝ, V) I q z v : E) :=
  (congrArg ((T.isLocalFrameOn_gaugeFrame k).coeff i (r z)) (h.mfderiv_eq hz v)).trans
    (MetricFrame.coeff_gaugeFrame_eq (r z) i _)

/-- **One-forms along the map**, in a gauge. -/
theorem formPullback_read (F : QuaternionBundle T) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : V) :
    formPullback (T.isLocalFrameOn_gaugeFrame k) r (fun i y => F.forms.read k a y i) z v =
      F.turn k (q z) (T.value (a (q z)) (q z) (mfderiv 𝓘(ℝ, V) I q z v)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (y : N) (hy : y = q z) (w : E) :
      ∑ i, (T.isLocalFrameOn k).coeff i y w • F.forms.read k a y i =
        ∑ i, (T.isLocalFrameOn k).coeff i (q z) w • F.forms.read k a (q z) i := by
    subst hy
    rfl
  rw [F.turn_value (h.mem_source hz), formPullback_apply]
  exact (Finset.sum_congr rfl fun i _ => congrArg (· • _) (h.coeff_mfderiv hz i v)).trans
    (h1 (r z) (h.coe_eq hz) _)

/-- **The covariant derivative of a section along the map**, in a gauge. -/
theorem fderiv_read {F : QuaternionBundle T} {f : N → ℍ[ℝ]} (hf : F.IsDiffAt f (q z)) (v : V) :
    fderiv ℝ (fun y => F.read k f (q y)) z v +
        ⁅formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k 0) z v, F.read k f (q z)⁆ =
      F.turn k (q z) (T.value (F.gradient f (q z)) (q z) (mfderiv 𝓘(ℝ, V) I q z v)) := by
  set he := T.isLocalFrameOn_gaugeFrame k
  have hf' : F.IsDiffAt f (r z) := (h.coe_eq hz).symm ▸ hf
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) (r z) :=
    (MetricBundle.isDiffAt_iff (r z).2).1 hf'
  have h1 : fderiv ℝ (fun y => F.read k f (q y)) z v = ∑ i, he.coeff i (r z)
      (mfderiv 𝓘(ℝ, V) I r z v) • frameDeriv (T.gauge k) i (F.read k f) (r z) := by
    have h2 : (fun y => F.read k f (q y)) =ᶠ[𝓝 z] (fun y : T.piece k => F.read k f y) ∘ r :=
      (h.eventuallyEq hz).mono fun y hy => congrArg (F.read k f) hy.symm
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y : T.piece k => F.read k f y) (r z) :=
      hd.comp (r z) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    have h4 := mfderiv_comp z h3 ((h.contMDiffAt hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, ← h2.fderiv_eq] at h4
    refine (DFunLike.congr_fun h4 v).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun y : T.piece k => F.read k f y) (r z))
      (PropertyP.eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ ?_)
    exact MetricFrame.frameDeriv_gaugeFrame_eq hd i
  have h5 (i : Fin n) : F.forms.read k (F.gradient f) (r z) i = frameDeriv (T.gauge k) i
      (F.read k f) (r z) + ⁅F.localForm k 0 i (r z), F.read k f (q z)⁆ := by
    rw [← QuaternionBundle.covForm_zero, QuaternionBundle.forms_read_covForm 0 (r z).2 hf' i,
      ← h.coe_eq hz]
    rfl
  rw [h1, ← h.formPullback_read hz, formPullback_apply, formPullback_apply]
  simp only [h5, smul_add, Finset.sum_add_distrib, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]

/-- **The curvature along the map**, in a gauge. -/
theorem formCurvature_localForm [BoundarylessManifold I N] {F : QuaternionBundle T}
    {A : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) (v w : V) :
    PropertyP.Local.formCurvature
        (formPullback (T.isLocalFrameOn_gaugeFrame k) r (F.localForm k A)) z v w =
      F.turn k (q z) (∑ i, ∑ j, (T.coeff i (q z) (mfderiv 𝓘(ℝ, V) I q z v) *
        T.coeff j (q z) (mfderiv 𝓘(ℝ, V) I q z w)) • F.curvature A i j (q z)) := by
  have h1 (y : N) (hy : y = q z) (v w : E) :
      ∑ i, ∑ j, ((T.isLocalFrameOn k).coeff i y v * (T.isLocalFrameOn k).coeff j y w) •
        ∑ a, ∑ b, (T.turn k y i a * T.turn k y j b) • F.turn k y (F.curvature A a b y) =
      F.turn k (q z) (∑ i, ∑ j, (T.coeff i (q z) v * T.coeff j (q z) w) •
        F.curvature A i j (q z)) := by
    subst hy
    refine (T.sum_coeff_mul_coeff (h.mem_source hz)
      (fun i j => F.turn k (q z) (F.curvature A i j (q z))) v w).trans ?_
    simp only [map_sum, map_smul]
  rw [PropertyP.curvature_formPullback h.isOpen h.contMDiffOn
    (fun i y => QuaternionBundle.isSmoothAt_forms_iff.1 (hA.isSmoothAt y) i) hz]
  refine Eq.trans ?_ (h1 (r z) (h.coe_eq hz) _ _)
  simp only [h.coeff_mfderiv hz, QuaternionBundle.sum_turn_curvature (hA.isDiffAt _)]

end IsPieceMap

end FurtherProofs.InstantonKnot
