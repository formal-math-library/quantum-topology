/-
Systems of loops under isomorphisms of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem

/-!
# Images of systems of loops

An isomorphism of bundles with connections over a diffeomorphism onto an open set carries systems of
loops to systems of loops.  The holonomies of a connection around the images are those of the
connection that corresponds to it.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopGauge.map`: gauges along the image of a family of curves.
* `FurtherProofs.InstantonKnot.LoopSystem.map`: the image of a system of loops.

## Main result

* `FurtherProofs.InstantonKnot.LoopSystem.holonomy_map`: its holonomies.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {R : N → Matrix (Fin n) (Fin n) ℝ}

/-- The values of the one-form that corresponds to another one. -/
theorem QuaternionBundle.IsBundleMap.value_formMap {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : QuaternionBundle.IsBundleMap F' F j U R b) {x : N} (hx : x ∈ j.source)
    (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : TangentSpace I' x) :
    T'.value (formMap (R x) (U x).symm a) x v =
      (U x).symm (T.value a (j x) (mfderiv I' I j x v)) := by
  have h1 : (fun _ l => T.coeff l (j x) (mfderiv I' I j x v) : Matrix (Fin n) (Fin n) ℝ) =
      fun _ l => ∑ i, T'.coeff i x v * R x i l := T.eq_of_sum_smul_frame_eq fun _ => by
    refine (T.sum_coeff_smul (j x) (mfderiv I' I j x v)).trans ?_
    conv_lhs => rw [← T'.sum_coeff_smul x v]
    simp only [Finset.sum_smul]
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (map_smul (mfderiv I' I j x) _ _).trans ?_
    refine (congrArg (T'.coeff i x v • ·) (h.mfderiv_frame i hx)).trans ?_
    simp only [Finset.smul_sum, mul_smul]
  have h2 (l : Fin n) : T.coeff l (j x) (mfderiv I' I j x v) = ∑ i, T'.coeff i x v * R x i l :=
    congrFun (congrFun h1 l) l
  rw [T'.value_apply, T.value_apply]
  simp only [formMap_apply_eq, h2, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- The velocity of the image of a family of curves. -/
private theorem velocity_comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : QuaternionBundle.IsBundleMap F' F j U R b)
    (hj : j.source = univ) {q : ℝ × Y → N} (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I' ∞ q) (p : ℝ × Y) :
    velocity I (j ∘ q) p = mfderiv I' I j (q p) (velocity I' q p) :=
  congrArg (fun L : ℝ × Y →L[ℝ] E => L (1, 0)) (mfderiv_comp p
    ((h.contMDiffAt (hj ▸ mem_univ (q p))).mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp)))

/-- The gauges along the image of a family of curves. -/
def LoopGauge.map (h : QuaternionBundle.IsBundleMap F' F j U R 0) (hj : j.source = univ)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → N} {s : Set (ℝ × Y)}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I' ∞ q) (G : LoopGauge F' q s) : LoopGauge F (j ∘ q) s where
  turn p := (U (q p)).symm.trans (G.turn p)
  turn_mul p u v := by
    have h1 : (U (q p)).symm (u * v) = (U (q p)).symm u * (U (q p)).symm v :=
      (U (q p)).injective (by simp [h.map_mul])
    simp only [LinearIsometryEquiv.trans_apply, h1, G.turn_mul]
  contDiffOn_turn k v := by
    set r := s ∩ j ∘ q ⁻¹' T.source k
    let G' : LoopGauge F' q r :=
      { turn := G.turn
        turn_mul := G.turn_mul
        contDiffOn_turn := fun l u => (G.contDiffOn_turn l u).mono fun p hp => ⟨hp.1.1, hp.2⟩
        hasDerivAt_turn := fun hf hp => G.hasDerivAt_turn hf hp.1 }
    let ψ (x : N) : ℍ[ℝ] := (U x).symm ((F.turn k (j x)).symm v)
    have hψ {x : N} (hx : j x ∈ T.source k) : F'.IsSmoothAt ψ x :=
      h.isSmoothAt_comp (φ := fun y => (F.turn k y).symm v) (hj ▸ mem_univ x)
        ((MetricBundle.isSmoothAt_iff hx).2 ((contMDiffAt_const (c := v)).congr_of_eventuallyEq
          (.of_forall fun y => (F.turn k y).apply_symm_apply v)))
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × Y) => G'.turn z.2 (ψ (q z.2))) (univ ×ˢ r) := by
      refine LoopGauge.contDiffOn_of_forall (T := T') hq fun l => ?_
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × Y) => F'.read l ψ (q z.2))
          (univ ×ˢ (r ∩ q ⁻¹' T'.source l)) := fun z hz =>
        ((((MetricBundle.isSmoothAt_iff hz.2.2).1 (hψ hz.2.1.2)).comp z.2
          (hq z.2)).contDiffAt.comp z contDiffAt_snd).contDiffWithinAt
      refine (G'.contDiffOn_turn_apply h2).congr fun z _ => ?_
      exact congrArg _ ((F'.turn l (q z.2)).symm_apply_apply _).symm
    exact h1.comp (f := fun p => ((0 : ℝ), p)) (contDiff_prodMk_right 0).contDiffOn
      fun p hp => ⟨mem_univ _, hp⟩
  hasDerivAt_turn {f p} hf hp := by
    have hq' : q p ∈ j.source := hj ▸ mem_univ (q p)
    have h1 : F'.IsSmooth fun x => (U x).symm (f (j x)) := MetricBundle.isSmooth_iff.2 fun x =>
      h.isSmoothAt_comp (hj ▸ mem_univ x) (MetricBundle.isSmooth_iff.1 hf (j x))
    have h2 : F'.gradient (fun x => (U x).symm (f (j x))) (q p) =
        formMap (R (q p)) (U (q p)).symm (F.gradient f (j (q p))) := by
      ext i : 1
      rw [MetricBundle.gradient_apply,
        h.deriv_comp i hq' (MetricBundle.isSmooth_iff.1 hf _).isDiffAt, formMap_apply_eq]
      simp [Ring.lie_def]
    have h3 := G.hasDerivAt_turn h1 hp
    rw [h2, h.value_formMap hq', ← velocity_comp h hj hq] at h3
    exact h3

namespace LoopSystem

variable {ι : Type} (S : LoopSystem F' ι)

/-- **The image of a system of loops** under an isomorphism of bundles. -/
def map (h : QuaternionBundle.IsBundleMap F' F j U R 0) (hj : j.source = univ) :
    LoopSystem F ι where
  loop i := j ∘ S.loop i
  contMDiff_loop i := (contMDiffOn_univ.1 (hj ▸ h.contMDiffOn)).comp (S.contMDiff_loop i)
  injective_mfderiv i {p} hp := by
    have h1 : S.loop i p ∈ j.source := hj ▸ mem_univ (S.loop i p)
    have h2 : j.MDifferentiable I' I := ⟨h.contMDiffOn.mdifferentiableOn (by simp),
      h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    rw [mfderiv_comp p (h2.mdifferentiableAt h1)
      ((S.contMDiff_loop i).mdifferentiableAt (by simp))]
    exact (h2.mfderiv_injective h1).comp (S.injective_mfderiv i hp)
  loop_add i t y := congrArg j (S.loop_add i t y)
  domain := S.domain
  isOpen_domain := S.isOpen_domain
  gauge i := (S.gauge i).map h hj (S.contMDiff_loop i)
  core := S.core
  norm_lt := S.norm_lt
  width := S.width
  width_pos := S.width_pos
  width_le := S.width_le
  bump := S.bump
  contDiff_bump := S.contDiff_bump
  hasCompactSupport_bump := S.hasCompactSupport_bump
  tsupport_bump := S.tsupport_bump
  bump_eq_one := S.bump_eq_one
  monodromy := S.monodromy
  contDiff_monodromy := S.contDiff_monodromy
  hasCompactSupport_monodromy := S.hasCompactSupport_monodromy
  norm_monodromy := S.norm_monodromy
  turn_add i {t y} v ht hy := by
    show (S.gauge i).turn _ ((U (S.loop i (t + 2 * Real.pi, y))).symm v) = _
    rw [S.loop_add]
    exact S.turn_add i _ ht hy
  loop_eq i k {t y} ht hy := congrArg j (S.loop_eq i k ht hy)
  turn_eq i k {t y} ht hy := by
    show (U (S.loop i (t, y))).symm.trans ((S.gauge i).turn (t, y)) = _
    rw [S.loop_eq i k ht hy, S.turn_eq i k ht hy]
    rfl

variable (h : QuaternionBundle.IsBundleMap F' F j U R 0) (hj : j.source = univ)

/-- **The holonomies** around the images of the loops. -/
theorem holonomy_map (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (S.map h hj).holonomy a = S.holonomy fun y => formMap (R y) (U y).symm (a (j y)) := by
  have h1 (i : ι) (p : ℝ × Plane) : (S.map h hj).form i a p =
      S.form i (fun y => formMap (R y) (U y).symm (a (j y))) p := by
    set x := S.loop i p
    refine congrArg (fun u => S.bump p • (S.gauge i).turn p u) (Eq.trans ?_
      (h.value_formMap (hj ▸ mem_univ x) (a (j x)) _).symm)
    exact congrArg (fun u => (U x).symm (T.value (a (j x)) (j x) u))
      (velocity_comp h hj (S.contMDiff_loop i) p)
  funext y i
  exact congrArg (fun u => S.monodromy i y * PropertyP.transport u (2 * Real.pi))
    (funext fun s => h1 i (s, y))

end LoopSystem

end FurtherProofs.InstantonKnot
