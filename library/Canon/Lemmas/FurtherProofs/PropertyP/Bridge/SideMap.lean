/-
The map from the sides of a tube to the cylinder over the cut three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarShift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SideRoots

/-!
# The sides of a tube

A tube joins two holes of the cylinder over a cut three-manifold.  Without the fibre in its middle
it is contained in this cylinder.

## Main definitions

* `FurtherProofs.PropertyP.tubeSides`: the tube without its middle.
* `FurtherProofs.PropertyP.sideMap`: the map to the cylinder over the three-manifold.
* `FurtherProofs.PropertyP.sideLift`: the map to the cylinder over the cut three-manifold.

## Main results

* `FurtherProofs.PropertyP.isPreconnected_tubeSides`: the tube without its middle is connected.
* `FurtherProofs.PropertyP.isPlaneAt_sideLift`: the map is planar.
* `FurtherProofs.PropertyP.injOn_sideLift`: it is injective.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b E : N → ℂ} {δ : ℝ}

/-- The tube without its middle. -/
def tubeSides (hE : IsCircleMap E) (δ : ℝ) : Opens (Circle × N) :=
  tubeRegion hE δ ⊓ ⟨{p | shiftAngle E δ p.2 ≠ 1}, isOpen_ne_fun
    ((hE.shift δ).contMDiff.continuous.comp continuous_snd) continuous_const⟩

theorem isLabelling_sides (H : IsStack a b [(0, E)]) (δ : ℝ) :
    IsLabelling ((𝓡 1).prod (𝓡 3)) (tubeLabel a b E) (tubeSides H.isCircleMap δ) where
  contMDiffOn i := ((isLabelling_tube H δ).contMDiffOn i).mono fun _ hp => hp.1
  ne_zero i p hp := (isLabelling_tube H δ).ne_zero i p hp.1

/-- The tube without its middle is connected if the fibre there does not separate the manifold. -/
theorem isPreconnected_tubeSides (hE : IsCircleMap E) (hδ : δ ∈ Ioo 0 1)
    (hN : IsPreconnected {y | shiftAngle E δ y ≠ 1}) (h : ∃ y, shiftAngle E δ y ≠ 1 ∧ E y ≠ 1) :
    IsPreconnected (tubeSides hE δ : Set (Circle × N)) := by
  obtain ⟨y, hy, hy1⟩ := h
  let V : Opens N := ⟨{y | shiftAngle E δ y ≠ 1},
    isOpen_ne_fun (hE.shift δ).contMDiff.continuous continuous_const⟩
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 ⟨⟨y, hy⟩, hN⟩
  have hEV : IsCircleMap fun y : V => E y :=
    ⟨hE.contMDiff.comp contMDiff_subtype_val, fun y => hE.norm_eq_one y⟩
  convert (isPreconnected_tubeRegion hEV hδ ⟨⟨y, hy⟩, hy1⟩).image (Prod.map id Subtype.val)
    (continuous_id.prodMap continuous_subtype_val).continuousOn using 1
  refine Subset.antisymm (fun p h => ⟨(p.1, ⟨p.2, h.2⟩), h.1, rfl⟩) ?_
  rintro _ ⟨⟨z, x⟩, h, rfl⟩
  exact ⟨h, x.2⟩

/-- The coordinates of the tube in the plane. -/
def tubeAngle (E : N → ℂ) (δ : ℝ) (p : Circle × N) : ℂ :=
  timeAngle (shiftAngle E δ) (Complex.arg p.1, p.2)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem tubeAngle_re (p : Circle × N) : (tubeAngle E δ p).re = Complex.arg p.1 := timeAngle_re _

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem tubeAngle_im (p : Circle × N) :
    (tubeAngle E δ p).im = Complex.arg (shiftAngle E δ p.2) := timeAngle_im _

theorem arg_shiftAngle_ne_zero (hE : IsCircleMap E) {y : N} (h : shiftAngle E δ y ≠ 1) :
    Complex.arg (shiftAngle E δ y) ≠ 0 := fun h0 => by
  have h1 := Complex.norm_mul_exp_arg_mul_I (shiftAngle E δ y)
  rw [(hE.shift δ).norm_eq_one, h0] at h1
  simp at h1
  exact h h1.symm

theorem tubeAngle_mem (hE : IsCircleMap E) (hδ : δ ∈ Ioo 0 1) {p : Circle × N}
    (hp : p ∈ tubeSides hE δ) : tubeAngle E δ p ∈ tubeDomain (δ / 4) := by
  refine ⟨?_, ?_⟩
  · rw [tubeAngle_im]
    exact arg_shiftAngle_ne_zero hE hp.2
  · rw [tubeAngle_im, tubeAngle_re, Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe,
      div_one]
    refine hp.1.1.symm.imp_left fun h => (cos_lt_re_iff ((hE.shift δ).norm_eq_one _)
      ⟨by linarith [hδ.1], by linarith [hδ.2, Real.two_le_pi]⟩).1 h

variable {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {J : S × ℝ → N} {r : ℝ} {n : Fin 3 → S → ℝ}
  {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}
  (hE : IsCircleMap E) (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (h : IsProductCollar J r n u f v a b) (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  (hv : ∀ y, v y * v y = -1) {q : N → S}
  (hq : (∀ s, ∀ t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ), q (shiftCollar J δ (s, t)) = s) ∧
    ∀ x, |Complex.arg (shiftAngle E δ x)| < r - 2 * δ →
      shiftCollar J δ (q x, Complex.arg (shiftAngle E δ x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x)
  {γ : ℂ → ℂ} (hγ : IsTubePlane (δ / 4) γ)
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (hev : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
    (fun p => (Circle.exp p.1, p.2)) p)

/-- The map of the sides to the cylinder. -/
def sideMap (E : N → ℂ) (J : S × ℝ → N) (δ r : ℝ) (q : N → S) (γ : ℂ → ℂ) (p : Circle × N) :
    ℝ × N :=
  collarMap (shiftAngle E δ) (shiftCollar J δ) q (r - 2 * δ) γ (Complex.arg p.1, p.2)

include hγ in
theorem IsTubePlane.apply_add (w : ℂ) (k : ℤ) : γ (w + k * (2 * Real.pi)) = γ w := by
  have h : Function.Periodic γ (2 * Real.pi : ℂ) := hγ.periodic
  exact h.int_mul k w

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
include hγ in
/-- The map does not depend on the choice of the angle. -/
theorem sideMap_exp (p : ℝ × N) : sideMap E J δ r q γ (Circle.exp p.1, p.2) =
    collarMap (shiftAngle E δ) (shiftCollar J δ) q (r - 2 * δ) γ p := by
  have h1 : Circle.exp (Complex.arg (Circle.exp p.1)) = Circle.exp p.1 := Circle.exp_arg _
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  have h2 : timeAngle (shiftAngle E δ) (Complex.arg (Circle.exp p.1), p.2) =
      timeAngle (shiftAngle E δ) p + k * (2 * Real.pi) := by
    simp only [timeAngle, hk]
    push_cast
    ring
  simp only [sideMap, collarMap, h2, hγ.apply_add]

include hγ hδ hδr in
theorem IsTubePlane.abs_im_lt' {w : ℂ} (hw : w ∈ tubeDomain (δ / 4)) (h : |w.im| < r - 2 * δ) :
    |(γ w).im| < r - 2 * δ := by
  rcases lt_or_ge |w.im| (2 * (δ / 4)) with h1 | h1
  · exact (hγ.abs_im_lt hw h1).trans (by linarith [hδ.1])
  · rw [hγ.outer (by linarith [hδ.1])]
    simpa using h

include hE hJ hr h hδ hδr hv hq hγ hev in
theorem isPlaneAt_sideMap {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    IsPlaneAt e (cylinderFrame f) (v p.2)
      (complexMatrix (conj (p.1 : ℂ)) * planeDeriv γ (tubeAngle E δ p))
      (sideMap E J δ r q γ) p := by
  have hw := tubeAngle_mem hE hδ hp
  have h1 := (h.shift hJ hδ.1 (by linarith [hδ.1])).isPlaneAt_collarMap (hE.shift δ)
    (hJ.shift hE hr hδ.1 (by linarith [hδ.1])) (by linarith [hδ.1]) hq
    (γ := γ) (τ := Real.sin) (r' := 3 * (δ / 4) / 2) (by linarith [hδ.1]) (fun w => hγ.outer)
    (p := (Complex.arg p.1, p.2)) (fun h1 => hγ.abs_im_lt' hδ hδr hw ((tubeAngle_im p).symm ▸ h1))
    (hγ.contDiffAt hw.1)
  have h2 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      fun p : ℝ × N => (Circle.exp p.1, p.2) :=
    isLocalDiffeomorph_circleExp.prodMap (Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph
  have h3 : (Circle.exp (Complex.arg p.1), p.2) = p := Prod.ext (Circle.exp_arg p.1) rfl
  have h4 : complexMatrix (conj (p.1 : ℂ)) * complexMatrix (Circle.exp (Complex.arg p.1)) = 1 := by
    rw [Circle.exp_arg, ← complexMatrix_mul, mul_comm, Complex.mul_conj, Circle.normSq_coe,
      Complex.ofReal_one, complexMatrix_one]
  have h5 := IsPlaneAt.of_comp (k := sideMap E J δ r q γ) (hv p.2) (h2 (Complex.arg p.1, p.2))
    (hev (Complex.arg p.1, p.2)) h4 (h1.congr (.of_forall fun p => sideMap_exp hγ p))
  rw [h3] at h5
  exact h5

include hE hJ hr h hδ hδr hq hγ in
theorem apply_sideMap {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    shiftAngle E δ (sideMap E J δ r q γ p).2 =
        Complex.exp ((γ (tubeAngle E δ p)).im * Complex.I) ∧
      v (sideMap E J δ r q γ p).2 = v p.2 ∧ a (sideMap E J δ r q γ p).2 = a p.2 ∧
      b (sideMap E J δ r q γ p).2 = b p.2 := by
  have hw := tubeAngle_mem hE hδ hp
  exact (h.shift hJ hδ.1 (by linarith [hδ.1])).apply_collarMap (hE.shift δ)
    (hJ.shift hE hr hδ.1 (by linarith [hδ.1])) hq
    (γ := γ) (τ := Real.sin) (r' := 3 * (δ / 4) / 2) (by linarith [hδ.1]) (fun w => hγ.outer)
    (p := (Complex.arg p.1, p.2)) (fun h1 => hγ.abs_im_lt' hδ hδr hw ((tubeAngle_im p).symm ▸ h1))

include hδ hγ in
theorem im_tubePlane_mem {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    (γ (tubeAngle E δ p)).im ∈ Ioc (-Real.pi) Real.pi := by
  have hw := tubeAngle_mem hE hδ hp
  rcases lt_or_ge |(tubeAngle E δ p).im| (2 * (δ / 4)) with h1 | h1
  · have h2 := abs_lt.1 (hγ.abs_im_lt hw h1)
    exact ⟨by linarith [hδ.2, Real.two_le_pi], by linarith [hδ.2, Real.two_le_pi]⟩
  · rw [hγ.outer (by linarith [hδ.1])]
    have h2 := Complex.arg_mem_Ioc (shiftAngle E δ p.2)
    rw [← tubeAngle_im] at h2
    simpa using h2

include hE hJ hr h hδ hδr hq hγ in
theorem arg_sideMap {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    Complex.arg (shiftAngle E δ (sideMap E J δ r q γ p).2) = (γ (tubeAngle E δ p)).im := by
  rw [(apply_sideMap hE hJ hr h hδ hδr hq hγ hp).1, Complex.arg_exp_mul_I,
    toIocMod_eq_self Real.two_pi_pos]
  have h1 := im_tubePlane_mem hE hδ hγ hp
  exact ⟨h1.1, by linarith [h1.2]⟩

/-- The point of the covering over `y` next to the lower end if the angle of `y₀` is positive, and
next to the upper end otherwise. -/
def cutLift (hE : IsCircleMap E) (δ : ℝ) (y y₀ : N) : CyclicCover hE.toCircle :=
  CyclicCover.mk y (Complex.arg (shiftAngle E δ y) - 2 * δ +
    if 0 < Complex.arg (shiftAngle E δ y₀) then 0 else 2 * Real.pi) (by
      have h1 := Complex.norm_mul_exp_arg_mul_I (shiftAngle E δ y)
      rw [(hE.shift δ).norm_eq_one, Complex.ofReal_one, one_mul] at h1
      have h2 : Complex.exp ((if 0 < Complex.arg (shiftAngle E δ y₀) then 0 else 2 * Real.pi : ℝ) *
          Complex.I) = 1 := by
        split_ifs <;> simp
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2, mul_one, Complex.ofReal_sub, sub_mul,
        Complex.exp_sub, h1]
      refine (eq_div_iff (Complex.exp_ne_zero _)).2 ?_
      push_cast
      rfl)

/-- The map of the sides to the cut cylinder. -/
def sideLift (hE : IsCircleMap E) (J : S × ℝ → N) (δ r : ℝ) (q : N → S) (γ : ℂ → ℂ)
    (p : Circle × N) : ℝ × CyclicCover hE.toCircle :=
  ((sideMap E J δ r q γ p).1, cutLift hE δ (sideMap E J δ r q γ p).2 p.2)

include hJ hr h hδ hδr hv hq hγ hev in
theorem continuousAt_sideHeight {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    ContinuousAt (fun p => Complex.arg (shiftAngle E δ (sideMap E J δ r q γ p).2) - 2 * δ +
      if 0 < Complex.arg (shiftAngle E δ p.2) then 0 else 2 * Real.pi) p := by
  have hw := tubeAngle_mem hE hδ hp
  have hs := (isPlaneAt_sideMap hE hJ hr h hδ hδr hv hq hγ hev hp).contMDiffAt.continuousAt
  have hc := (hE.shift δ).contMDiff.continuous
  have h0 := arg_shiftAngle_ne_zero hE hp.2
  rcases lt_or_ge |(tubeAngle E δ p).im| (2 * (δ / 4)) with h1 | h1
  · have h2 : Complex.arg (shiftAngle E δ p.2) ≠ Real.pi := fun h2 => by
      rw [tubeAngle_im, h2, abs_of_pos Real.pi_pos] at h1
      linarith [hδ.2, Real.two_le_pi]
    have h3 : ContinuousAt (fun p : Circle × N => Complex.arg (shiftAngle E δ p.2)) p :=
      ContinuousAt.comp (g := Complex.arg) (f := fun p : Circle × N => shiftAngle E δ p.2)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h2, fun h3 => h0 (by
          rw [h3, Complex.arg_zero])⟩)) (hc.comp continuous_snd).continuousAt
    have h4 := arg_sideMap hE hJ hr h hδ hδr hq hγ hp
    have h5 := abs_lt.1 (hγ.abs_im_lt hw h1)
    have h6 : ContinuousAt (fun p => Complex.arg (shiftAngle E δ (sideMap E J δ r q γ p).2)) p :=
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨fun h6 => by
        rw [h4] at h6
        linarith [hδ.2, Real.two_le_pi], norm_ne_zero_iff.1 (by
          rw [(hE.shift δ).norm_eq_one]
          exact one_ne_zero)⟩)).comp ((hc.comp continuous_snd).continuousAt.comp hs)
    refine (h6.sub continuousAt_const).add ?_
    rcases lt_or_gt_of_ne h0 with h7 | h7
    · exact (continuousAt_const (y := 2 * Real.pi)).congr ((h3.eventually_lt_const h7).mono
        fun p' h => (if_neg h.not_gt).symm)
    · exact (continuousAt_const (y := 0)).congr ((h3.eventually_const_lt h7).mono
        fun p' h => (if_pos h).symm)
  · have h2 : ContinuousAt (fun p : Circle × N =>
        Real.pi + Complex.arg (-shiftAngle E δ p.2) - 2 * δ) p := by
      refine (continuousAt_const.add ?_).sub continuousAt_const
      refine (Complex.continuousAt_arg ?_).comp (hc.comp continuous_snd).neg.continuousAt
      exact neg_mem_slitPlane ((hE.shift δ).norm_eq_one _) hp.2
    have h3 : IsOpen {p : Circle × N | 3 * (δ / 4) / 2 < |(tubeAngle E δ p).im|} := by
      have h4 : {p : Circle × N | 3 * (δ / 4) / 2 < |(tubeAngle E δ p).im|} =
          {p | (shiftAngle E δ p.2).re < Real.cos (3 * (δ / 4) / 2)} := by
        ext p
        rw [mem_ofPred_eq, tubeAngle_im]
        exact (re_lt_cos_iff ((hE.shift δ).norm_eq_one _) ⟨by linarith [hδ.1],
          by linarith [hδ.2, Real.two_le_pi]⟩).symm
      rw [h4]
      exact isOpen_lt (Complex.continuous_re.comp (hc.comp continuous_snd)) continuous_const
    have h4 : 3 * (δ / 4) / 2 < |(tubeAngle E δ p).im| := by linarith [hδ.1]
    refine h2.congr ?_
    filter_upwards [(tubeSides hE δ).isOpen.mem_nhds hp, h3.mem_nhds h4] with p' hp' h4
    have h5 := arg_sideMap hE hJ hr h hδ hδr hq hγ hp'
    rw [hγ.outer h4] at h5
    simp at h5
    rw [h5, tubeAngle_im, pi_add_arg_neg ((hE.shift δ).norm_eq_one _)
      (arg_shiftAngle_ne_zero hE hp'.2)]
    ring

include hJ hr h hδ hδr hv hq hγ hev in
theorem isPlaneAt_sideLift [IsManifold (𝓡 3) ∞ N] {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    IsPlaneAt e (cylinderFrame (CyclicCover.liftFrame hE.toCircle f)) (v p.2)
      (complexMatrix (conj (p.1 : ℂ)) * planeDeriv γ (tubeAngle E δ p))
      (sideLift hE J δ r q γ) p :=
  (isPlaneAt_sideMap hE hJ hr h hδ hδr hv hq hγ hev hp).lift
    (continuousAt_sideHeight hE hJ hr h hδ hδr hv hq hγ hev hp)
      (.of_forall fun _ => ⟨rfl, rfl, rfl⟩)

include hJ hr h hδ hδr hq hγ in
theorem height_sideLift {p : Circle × N} (hp : p ∈ tubeSides hE δ) :
    CyclicCover.height (sideLift hE J δ r q γ p).2 = (γ (tubeAngle E δ p)).im - 2 * δ +
      if 0 < (tubeAngle E δ p).im then 0 else 2 * Real.pi := by
  rw [← arg_sideMap hE hJ hr h hδ hδr hq hγ hp, tubeAngle_im]
  rfl

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
theorem sideMap_fst (p : Circle × N) :
    (sideMap E J δ r q γ p).1 = (γ (tubeAngle E δ p)).re := rfl

include hJ hr h hδ hδr hq hγ in
/-- The map is injective. -/
theorem injOn_sideLift : InjOn (sideLift hE J δ r q γ) (tubeSides hE δ) := by
  intro p hp p' hp' hpp
  have hw := tubeAngle_mem hE hδ hp
  have hw' := tubeAngle_mem hE hδ hp'
  have h1 := congrArg (fun x => CyclicCover.height x.2) hpp
  simp only [height_sideLift hE hJ hr h hδ hδr hq hγ hp,
    height_sideLift hE hJ hr h hδ hδr hq hγ hp'] at h1
  have h2 : (γ (tubeAngle E δ p)).re = (γ (tubeAngle E δ p')).re := congrArg Prod.fst hpp
  have h3 := im_tubePlane_mem hE hδ hγ hp
  have h4 := im_tubePlane_mem hE hδ hγ hp'
  have h5 : 0 < (tubeAngle E δ p).im * (tubeAngle E δ p').im ∧
      (γ (tubeAngle E δ p)).im = (γ (tubeAngle E δ p')).im := by
    rcases lt_or_gt_of_ne hw.1 with h5 | h5 <;> rcases lt_or_gt_of_ne hw'.1 with h6 | h6
    · rw [if_neg h5.not_gt, if_neg h6.not_gt] at h1
      exact ⟨mul_pos_of_neg_of_neg h5 h6, by linarith⟩
    · rw [if_neg h5.not_gt, if_pos h6] at h1
      linarith [h3.1, h4.2]
    · rw [if_pos h5, if_neg h6.not_gt] at h1
      linarith [h3.2, h4.1]
    · rw [if_pos h5, if_pos h6] at h1
      exact ⟨mul_pos h5 h6, by linarith⟩
  obtain ⟨h6, h7⟩ := hγ.injective hw hw' h5.1 (Complex.ext h2 h5.2)
  rw [tubeAngle_re, tubeAngle_re, Circle.exp_arg, Circle.exp_arg] at h6
  refine Prod.ext h6 ?_
  rw [tubeAngle_im, tubeAngle_im] at h7
  have h8 : sideMap E J δ r q γ p = sideMap E J δ r q γ p' :=
    Prod.ext h2 (congrArg (fun x : ℝ × CyclicCover hE.toCircle => CyclicCover.proj x.2) hpp)
  exact (hJ.shift hE hr hδ.1 (by linarith [hδ.1])).eq_of_collarMap_eq hq (γ := γ) (τ := Real.sin)
    (r' := 3 * (δ / 4) / 2) (by linarith [hδ.1]) (fun w => hγ.outer)
    (p := (Complex.arg p.1, p.2)) (p' := (Complex.arg p'.1, p'.2))
    (fun h1 => hγ.abs_im_lt' hδ hδr hw ((tubeAngle_im p).symm ▸ h1))
    (fun h1 => hγ.abs_im_lt' hδ hδr hw' ((tubeAngle_im p').symm ▸ h1)) h8 h7

end FurtherProofs.PropertyP
