import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold3.OrientedSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Moving a meridian onto the core inside a punctured tube

Let `T` be a tube and `k` an integer.  The punctured `j`-th solid torus of `T` has the coordinates
`(a, ζ) ↦ T j (im ζ, exp (re ζ + (k im ζ - a) i))`: up to periods they exchange the two circle
directions, the disc coordinate being `exp ζ`.  A map `φ` of the plane then moves the punctured
torus by `(a, exp ζ) ↦ (a, φ (exp ζ))`.

## Main results

* `Knot.Tube.puncture`, `Knot.Tube.shiftMap`: the coordinates and the map.
* `Knot.Tube.injOn_shiftMap`, `Knot.Tube.image_shiftMap`: injectivity and image.
* `Knot.Tube.contMDiffAt_shiftMap`, `Knot.Tube.preservesAt_shiftMap`: it is smooth and preserves
  orientation where its value is off the link.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff Topology
open Filter Set

noncomputable section

namespace Knot.Tube

open Manifold3 (angleChange expCoord stdOrientationRealComplex)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {n : ℕ} {L : Link (𝓡 3) Y n} (T : Tube L) (j : Fin n) (k : ℤ)
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- The coordinates of the punctured solid torus in which the disc is run along the component. -/
def puncture (x : ℝ × ℂ) : Y :=
  T j (expCoord (angleChange 0 1 (-1) k x))

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The coordinates of the punctured torus in terms of the tube. -/
theorem puncture_apply (a : ℝ) (ζ : ℂ) : T.puncture j k (a, ζ) =
    T j (ζ.im, Complex.exp ((ζ.re : ℂ) + (((k : ℝ) * ζ.im - a : ℝ) : ℂ) * Complex.I)) := by
  simp [puncture, expCoord, Manifold3.angleChange_apply, sub_eq_add_neg]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Points with the coordinates written out. -/
theorem apply_exp_eq_puncture (t u θ : ℝ) :
    T j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      T.puncture j k ((k : ℝ) * t - θ, (u : ℂ) + (t : ℂ) * Complex.I) := by
  rw [puncture_apply]
  simp

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Every point off the core has coordinates. -/
theorem exists_puncture_eq (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    ∃ x : ℝ × ℂ, T.puncture j k x = T j (t, w) ∧ ‖Complex.exp x.2‖ = ‖w‖ := by
  refine ⟨((k : ℝ) * t - w.arg, (Real.log ‖w‖ : ℂ) + (t : ℂ) * Complex.I), ?_, ?_⟩
  · rw [← apply_exp_eq_puncture, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log (norm_pos_iff.2 hw), Complex.norm_mul_exp_arg_mul_I]
  · simp [Complex.norm_exp, Real.exp_log (norm_pos_iff.2 hw)]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Two pairs of coordinates name the same point when the disc coordinates agree and the others
differ by a multiple of the period. -/
theorem puncture_eq_iff {x y : ℝ × ℂ} : T.puncture j k x = T.puncture j k y ↔
    Complex.exp x.2 = Complex.exp y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m * (2 * Real.pi) := by
  obtain ⟨a, ζ⟩ := x
  obtain ⟨a', ζ'⟩ := y
  rw [puncture_apply, puncture_apply, T.apply_eq_iff]
  simp only [true_and, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨⟨m, hm⟩, l, hl⟩
    have hre := congrArg Complex.re hm
    have him := congrArg Complex.im hm
    simp at hre him
    refine ⟨⟨l, Complex.ext (by simpa using hre) (by simp; linarith)⟩, k * l - m, ?_⟩
    push_cast
    rw [show ζ.im = ζ'.im + l * (2 * Real.pi) by linarith] at him
    linarith
  · rintro ⟨⟨l, hl⟩, m, hm⟩
    have hre := congrArg Complex.re hl
    have him := congrArg Complex.im hl
    simp at hre him
    refine ⟨⟨k * l - m, Complex.ext (by simpa using hre) ?_⟩, l, by linarith⟩
    simp
    rw [show ζ.im = ζ'.im + l * (2 * Real.pi) by linarith]
    linarith

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The punctured torus misses the link. -/
theorem puncture_mem_complement (x : ℝ × ℂ) : T.puncture j k x ∈ L.complement :=
  T.mem_complement j _ (Complex.exp_ne_zero _)

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The punctured torus misses the other tubes. -/
theorem puncture_ne {i : Fin n} (h : i ≠ j) (x z : ℝ × ℂ) : T.puncture j k x ≠ T i z :=
  fun e => h (T.injective (s := (expCoord (angleChange 0 1 (-1) k x)).1)
    (w := (expCoord (angleChange 0 1 (-1) k x)).2) (t := z.1) (w' := z.2) e).1.symm

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The coordinates of the punctured torus are smooth. -/
theorem contMDiff_puncture : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T.puncture j k) := by
  have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => expCoord (angleChange 0 1 (-1) k x) :=
    (contDiff_fst.prodMk
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp contDiff_snd)).comp
      (angleChange 0 1 (-1) k).contDiff
  exact (T.contMDiff_self j).comp h.contMDiff

omit [T2Space Y] in
/-- The coordinates of the punctured torus preserve orientation. -/
theorem preservesAt_puncture (hT : T.PreservesOrientation oY) (x : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oY
      (T.puncture j k) x := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (angleChange 0 1 (-1) k) x :=
    (angleChange 0 1 (-1) k).differentiableAt.mdifferentiableAt
  have hE : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord y := fun y =>
    (Manifold3.hasFDerivAt_expCoord y).differentiableAt.mdifferentiableAt
  refine (hT j (expCoord (angleChange 0 1 (-1) k x))).comp (g := T j) (f := fun y => expCoord (angleChange 0 1 (-1) k y))
    ?_ ((T.contMDiff_self j).mdifferentiableAt (by simp)) ((hE _).comp x hA)
  exact (Manifold3.preservesAt_expCoord _).comp (g := expCoord) (f := angleChange 0 1 (-1) k)
    (Manifold3.preservesAt_angleChange (by norm_num) x) (hE _) hA

open scoped Classical in
/-- The map that moves the disc coordinate of the punctured torus by `φ` and is the identity
elsewhere. -/
def shiftMap (φ : ℂ → ℂ) (x : Y) : Y :=
  if h : ∃ p, T.puncture j k p = x then
    T.puncture j k (h.choose.1, Complex.log (φ (Complex.exp h.choose.2)))
  else x

variable {φ : ℂ → ℂ}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The shift applies the plane map to the disc coordinate. -/
theorem shiftMap_puncture {a : ℝ} {ζ ζ' : ℂ} (h : Complex.exp ζ' = φ (Complex.exp ζ)) :
    T.shiftMap j k φ (T.puncture j k (a, ζ)) = T.puncture j k (a, ζ') := by
  have hex : ∃ p, T.puncture j k p = T.puncture j k (a, ζ) := ⟨_, rfl⟩
  rw [shiftMap, dif_pos hex]
  obtain ⟨h1, h2⟩ := (T.puncture_eq_iff j k).1 hex.choose_spec
  refine (T.puncture_eq_iff j k).2 ⟨?_, h2⟩
  rw [h1, ← h, Complex.exp_log (Complex.exp_ne_zero _)]

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The shift fixes the points outside the punctured torus. -/
theorem shiftMap_of_forall_ne {x : Y} (h : ∀ p, T.puncture j k p ≠ x) :
    T.shiftMap j k φ x = x :=
  dif_neg fun ⟨p, hp⟩ => h p hp

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The shift fixes the other tubes. -/
theorem shiftMap_apply_of_ne {i : Fin n} (h : i ≠ j) (z : ℝ × ℂ) :
    T.shiftMap j k φ (T i z) = T i z :=
  T.shiftMap_of_forall_ne j k fun p => T.puncture_ne j k h p z

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The shift fixes the tube where the plane map is the identity. -/
theorem shiftMap_apply_of_le {R : ℝ} (hφ : ∀ w, R ≤ ‖w‖ → φ w = w) {t : ℝ} {w : ℂ}
    (hw : R ≤ ‖w‖) : T.shiftMap j k φ (T j (t, w)) = T j (t, w) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · refine T.shiftMap_of_forall_ne j k fun p hp => ?_
    exact Complex.exp_ne_zero _ (T.injective hp).2.1
  · obtain ⟨x, hx, hn⟩ := T.exists_puncture_eq j k t hw0
    rw [← hx]
    exact T.shiftMap_puncture j k (hφ _ (hn ▸ hw)).symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Off the points sent to the core the value is off the link. -/
theorem shiftMap_mem_complement {x : Y} (hx : x ∈ L.complement) :
    T.shiftMap j k φ x ∈ L.complement := by
  by_cases h : ∃ p, T.puncture j k p = x
  · rw [shiftMap, dif_pos h]
    exact T.puncture_mem_complement j k _
  · rwa [shiftMap, dif_neg h]

/-- The points which the map does not send to the core. -/
def shiftDomain (φ : ℂ → ℂ) : Set Y :=
  {x | x ∈ L.complement ∧ ∀ p, T.puncture j k p = x → φ (Complex.exp p.2) ≠ 0}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The shift is injective on its domain. -/
theorem injOn_shiftMap (hφ : Function.Injective φ) :
    InjOn (T.shiftMap j k φ) (T.shiftDomain j k φ) := by
  intro x hx y hy hxy
  by_cases h : ∃ p, T.puncture j k p = x <;> by_cases h' : ∃ p, T.puncture j k p = y
  · obtain ⟨⟨a, ζ⟩, rfl⟩ := h
    obtain ⟨⟨b, η⟩, rfl⟩ := h'
    rw [T.shiftMap_puncture j k (Complex.exp_log (hx.2 _ rfl)),
      T.shiftMap_puncture j k (Complex.exp_log (hy.2 _ rfl)), puncture_eq_iff,
      Complex.exp_log (hx.2 _ rfl), Complex.exp_log (hy.2 _ rfl)] at hxy
    exact (T.puncture_eq_iff j k).2 ⟨hφ hxy.1, hxy.2⟩
  · obtain ⟨⟨a, ζ⟩, rfl⟩ := h
    rw [T.shiftMap_puncture j k (Complex.exp_log (hx.2 _ rfl)),
      T.shiftMap_of_forall_ne j k fun p hp => h' ⟨p, hp⟩] at hxy
    exact absurd ⟨_, hxy⟩ h'
  · obtain ⟨⟨b, η⟩, rfl⟩ := h'
    rw [T.shiftMap_puncture j k (Complex.exp_log (hy.2 _ rfl)),
      T.shiftMap_of_forall_ne j k fun p hp => h ⟨p, hp⟩] at hxy
    exact absurd ⟨_, hxy.symm⟩ h
  · rwa [T.shiftMap_of_forall_ne j k fun p hp => h ⟨p, hp⟩,
      T.shiftMap_of_forall_ne j k fun p hp => h' ⟨p, hp⟩] at hxy

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The image of the shift is the complement of the link less the moved core. -/
theorem image_shiftMap (hφ : Function.Bijective φ) :
    T.shiftMap j k φ '' T.shiftDomain j k φ =
      {y | y ∈ L.complement ∧ ∀ p, T.puncture j k p = y → Complex.exp p.2 ≠ φ 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨T.shiftMap_mem_complement j k hx.1, fun p hp hp0 => ?_⟩
    by_cases h : ∃ q, T.puncture j k q = x
    · obtain ⟨⟨a, ζ⟩, rfl⟩ := h
      rw [T.shiftMap_puncture j k (Complex.exp_log (hx.2 _ rfl))] at hp
      have h1 := ((T.puncture_eq_iff j k).1 hp).1
      rw [Complex.exp_log (hx.2 _ rfl), hp0] at h1
      exact Complex.exp_ne_zero ζ (hφ.1 h1).symm
    · rw [T.shiftMap_of_forall_ne j k fun q hq => h ⟨q, hq⟩] at hp
      exact h ⟨p, hp⟩
  · rintro ⟨hy, hy'⟩
    by_cases h : ∃ q, T.puncture j k q = y
    · obtain ⟨⟨a, ζ⟩, rfl⟩ := h
      obtain ⟨v, hv⟩ := hφ.2 (Complex.exp ζ)
      have hv0 : v ≠ 0 := fun e => hy' _ rfl (by rw [← hv, e])
      refine ⟨T.puncture j k (a, Complex.log v), ⟨T.puncture_mem_complement j k _, fun p hp => ?_⟩,
        T.shiftMap_puncture j k (by rw [Complex.exp_log hv0, hv])⟩
      rw [((T.puncture_eq_iff j k).1 hp).1, Complex.exp_log hv0, hv]
      exact Complex.exp_ne_zero _
    · exact ⟨y, ⟨hy, fun p hp => absurd ⟨p, hp⟩ h⟩,
        T.shiftMap_of_forall_ne j k fun p hp => h ⟨p, hp⟩⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Near a point outside the solid torus the map is the identity. -/
theorem shiftMap_eventuallyEq_id {R : ℝ} (hφ : ∀ w, R ≤ ‖w‖ → φ w = w) {x : Y}
    (hx : ∀ z, T j z ≠ x) : T.shiftMap j k φ =ᶠ[𝓝 x] id := by
  set C : Set Y := (fun v : Circle × ℂ => T j (((1 : ℤ) : ℝ) * Complex.arg (v.1 : ℂ), v.2)) ''
    (univ ×ˢ Metric.closedBall 0 R)
  have hC : IsClosed C :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (T.continuous_apply_int_mul_arg j 1)).isClosed
  have hxC : x ∈ Cᶜ := fun ⟨_, _, hv⟩ => hx _ hv
  filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
  by_cases h : ∃ t w, T j (t, w) = y
  · obtain ⟨t, w, rfl⟩ := h
    refine T.shiftMap_apply_of_le j k hφ (not_lt.1 fun hw => hy ⟨(Circle.exp t, w), ⟨trivial, ?_⟩, ?_⟩)
    · simpa using hw.le
    · simpa using T.apply_arg_exp j t w
  · exact T.shiftMap_of_forall_ne j k fun p hp => h ⟨_, _, hp⟩

omit [T2Space Y] in
/-- At a point of the punctured torus the map is, in the coordinates, `(a, ζ) ↦ (a, F ζ)`. -/
theorem exists_lift (hT : T.PreservesOrientation oY) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ w, 0 < (fderiv ℝ φ w).det) {p : ℝ × ℂ} (hp : φ (Complex.exp p.2) ≠ 0) :
    ∃ G : ℝ × ℂ → Y, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G p ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt oY G p ∧
      T.shiftMap j k φ ∘ T.puncture j k =ᶠ[𝓝 p] G := by
  set c := φ (Complex.exp p.2) with hc
  set F : ℂ → ℂ := fun ζ => Complex.log (φ (Complex.exp ζ) / c) + Complex.log c
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have hφe : ContDiff ℝ ∞ fun ζ => φ (Complex.exp ζ) := hφs.comp hexp
  have hFs : ContDiffAt ℝ ∞ F p.2 := by
    refine ContDiffAt.add ?_ contDiffAt_const
    refine ContDiffAt.comp (g := Complex.log) p.2 ?_ (hφe.contDiffAt.div_const c)
    refine (Complex.contDiffAt_log ?_).restrict_scalars ℝ
    rw [← hc, div_self hp]
    exact Complex.one_mem_slitPlane
  have hev : ∀ᶠ ζ in 𝓝 p.2, φ (Complex.exp ζ) ≠ 0 := hφe.continuous.continuousAt.eventually_ne hp
  have hFe : ∀ᶠ ζ in 𝓝 p.2, Complex.exp (F ζ) = φ (Complex.exp ζ) := hev.mono fun ζ hζ => by
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hζ hp), Complex.exp_log hp,
      div_mul_cancel₀ _ hp]
  set G₀ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, F q.2)
  have hG₀ : ContDiffAt ℝ ∞ G₀ p := contDiffAt_fst.prodMk (hFs.comp p contDiffAt_snd)
  have hsnd : Tendsto Prod.snd (𝓝 p) (𝓝 p.2) := continuous_snd.continuousAt
  have hG₀o : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) G₀ p := by
    have hE : ∀ y, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord y := fun y =>
      (Manifold3.hasFDerivAt_expCoord y).differentiableAt.mdifferentiableAt
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := expCoord)
      (Manifold3.preservesAt_expCoord (G₀ p)) ?_ (hE _)
      (hG₀.differentiableAt (by simp)).mdifferentiableAt
    set P₀ : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, φ q.2)
    have hd : HasFDerivAt P₀ ((ContinuousLinearMap.id ℝ ℝ).prodMap
        (fderiv ℝ φ (expCoord p).2)) (expCoord p) :=
      (hasFDerivAt_id (expCoord p).1).prodMap (expCoord p)
        ((hφs.differentiable (by simp)) _).hasFDerivAt
    have hP₀ : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) P₀ (expCoord p) := by
      refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      rw [hd.fderiv]
      change 0 < LinearMap.det _
      rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
        LinearMap.det_id, one_mul]
      exact hφd _
    refine (hP₀.comp (g := P₀) (f := expCoord) (Manifold3.preservesAt_expCoord p)
      hd.differentiableAt.mdifferentiableAt (hE _)).congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually hFe] with q hq
    exact Prod.ext rfl hq.symm
  refine ⟨T.puncture j k ∘ G₀, ((T.contMDiff_puncture j k) _).comp p hG₀.contMDiffAt,
    (T.preservesAt_puncture j k hT (G₀ p)).comp hG₀o
      (((T.contMDiff_puncture j k) _).mdifferentiableAt (by simp))
      (hG₀.contMDiffAt.mdifferentiableAt (by simp)), ?_⟩
  filter_upwards [hsnd.eventually hFe] with q hq
  exact T.shiftMap_puncture j k hq

/-- The shift is smooth on its domain. -/
theorem contMDiffAt_shiftMap (hT : T.PreservesOrientation oY) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ w, 0 < (fderiv ℝ φ w).det) {R : ℝ} (hφR : ∀ w, R ≤ ‖w‖ → φ w = w) {x : Y}
    (hx : x ∈ T.shiftDomain j k φ) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (T.shiftMap j k φ) x := by
  by_cases h : ∃ p, T.puncture j k p = x
  · obtain ⟨p, rfl⟩ := h
    obtain ⟨G, hG, -, hev⟩ := T.exists_lift j k hT hφs hφd (hx.2 p rfl)
    obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((T.contMDiff_puncture j k) p)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (T.preservesAt_puncture j k hT p))
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (G ∘ g) (T.puncture j k p) :=
      ContMDiffAt.comp _ (hg1.symm ▸ hG) hg2
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Tendsto g (𝓝 (T.puncture j k p)) (𝓝 p) := by
      have := hg2.continuousAt
      rwa [ContinuousAt, hg1] at this
    filter_upwards [hg3, h2.eventually hev] with y hy hy'
    exact (congrArg (T.shiftMap j k φ) hy.symm).trans hy'
  · refine contMDiffAt_id.congr_of_eventuallyEq (T.shiftMap_eventuallyEq_id j k hφR ?_)
    rintro ⟨t, w⟩ hz
    rcases eq_or_ne w 0 with rfl | hw
    · exact (Link.mem_complement _ _).1 hx.1 j t ((T.core j t).symm.trans hz)
    · obtain ⟨q, hq, -⟩ := T.exists_puncture_eq j k t hw
      exact h ⟨q, hq.trans hz⟩

/-- The shift preserves orientation on its domain. -/
theorem preservesAt_shiftMap (hT : T.PreservesOrientation oY) (hφs : ContDiff ℝ ∞ φ)
    (hφd : ∀ w, 0 < (fderiv ℝ φ w).det) {R : ℝ} (hφR : ∀ w, R ≤ ‖w‖ → φ w = w) {x : Y}
    (hx : x ∈ T.shiftDomain j k φ) : oY.PreservesAt oY (T.shiftMap j k φ) x := by
  have hs := T.contMDiffAt_shiftMap j k hT hφs hφd hφR hx
  by_cases h : ∃ p, T.puncture j k p = x
  · obtain ⟨p, rfl⟩ := h
    obtain ⟨G, -, hG, hev⟩ := T.exists_lift j k hT hφs hφd (hx.2 p rfl)
    exact Manifold.Orientation.PreservesAt.of_comp_right (T.preservesAt_puncture j k hT p)
      (hG.congr_of_eventuallyEq hev.symm) (hs.mdifferentiableAt (by simp))
      (((T.contMDiff_puncture j k) p).mdifferentiableAt (by simp))
  · refine (oY.preservesAt_id x).congr_of_eventuallyEq
      (T.shiftMap_eventuallyEq_id j k hφR ?_).symm
    rintro ⟨t, w⟩ hz
    rcases eq_or_ne w 0 with rfl | hw
    · exact (Link.mem_complement _ _).1 hx.1 j t ((T.core j t).symm.trans hz)
    · obtain ⟨q, hq, -⟩ := T.exists_puncture_eq j k t hw
      exact h ⟨q, hq.trans hz⟩

end Knot.Tube

end
