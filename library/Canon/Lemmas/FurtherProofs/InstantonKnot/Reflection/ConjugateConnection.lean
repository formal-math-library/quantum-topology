/-
Complex conjugation keeps the standard connection of the odd bundle on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Conjugate
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Images
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Isotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude

/-!
# Complex conjugation and the standard connection

Complex conjugation of the homogeneous coordinates of the projective plane has a lift to the odd
bundle.  It keeps the standard connection.

## Main definition

* `FurtherProofs.InstantonKnot.latitudeVector`: unit vectors of the lines.

## Main results

* `FurtherProofs.InstantonKnot.turn_planeLift`: the lift in the gauges.
* `FurtherProofs.InstantonKnot.shift_conjugate`: it keeps the connection.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate InnerProductSpace
open Set Filter Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : N} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- A map of bundles keeps the connection if it is constant in gauges whose potentials
correspond. -/
private theorem IsBundleMap.eq_zero (h : IsBundleMap F' F j U B b) (hx : x ∈ j.source)
    {k : T.Index} {l : T'.Index} (hk : j x ∈ T.source k) (hl : x ∈ T'.source l)
    {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hL : ∀ᶠ y in 𝓝 x, ∀ v, F.turn k (j y) (U y v) = L (F'.turn l y v))
    (hform : ∀ i v, L (F'.form l i x v) = ∑ m, B x i m • F.form k m (j x) (L v)) : b x = 0 := by
  refine PiLp.ext fun i => eq_zero_of_forall_lie (h.re_eq_zero x i) fun v => ?_
  set c := F'.turn l x v with hc
  set φ : M → ℍ[ℝ] := fun z => (F.turn k z).symm (L c)
  have h1 : F.read k φ = fun _ => L c := funext fun z => (F.turn k z).apply_symm_apply _
  have h2 : F.IsSmoothAt φ (j x) := (MetricBundle.isSmoothAt_iff hk).2 (h1 ▸ contMDiffAt_const)
  have h3 : (fun y => (U y).symm (φ (j y))) =ᶠ[𝓝 x] fun y => (F'.turn l y).symm c := by
    filter_upwards [hL] with y hy
    rw [LinearIsometryEquiv.symm_apply_eq, LinearIsometryEquiv.symm_apply_eq, hy,
      LinearIsometryEquiv.apply_symm_apply]
  have h4 : F'.read l (fun y => (F'.turn l y).symm c) = fun _ => c :=
    funext fun y => (F'.turn l y).apply_symm_apply c
  have h5 := h.deriv_comp i hx h2.isDiffAt
  rw [MetricBundle.deriv_congr_of_eventuallyEq h3, h3.eq_of_nhds, hc,
    LinearIsometryEquiv.symm_apply_apply] at h5
  have h6 := MetricBundle.turn_deriv hl ((MetricBundle.isSmoothAt_iff hl).2 (h4 ▸
    contMDiffAt_const) : F'.IsSmoothAt (fun y => (F'.turn l y).symm c) x).isDiffAt i
  have h7 (m : Fin n) := MetricBundle.turn_deriv hk h2.isDiffAt m
  simp only [h1, h4, frameDeriv_fun_const, zero_add] at h6 h7
  have h8 : U x (F'.deriv i (fun y => (F'.turn l y).symm c) x) =
      ∑ m, B x i m • F.deriv m φ (j x) := by
    refine (F.turn k (j x)).injective ?_
    simp only [hL.self_of_nhds, h6, hform, map_sum, map_smul, h7]
  rw [← hc, ← h8, LinearIsometryEquiv.symm_apply_apply] at h5
  exact sub_eq_self.1 h5.symm

end QuaternionBundle

/-- Maps which are covered by antiunitary maps reverse the potentials of the lines. -/
private theorem sum_mul_rate {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W] {n : ℕ}
    {B : ProjectiveBasis ℂ W n} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (C : ProjectiveCover B I M) (T : MetricFrame I M n)
    {J : W →L[ℝ] W} (hJ : ∀ v w, ⟪J v, J w⟫_ℂ = conj ⟪v, w⟫_ℂ) {f : M → M} {x : M}
    (hf : MDifferentiableAt I I f x) {k l : C.Index} (hk : x ∈ C.source k) (hl : f x ∈ C.source l)
    (h : (fun y => C.lift l (f y) B.point) =ᶠ[𝓝 x] fun y => J (C.lift k y B.point)) (i : Fin n) :
    ∑ j, T.derivMatrix T f x i j * C.rate T.frame l j (f x) = -C.rate T.frame k i x := by
  have h2 : J (C.pointDeriv k x (T.frame i x)) =
      ∑ j, T.derivMatrix T f x i j • C.pointDeriv l (f x) (T.frame j (f x)) :=
    (ProjectiveCover.map_pointDeriv hf hk hl h _).trans
      ((congrArg (C.pointDeriv l (f x)) (T.mfderiv_frame_eq_sum T f x i)).trans
        ((map_sum (C.pointDeriv l (f x)) _ _).trans
          (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)))
  have h3 := congrArg Complex.im (hJ (C.lift k x B.point) (C.pointDeriv k x (T.frame i x)))
  rw [Complex.conj_im, h2, ← h.eq_of_nhds, inner_sum, Complex.im_sum] at h3
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h3
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
  exact (Complex.im_ofReal_mul _ _).symm

/-- A unit vector of the line which is a point of the projective plane. -/
def latitudeVector (x : ProjectivePlane) : Fin 3 → ℂ :=
  (latitudeCover.lift ((latitudeCover.toFrameCover (by simp)).first x) x planeBasis.point).ofLp

/-- The unit vector of a gauge, from one with a positive coordinate. -/
private theorem phase_mul_direction {l : latitudeCover.Index} {y : ProjectivePlane} {a : Fin 3}
    (hy : y ∈ latitudeCover.source l) (ha : latitudeVector y a ≠ 0) :
    latitudeCover.phase (by simp) l y * (direction (latitudeVector y a))⁻¹ =
      (direction (latitudeCover.lift l y planeBasis.point a))⁻¹ := by
  have h1 : latitudeVector y a = latitudeCover.change l _ y *
      latitudeCover.lift l y planeBasis.point a :=
    congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v a) (ProjectiveCover.lift_point_eq_change hy
      ((latitudeCover.toFrameCover (by simp)).mem_source_first y))
  rw [h1] at ha ⊢
  rw [direction_circle_mul _ (right_ne_zero_of_mul ha), ProjectiveCover.phase_of_mem hy, mul_inv,
    mul_inv_cancel_left]

/-- **The lift in the gauges** is a half turn. -/
theorem turn_planeLift (hs : ∀ p, ProjectsOnto (Circuit.tautological p) (latitudeVector p))
    (k : Fin 3) {i : Fin 3} {y : ProjectivePlane} (hy : y ∈ ProjectivePlane.affine i) (v : ℍ[ℝ]) :
    latitudeBundle.turn (some i) (Circuit.conjugate y)
      (Circuit.planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector k (Circuit.phase 0) y v) =
        axisTurn (Circuit.phase 0 0) (latitudeBundle.turn (some i) y v) := by
  have h0 (s : ℝ) : Circuit.phase 0 s = Circuit.phase 0 0 :=
    Subtype.ext ((Circuit.phase_zero s).trans (Circuit.phase_zero 0).symm)
  obtain ⟨a, ha, h1⟩ : ∃ a, y ∈ ProjectivePlane.affine a ∧
      Circuit.planeLift (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector k (Circuit.phase 0) y =
        axisMap (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector a (Circuit.phase 0 0) y
          (Circuit.conjugate y) := by
    refine ⟨_, ?_, congrArg₂ (axisMap _ _ _ · _ ·) (h0 _)
      (Circuit.planeTurn_eq_conjugate (Circuit.phase_zero _))⟩
    split_ifs with h
    exacts [h, (ProjectivePlane.exists_mem_affine y).choose_spec]
  have h2 {p : ProjectivePlane} (hp : p ∈ ProjectivePlane.affine a) : latitudeVector p a ≠ 0 := by
    refine (hs p).ne_zero fun h => Circuit.share_ne_zero_iff.2 hp ?_
    show (Circuit.tautological p a a).re = 0
    rw [h, Complex.zero_re]
  obtain ⟨v, rfl⟩ := (lineCoordinate (fun _ => .refl ℝ ℍ[ℝ]) latitudeVector a y).surjective v
  rw [h1, axisMap_lineCoordinate]
  show lineTurn (latitudeCover.phase _ _ _) (lineTurn _ _) =
    axisTurn _ (lineTurn (latitudeCover.phase _ _ _) (lineTurn _ _))
  rw [lineTurn_lineTurn, lineTurn_lineTurn, axisTurn_lineTurn (Circuit.phase_zero 0)]
  have h3 (z : ℂ) : direction (conj z) = (direction z)⁻¹ := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [direction]
    · simpa using Circuit.direction_real_mul_conj one_pos hz
  have h4 := phase_mul_direction (l := some i) (conjugate_mem_affine hy)
    (h2 (conjugate_mem_affine ha))
  rw [lift_conjugate hy] at h4
  exact congrArg (lineTurn · _) (h4.trans (congrArg _ ((h3 _).trans
    (phase_mul_direction (l := some i) hy (h2 ha)).symm)))

/-- **Complex conjugation keeps the standard connection** of the odd bundle. -/
theorem shift_conjugate (k : Fin 3)
    (hs : ∀ p, ProjectsOnto (Circuit.tautological p) (latitudeVector p))
    (hi : latitudeBundle.IsSmooth fun _ => ofPair Complex.I 0)
    (hf : ∀ a, latitudeBundle.IsSmooth fun x => ofPair 0 (conj (latitudeVector x a)))
    (x : ProjectivePlane) :
    ((Circuit.isSymmetry_isotopy (U := fun _ => .refl ℝ ℍ[ℝ]) k (fun _ _ _ => rfl) hs hi
      hf).isEquivalence 0 isCompact_univ).shift x = 0 := by
  obtain ⟨i, hx⟩ := ProjectivePlane.exists_mem_affine x
  have h0 : ⇑(Circuit.planeEquiv k (Circuit.phase 0)) = Circuit.conjugate :=
    funext fun p => Circuit.planeTurn_eq_conjugate (Circuit.phase_zero _)
  have h := ((Circuit.isSymmetry_isotopy (U := fun _ => .refl ℝ ℍ[ℝ]) k (fun _ _ _ => rfl) hs hi
      hf).isEquivalence 0 isCompact_univ).isBundleMap
  refine h.eq_zero (mem_univ x) (k := some i) (l := some i) (L := axisTurn (Circuit.phase 0 0))
    ?_ hx ?_ ?_
  · show Circuit.planeEquiv k (Circuit.phase 0) x ∈ ProjectivePlane.affine i
    rw [h0]
    exact conjugate_mem_affine hx
  · filter_upwards [(ProjectivePlane.isOpen_affine i).mem_nhds hx] with y hy v
    show latitudeBundle.turn (some i) (Circuit.planeEquiv k (Circuit.phase 0) y) _ = _
    rw [h0]
    exact turn_planeLift hs k hy v
  · intro m v
    show axisTurn _ (latitudeBundle.form (some i) m x v) = ∑ l,
      latitudeFrame.derivMatrix latitudeFrame (Circuit.planeEquiv k (Circuit.phase 0)) x m l •
        latitudeBundle.form (some i) l (Circuit.planeEquiv k (Circuit.phase 0) x) (axisTurn _ v)
    rw [h0]
    have h1 := sum_mul_rate latitudeCover latitudeFrame inner_conjCoords
      (Circuit.contMDiff_conjugate.mdifferentiableAt (by simp)) (k := some i) hx (l := some i)
      (conjugate_mem_affine hx) (by
        filter_upwards [(ProjectivePlane.isOpen_affine i).mem_nhds hx] with y hy
        exact lift_conjugate hy) m
    have h2 : axisTurn (Circuit.phase 0 0) (timesJ (Complex.I * partJ v)) =
        -timesJ (Complex.I * partJ (axisTurn (Circuit.phase 0 0) v)) := by
      ext <;> simp [axisTurn_apply, timesJ, partJ, Circuit.phase_zero]
    refine ((axisTurn _).map_smul _ _).trans ((congrArg (_ • ·) h2).trans ?_)
    rw [smul_neg, ← neg_smul]
    exact (congrArg (· • _) h1.symm).trans (Finset.sum_smul.trans
      (Finset.sum_congr rfl fun l _ => mul_smul _ _ _))

end FurtherProofs.InstantonKnot
