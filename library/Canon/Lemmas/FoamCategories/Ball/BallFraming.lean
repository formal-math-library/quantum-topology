/-
Framings of links in the boundary sphere of the unit ball and of surfaces in the ball.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lasagna.Filling
import Canon.Lemmas.FoamCategories.Ball.RadialAnnuli
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherNotions.BoundaryTangent

/-!
# Framings in the unit ball

A field along a link of `ℝ³` that is nowhere tangent to it gives a framing of the link in the
boundary sphere of the unit ball, and scaled with the radius one of the radial annuli over the link.
A smooth field of `ℝ⁴` that is nowhere tangent to a surface of the ball frames it.

## Main definitions and results

* `FoamCat.UnitBall.IsFrame K ν`: the field `ν` frames the link `K` of space.
* `FoamCat.UnitBall.radialNormals`: the field over the link at some radii.
* `FoamCat.UnitBall.exists_framedLink`: a framing of the link in the sphere.
* `FoamCat.UnitBall.exists_surface_radialNormals`, `FoamCat.UnitBall.exists_surface_field`:
  framings of surfaces.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat.UnitBall

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The field `ν` along the link `K` of space is a framing. -/
structure IsFrame (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- It is smooth. -/
  contDiff i : ContDiff ℝ ∞ (ν i)
  /-- It has one value at each point. -/
  periodic i : Periodic (ν i) (2 * Real.pi)
  /-- It is nowhere tangent to the link. -/
  ne i t (a : ℝ) : ν i t ≠ a • deriv (K i) t

variable (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3))

/-- The field put in the 3-sphere, as vectors of `ℝ⁴`. -/
def sphereField (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  fderiv ℝ (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (K i t) (ν i t)

/-- The field over the link at the radii in `I`, scaled by the radius. -/
def radialNormals (I : Set ℝ) : Set (TangentBundle (𝓡∂ 4) Pt) :=
  {v | ∃ i t, ∃ ρ ∈ I, val v.1 = ρ • sphereCurve K i t ∧ dVal v.1 v.2 = ρ • sphereField K ν i t}

variable {K ν}

/-- The velocities of the link in the sphere are tangent to the sphere. -/
theorem inner_deriv_sphereCurve (i : Fin n) (t : ℝ) :
    ⟪sphereCurve K i t, deriv (sphereCurve K i) t⟫ = 0 := by
  have hd := ((contDiff_sphereCurve K i).differentiable (by simp) t).hasDerivAt
  exact (mul_eq_zero.1 (hd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [norm_sphereCurve])))).resolve_left two_ne_zero

/-- The field is smooth. -/
theorem contDiff_sphereField (h : IsFrame K ν) (i : Fin n) : ContDiff ℝ ∞ (sphereField K ν i) :=
  ((Knot.contDiff_coe_stereoInv.fderiv_right (m := ∞) (by simp)).comp (K.contDiff i)).clm_apply
    (h.contDiff i)

/-- The field is periodic. -/
theorem periodic_sphereField (h : IsFrame K ν) (i : Fin n) :
    Periodic (sphereField K ν i) (2 * Real.pi) := fun t => by
  rw [sphereField, K.periodic i t, h.periodic i t, sphereField]

/-- The field is tangent to the sphere. -/
theorem inner_sphereField (i : Fin n) (t : ℝ) : ⟪sphereCurve K i t, sphereField K ν i t⟫ = 0 := by
  have hd := (Knot.contDiff_coe_stereoInv.differentiable (by simp) (K i t)).hasFDerivAt
  have h1 := hd.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) (K i t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp))
  have h2 : ⟪(Knot.stereoInv (K i t) : EuclideanSpace ℝ (Fin 4)), fderiv ℝ
      (fun y => (Knot.stereoInv y : EuclideanSpace ℝ (Fin 4))) (K i t) (ν i t)⟫ = 0 := by
    simpa using DFunLike.congr_fun h1 (ν i t)
  exact h2

/-- The field is nowhere tangent to the annuli. -/
theorem sphereField_ne (h : IsFrame K ν) (i : Fin n) (t a b : ℝ) :
    sphereField K ν i t ≠ a • sphereCurve K i t + b • deriv (sphereCurve K i) t := by
  intro e
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪sphereCurve K i t, z⟫) e
    simpa [inner_sphereField, inner_add_right, real_inner_smul_right, norm_sphereCurve,
      inner_deriv_sphereCurve] using this.symm
  rw [ha, zero_smul, zero_add, deriv_sphereCurve, ← map_smul] at e
  exact h.ne i t b (Knot.fderiv_coe_stereoInv_injective _ e)

/-- A vector of the space at a point of the ball, as a tangent vector of the ball. -/
def lift (x u : EuclideanSpace ℝ (Fin 4)) : TangentBundle (𝓡∂ 4) Pt :=
  tangentMapWithin (𝓡 4) (𝓡∂ 4) retract (closedBall 0 1) ⟨x, u⟩

/-- It is the tangent vector with the given point and value. -/
theorem lift_eq_iff {x u : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ ≤ 1)
    (v : TangentBundle (𝓡∂ 4) Pt) : lift x u = v ↔ val v.1 = x ∧ dVal v.1 v.2 = u := by
  constructor
  · rintro rfl
    exact ⟨coe_retract hx, mfderiv_val_retract hx u⟩
  · rintro ⟨hv, hu⟩
    obtain ⟨y, w⟩ := v
    obtain rfl : retract x = y := val_injective ((coe_retract hx).trans hv.symm)
    exact congrArg (Bundle.TotalSpace.mk (retract x))
      ((bijective_mfderiv_val (retract x)).1 ((mfderiv_val_retract hx u).trans hu.symm))

/-- Derivatives within the closed ball are unique. -/
theorem uniqueMDiffOn_closedBall :
    UniqueMDiffOn (𝓡 4) (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun x hx =>
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_convex (convex_closedBall 0 1)
    (by simp [interior_closedBall]) x hx)

/-- A smooth field along a smooth map to the ball is one of tangent vectors of the ball. -/
theorem contMDiff_lift {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {c w : M → EuclideanSpace ℝ (Fin 4)} (hc : ContMDiff J (𝓡 4) ∞ c) (hw : ContMDiff J (𝓡 4) ∞ w)
    (h : ∀ s, ‖c s‖ ≤ 1) : ContMDiff J (𝓡∂ 4).tangent ∞ fun s => lift (c s) (w s) :=
  (contMDiffOn_retract.contMDiffOn_tangentMapWithin le_rfl uniqueMDiffOn_closedBall).comp_contMDiff
    (f := fun s => (⟨c s, w s⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))))
    (fun s => by
      rw [Bundle.contMDiffAt_totalSpace]
      exact ⟨hc s, (hw s).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp)⟩)
    fun s => mem_closedBall_zero_iff.2 (h s)

/-- A field along the link in the sphere that is nowhere tangent to the link frames it in the
ball. -/
theorem exists_framedLink {w : Fin n → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hp : ∀ i, Periodic (w i) (2 * Real.pi))
    (hne : ∀ i t (a : ℝ), w i t ≠ a • deriv (sphereCurve K i) t) :
    ∃ L : Lasagna.OrientedFramedLink (𝓡∂ 4) Pt, L.carrier = (link K).carrier ∧
      L.framing = {v | ∃ i t, val v.1 = sphereCurve K i t ∧ dVal v.1 v.2 = w i t} := by
  have hN : {v | ∃ i t, v = lift (sphereCurve K i t) (w i t)} =
      {v | ∃ i t, val v.1 = sphereCurve K i t ∧ dVal v.1 v.2 = w i t} :=
    ext fun v => exists_congr fun i => exists_congr fun t =>
      eq_comm.trans (lift_eq_iff (norm_sphereCurve K i t).le v)
  refine ⟨{
      tangents := {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
        v = ⟨link K i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (link K i) t (1 : ℝ)⟩}
      framing := _
      exists_parametrization' := ⟨n, link K, fun i t => lift (sphereCurve K i t) (w i t),
        fun i => contMDiff_lift (contDiff_sphereCurve K i).contMDiff (hw i).contMDiff
          fun t => (norm_sphereCurve K i t).le,
        fun i t => congrArg₂ lift (periodic_sphereCurve K i t) (hp i t),
        fun i t => retract_stereoInv _, fun i t c e => ?_, rfl, hN.symm⟩ }, ?_, rfl⟩
  · have h := ((lift_eq_iff (norm_sphereCurve K i t).le _).1 e).2
    refine hne i t c (h.symm.trans ?_)
    refine ((dVal (link K i t)).map_smul c _).trans (congrArg (c • ·) ?_)
    refine (dVal_mfderiv (((link K).contMDiff i).mdifferentiableAt (by simp)) _).trans ?_
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (sphereCurve K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (1 : ℝ) = _
    exact fderiv_apply_one_eq_deriv
  · ext x
    constructor
    · rintro ⟨_, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-- The vectors over the link in the sphere are the images of the field. -/
theorem radialNormals_one : radialNormals K ν {1} =
    {v | ∃ i t, v = tangentMap (𝓡 3) (𝓡∂ 4) chart
      (⟨K i t, ν i t⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} := by
  ext v
  constructor
  · rintro ⟨i, t, ρ, rfl, h1, h2⟩
    obtain ⟨y, w⟩ := v
    rw [one_smul] at h1 h2
    obtain rfl : link K i t = y := val_injective h1.symm
    exact ⟨i, t, congrArg (Bundle.TotalSpace.mk (link K i t))
      ((bijective_mfderiv_val _).1 (h2.trans (mfderiv_val_chart _ _).symm))⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t, 1, rfl, (one_smul _ _).symm, (mfderiv_val_chart _ _).trans (one_smul _ _).symm⟩

/-- They are tangent to the sphere. -/
theorem mem_boundaryTangentSpace_of_mem_radialNormals {v : TangentBundle (𝓡∂ 4) Pt}
    (hv : v ∈ radialNormals K ν {1}) : v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1 := by
  rw [radialNormals_one] at hv
  obtain ⟨i, t, rfl⟩ := hv
  exact FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless Filter.univ_mem
    contMDiff_chart.contMDiffOn
    (fun x _ => (isBoundaryPoint_iff _).2 (norm_eq_of_mem_sphere (Knot.stereoInv x))) _

/-- They are a framing of the link. -/
theorem exists_framedLink_radialNormals (h : IsFrame K ν) :
    ∃ L : Lasagna.OrientedFramedLink (𝓡∂ 4) Pt,
      L.carrier = (link K).carrier ∧ L.framing = radialNormals K ν {1} := by
  obtain ⟨L, h1, h2⟩ := exists_framedLink (contDiff_sphereField h) (periodic_sphereField h)
    fun i t a e => sphereField_ne h i t 0 a (by rw [zero_smul, zero_add, e])
  exact ⟨L, h1, h2.trans (by simp [radialNormals])⟩

/-- The field swept over the copies of the round annulus. -/
def annuliField (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) (q : Sheets (Fin n) RoundAnnulus.Pt) :
    EuclideanSpace ℝ (Fin 4) :=
  RoundAnnulus.sweep (sphereField K ν (Sheets.index q)) (RoundAnnulus.plane q)

/-- It is smooth. -/
theorem contMDiff_annuliField (h : IsFrame K ν) :
    ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (annuliField K ν) := fun q =>
  ((RoundAnnulus.contDiffAt_sweep (periodic_sphereField h _) (contDiff_sphereField h _)
    (RoundAnnulus.plane_ne_zero q)).contMDiffAt.comp q
      (RoundAnnulus.contMDiff_plane q)).congr_of_eventuallyEq (by
        filter_upwards [(Sheets.isOpen_index (Sheets.index q)).mem_nhds rfl] with p hp
        rw [annuliField, show Sheets.index p = Sheets.index q from hp]
        rfl)

/-- The radial projection to the sphere, at the differential. -/
theorem exists_fderiv_normalize {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0)
    (u : EuclideanSpace ℝ (Fin 4)) : ∃ a : ℝ,
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹ • y) x u = ‖x‖⁻¹ • u + a • x := by
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => ‖y‖⁻¹) x) x :=
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).differentiableAt
      one_ne_zero).hasFDerivAt
  exact ⟨_, DFunLike.congr_fun (h.smul (hasFDerivAt_id x)).fderiv u⟩

/-- The annuli of radii from `r` to one with the scaled field are a framed surface. -/
theorem exists_surface_radialNormals (h : IsFrame K ν) {r : ℝ} (h0 : 0 < r)
    {T : OrientedSurface (𝓡∂ 4) Pt}
    (hT : T.carrier = {y | ∃ i t, ∃ ρ ∈ Icc r 1, val y = ρ • sphereCurve K i t}) :
    ∃ S : Lasagna.Surface (𝓡∂ 4) Pt, S.carrier = T.carrier ∧ S.frames = T.frames ∧
      S.normal = radialNormals K ν (Icc r 1) := by
  obtain ⟨X, _, _, _, _, _, oX, i, hi, hii, hid, hc, hb, hf⟩ := T.exists_parametrization'
  have hv : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (val ∘ i) := contMDiff_val.comp hi
  -- the point of the link under a point of the annuli, and its place on the round annuli
  have hΦ : ∀ s, ∃ q : Sheets (Fin n) RoundAnnulus.Pt, ‖val (i s)‖ ∈ Icc r 1 ∧
      ‖RoundAnnulus.plane q‖ = 1 ∧ annuliVal K q = ‖val (i s)‖⁻¹ • val (i s) := fun s => by
    obtain ⟨j, t, ρ, hρ, e⟩ := hT.le (hc.ge (mem_range_self s))
    obtain ⟨q, -, hq, -, hq'⟩ := exists_annuliVal_eq K j (ρ := 1) (by norm_num) t
    have hn : ‖val (i s)‖ = ρ := by
      rw [e, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, abs_of_pos (h0.trans_le hρ.1)]
    exact ⟨q, hn.symm ▸ hρ, hq, by
      rw [hq', hn, e, one_smul, inv_smul_smul₀ (h0.trans_le hρ.1).ne']⟩
  choose Φ hr hp hΦ using hΦ
  have hne s : ‖val (i s)‖ ≠ 0 := (h0.trans_le (hr s).1).ne'
  let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => ‖y‖⁻¹ • y
  have hF s : ContMDiffAt (𝓡 4) (𝓡 4) ∞ F (val (i s)) :=
    (((contDiffAt_norm ℝ (norm_ne_zero_iff.1 (hne s))).inv (hne s)).smul contDiffAt_id).contMDiffAt
  have hΦs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (contMDiff_annuliVal K)
      (fun a b e => injective_annuliMap K (congrArg retract e)) (fun q a b e =>
        injective_mfderiv_annuliMap K q ((bijective_mfderiv_val _).1
          ((dVal_annuliMap K q a).trans (e.trans (dVal_annuliMap K q b).symm))))
      (g := F ∘ val ∘ i) (fun s => (hF s).comp s (hv s)) hΦ
  have hd s (u : TangentSpace (𝓡∂ 2) s) :
      mfderiv (𝓡∂ 2) (𝓡 4) (annuliVal K) (Φ s) (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ s u) =
        fderiv ℝ F (val (i s)) (dVal (i s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) i s u)) := by
    have e1 := mfderiv_comp s (((contMDiff_annuliVal K) (Φ s)).mdifferentiableAt (by simp))
      ((hΦs s).mdifferentiableAt (by simp))
    have e2 := mfderiv_comp s ((hF s).mdifferentiableAt (by simp))
      ((hv s).mdifferentiableAt (by simp))
    rw [show annuliVal K ∘ Φ = F ∘ val ∘ i from funext hΦ, e2] at e1
    refine (DFunLike.congr_fun e1 u).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ F (val (i s)))
      (dVal_mfderiv ((hi s).mdifferentiableAt (by simp)) u).symm
  have hw s : ‖val (i s)‖⁻¹ • (‖val (i s)‖ • annuliField K ν (Φ s)) =
      sphereField K ν (Sheets.index (Φ s)) (Complex.arg (RoundAnnulus.plane (Φ s))) := by
    rw [inv_smul_smul₀ (hne s), annuliField, RoundAnnulus.sweep, hp, one_smul]
  have hval s : val (i s) = ‖val (i s)‖ • sphereCurve K (Sheets.index (Φ s))
      (Complex.arg (RoundAnnulus.plane (Φ s))) := by
    have e := hΦ s
    rw [annuliVal, RoundAnnulus.sweep, hp, one_smul] at e
    rw [e, smul_inv_smul₀ (hne s)]
  refine ⟨{
    carrier := T.carrier
    boundary := T.boundary
    frames := T.frames
    normal := radialNormals K ν (Icc r 1)
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => lift (val (i s)) (‖val (i s)‖ • annuliField K ν (Φ s)), hi,
      hii, hid, contMDiff_lift hv ?_ fun s => norm_val_le _,
      fun s => val_injective (coe_retract (norm_val_le _)), fun s u e => ?_, hc, hb, hf, ?_⟩ },
    rfl, rfl, rfl⟩
  · exact fun s => ((contDiffAt_norm ℝ (norm_ne_zero_iff.1 (hne s))).contMDiffAt.comp s (hv s)).smul
      (((contMDiff_annuliField h).comp hΦs) s)
  · have hu := ((lift_eq_iff (norm_val_le _) _).1 e).2
    obtain ⟨a, ha⟩ := exists_fderiv_normalize (norm_ne_zero_iff.1 (hne s))
      (dVal (i s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) i s u))
    have hs := (hd s u).trans ha
    erw [mfderiv_annuliVal, hu, hw] at hs
    rw [hval s, smul_smul] at hs
    generalize _ * Complex.re _ = b, _ * Complex.im _ = c, a * _ = d at hs
    exact sphereField_ne h _ _ (b - d) c (by
      rw [sub_smul, sub_add_eq_add_sub]
      exact eq_sub_of_add_eq hs.symm)
  · ext v
    constructor
    · rintro ⟨j, t, ρ, hρ, e1, e2⟩
      obtain ⟨s, hs⟩ := hc.le (hT.ge ⟨j, t, ρ, hρ, e1⟩)
      refine ⟨s, (lift_eq_iff (norm_val_le _) v).2 ⟨congrArg val hs.symm, e2.trans ?_⟩⟩
      have hn : ‖val (i s)‖ = ρ := by
        rw [hs, e1, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs,
          abs_of_pos (h0.trans_le hρ.1)]
      have e := (hval s).symm.trans ((congrArg val hs).trans e1)
      rw [hn] at e ⊢
      obtain ⟨hj, k, hk⟩ := K.injective (Knot.stereoInv_injective (Subtype.ext
        (smul_right_injective _ (h0.trans_le hρ.1).ne' e)))
      rw [annuliField, RoundAnnulus.sweep, hp, one_smul, hj,
        ← (periodic_sphereField h j).int_mul k t, ← hk, add_sub_cancel]
    · rintro ⟨s, hs⟩
      obtain ⟨e1, e2⟩ := (lift_eq_iff (norm_val_le _) v).1 hs
      refine ⟨_, _, _, hr s, e1.trans (hval s), e2.trans ?_⟩
      rw [← hw, smul_inv_smul₀ (hne s)]

/-- A smooth field of the space that is nowhere tangent to a surface of the ball frames it. -/
theorem exists_surface_field (S : OrientedSurface (𝓡∂ 4) Pt)
    {N : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} (hN : ContDiff ℝ ∞ N)
    (hne : ∀ p ∈ S.frames, ∀ a b : ℝ,
      N (val p.1.1) ≠ a • dVal p.1.1 p.1.2 + b • dVal p.2.1 p.2.2) :
    ∃ T : Lasagna.Surface (𝓡∂ 4) Pt, T.carrier = S.carrier ∧ T.frames = S.frames ∧
      T.normal = {v | v.1 ∈ S.carrier ∧ dVal v.1 v.2 = N (val v.1)} := by
  obtain ⟨X, _, _, _, _, _, oX, i, hi, hii, hid, hc, hb, hf⟩ := S.exists_parametrization'
  have hv : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (val ∘ i) := contMDiff_val.comp hi
  refine ⟨{
    carrier := S.carrier
    boundary := S.boundary
    frames := S.frames
    normal := _
    exists_parametrization' := ⟨X, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, i, fun s => lift (val (i s)) (N (val (i s))), hi, hii, hid,
      contMDiff_lift hv (hN.contMDiff.comp hv) fun s => norm_val_le _,
      fun s => val_injective (coe_retract (norm_val_le _)), fun s w e => ?_, hc, hb, hf, ?_⟩ },
    rfl, rfl, rfl⟩
  · have hw : N (val (i s)) = dVal (i s) (mfderiv (𝓡∂ 2) (𝓡∂ 4) i s w) :=
      ((lift_eq_iff (norm_val_le _) _).1 e).2.symm
    obtain ⟨b, hb'⟩ : ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s), b.orientation =
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) :=
      ⟨_, Basis.orientation_adjustToOrientation ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :
        Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) _⟩
    refine hne _ (hf.ge ⟨s, b, hb', rfl⟩) (b.repr w 0) (b.repr w 1) (hw.trans ?_)
    conv_lhs => rw [← b.sum_repr w, Fin.sum_univ_two]
    erw [map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  · ext v
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, hs⟩ := hc.le h1
      exact ⟨s, (lift_eq_iff (norm_val_le _) v).2 ⟨congrArg val hs.symm, by rw [h2, hs]⟩⟩
    · rintro ⟨s, hs⟩
      obtain ⟨h1, h2⟩ := (lift_eq_iff (norm_val_le _) v).1 hs
      obtain e : v.1 = i s := val_injective h1
      exact ⟨hc.ge ⟨s, e.symm⟩, by rw [h2, e]⟩

/-- The field over fewer radii. -/
theorem radialNormals_mono {I J : Set ℝ} (h : I ⊆ J) : radialNormals K ν I ⊆ radialNormals K ν J :=
  fun _ ⟨i, t, ρ, hρ, e⟩ => ⟨i, t, ρ, h hρ, e⟩

/-- The field over two sets of radii. -/
theorem radialNormals_union (I J : Set ℝ) :
    radialNormals K ν (I ∪ J) = radialNormals K ν I ∪ radialNormals K ν J := by
  ext v
  constructor
  · rintro ⟨i, t, ρ, h | h, e⟩
    exacts [Or.inl ⟨i, t, ρ, h, e⟩, Or.inr ⟨i, t, ρ, h, e⟩]
  · rintro (⟨i, t, ρ, h, e⟩ | ⟨i, t, ρ, h, e⟩)
    exacts [⟨i, t, ρ, Or.inl h, e⟩, ⟨i, t, ρ, Or.inr h, e⟩]

/-- Halving carries the field over some radii to that over their halves. -/
theorem image_half_radialNormals {I : Set ℝ} (hI : I ⊆ Icc 0 1) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) half '' radialNormals K ν I =
      radialNormals K ν ((fun ρ => (1 / 2) * ρ) '' I) := by
  ext w
  constructor
  · rintro ⟨⟨y, u⟩, ⟨i, t, ρ, hρ, h1, h2⟩, rfl⟩
    refine ⟨i, t, _, ⟨ρ, hρ, rfl⟩, ?_, ?_⟩
    · rw [← smul_smul, ← h1]
      exact coe_half y
    · rw [← smul_smul, ← h2]
      exact dVal_mfderiv_half y u
  · rintro ⟨i, t, _, ⟨ρ, hρ, rfl⟩, h1, h2⟩
    have hx : ‖ρ • sphereCurve K i t‖ ≤ 1 := by
      rw [norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, abs_of_nonneg (hI hρ).1]
      exact (hI hρ).2
    obtain ⟨e1, e2⟩ := (lift_eq_iff (u := ρ • sphereField K ν i t) hx _).1 rfl
    refine ⟨_, ⟨i, t, ρ, hρ, e1, e2⟩, ?_⟩
    obtain ⟨z, w⟩ := w
    generalize lift (ρ • sphereCurve K i t) (ρ • sphereField K ν i t) = v at e1 e2
    obtain ⟨y, u⟩ := v
    rw [← smul_smul] at h1 h2
    obtain rfl : half y = z := val_injective ((coe_half y).trans ((congrArg ((1 / 2 : ℝ) • ·)
      e1).trans h1.symm))
    exact congrArg (Bundle.TotalSpace.mk (half y)) ((bijective_mfderiv_val _).1
      ((dVal_mfderiv_half y u).trans ((congrArg ((1 / 2 : ℝ) • ·) e2).trans h2.symm)))

/-- A multiple of a framing is a framing. -/
theorem IsFrame.smul (h : IsFrame K ν) {c : ℝ} (hc : c ≠ 0) : IsFrame K fun i t => c • ν i t where
  contDiff i := (h.contDiff i).const_smul c
  periodic i t := congrArg (c • ·) (h.periodic i t)
  ne i t a e := h.ne i t (c⁻¹ * a) (by rw [mul_smul, ← e, inv_smul_smul₀ hc])

/-- At a point of the link in the sphere the framing has one vector. -/
theorem dVal_of_mem_radialNormals (h : IsFrame K ν) {v : TangentBundle (𝓡∂ 4) Pt}
    (hv : v ∈ radialNormals K ν {1}) {i : Fin n} {t : ℝ} (e : val v.1 = sphereCurve K i t) :
    dVal v.1 v.2 = sphereField K ν i t := by
  obtain ⟨j, s, ρ, rfl, h1, h2⟩ := hv
  rw [one_smul] at h1 h2
  obtain ⟨rfl, k, hk⟩ := K.injective (Knot.stereoInv_injective (Subtype.ext (h1.symm.trans e)))
  rw [h2, ← (periodic_sphereField h j).int_mul k t, ← hk, add_sub_cancel]

/-- Another multiple of a framing has other vectors. -/
theorem radialNormals_smul_ne (h : IsFrame K ν) (i : Fin n) {c : ℝ} (hc : c ≠ 1) :
    radialNormals K (fun i t => c • ν i t) {1} ≠ radialNormals K ν {1} := by
  intro e
  obtain ⟨h1, h2⟩ := (lift_eq_iff (u := sphereField K (fun i t => c • ν i t) i 0)
    (norm_sphereCurve K i 0).le _).1 rfl
  have h3 := dVal_of_mem_radialNormals h (e.le ⟨i, 0, 1, rfl, by rw [one_smul, h1], by
    rw [one_smul, h2]⟩) h1
  rw [h2, sphereField, map_smul] at h3
  refine sphereField_ne h i 0 0 0 ?_
  rw [zero_smul, zero_smul, add_zero]
  have h4 : (c - 1) • sphereField K ν i 0 = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 h3
  exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hc)

/-- The vertical field frames the round unknot. -/
theorem isFrame_unknot : IsFrame Knot.unknot fun _ _ => EuclideanSpace.single 2 (1 : ℝ) where
  contDiff _ := contDiff_const
  periodic _ _ := rfl
  ne i t a h := by
    have hd := (Knot.unknot.contDiff i).differentiable (by simp) t
    have h2 : deriv (Knot.unknot i) t 2 = 0 := by
      have e := ((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique
        ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
          simp [Knot.unknot, Knot.unknotCurve]))
      exact e
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp [h2] at this

end FoamCat.UnitBall

end
