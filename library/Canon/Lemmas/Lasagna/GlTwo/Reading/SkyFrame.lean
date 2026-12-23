/-
Frames of diagram surfaces over the points of space that stand for the sphere.
-/
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Lasagna.GlTwo.Reading.Basic

/-!
# Frames over the sphere of space

The differential of `skyPoint` reaches the tangent space of the sphere and, after the radial
direction, reverses the orientation.  So where a surface crosses a sphere about the origin along
the image of a link of space, its equations, taken in the other order and pulled back to space,
give the link its own direction.

## Main definitions and results

* `Lasagna.GlTwo.IsSkyImage K L`: the sphere link `K` runs along the image of the link `L`.
* `Lasagna.GlTwo.frameDet_skyPoint`: the determinant of a frame over the sphere.
* `Lasagna.GlTwo.planeDet_pos_of_frame`: the direction given by pulled equations.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- `skyPoint` as a map to four-space. -/
theorem coe_skyPoint :
    (fun u : R3 => (skyPoint u : E4)) =
      (fun u : R3 => (Knot.stereoInv u : E4)) ∘ Knot.mirrorMap := rfl

theorem contDiff_coe_skyPoint : ContDiff ℝ ∞ fun u : R3 => (skyPoint u : E4) :=
  Knot.contDiff_coe_stereoInv.comp Knot.mirrorMap.contDiff

theorem contMDiff_skyPoint : ContMDiff (𝓡 3) (𝓡 3) ∞ skyPoint :=
  Knot.contMDiff_stereoInv.comp Knot.mirrorMap.contDiff.contMDiff

theorem skyPoint_injective : Injective skyPoint :=
  Knot.stereoInv_injective.comp Knot.mirrorMap.injective

theorem fderiv_coe_skyPoint (x v : R3) :
    fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x v =
      fderiv ℝ (fun u : R3 => (Knot.stereoInv u : E4)) (Knot.mirrorMap x) (Knot.mirrorMap v) := by
  rw [coe_skyPoint, fderiv_comp x (Knot.contDiff_coe_stereoInv.differentiable (by simp) _)
    Knot.mirrorMap.differentiableAt, Knot.mirrorMap.fderiv]
  rfl

theorem inner_skyPoint_fderiv (x v : R3) :
    ⟪(skyPoint x : E4), fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x v⟫ = 0 := by
  rw [fderiv_coe_skyPoint]
  exact Knot.inner_stereoInv_fderiv _ _

/-- The differential of `skyPoint` reaches the tangent space of the sphere. -/
theorem exists_fderiv_skyPoint_eq (x : R3) {v : E4} (hv : ⟪(skyPoint x : E4), v⟫ = 0) :
    ∃ u, fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x u = v := by
  obtain ⟨u, hu⟩ := Knot.exists_fderiv_stereoInv_eq (Knot.mirrorMap x) hv
  refine ⟨Knot.mirrorMap.symm u, ?_⟩
  rw [fderiv_coe_skyPoint, ContinuousLinearEquiv.apply_symm_apply]
  exact hu

/-- A frame is linear in its first vector. -/
theorem frameDet_smul_add (c : ℝ) (u u' w a b : R3 × ℝ) :
    frameDet (c • u + u') w a b = c * frameDet u w a b + frameDet u' w a b := by
  simp only [frameDet, minor, stCoord, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    smul_eq_mul]
  ring

/-- Four vectors orthogonal to one vector have zero determinant. -/
theorem frameDet_eq_zero_of_inner {n u w a b : E4} (hn : n ≠ 0) (hu : ⟪n, u⟫ = 0)
    (hw : ⟪n, w⟫ = 0) (ha : ⟪n, a⟫ = 0) (hb : ⟪n, b⟫ = 0) :
    frameDet (spaceTime u) (spaceTime w) (spaceTime a) (spaceTime b) = 0 := by
  rw [frameDet_eq_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨n.ofLp, fun h => hn ?_, funext fun i => ?_⟩
  · ext i
    exact congrFun h i
  · have key : ∀ y : E4, stCoord (spaceTime y) ⬝ᵥ n.ofLp = ⟪n, y⟫ := fun y => by
      simp [dotProduct, stCoord_spaceTime, PiLp.inner_apply, Fin.sum_univ_four]
    fin_cases i
    · exact (key u).trans hu
    · exact (key w).trans hw
    · exact (key a).trans ha
    · exact (key b).trans hb

/-- The mirror reverses the determinant of three vectors. -/
theorem det_mirrorMap (m a b : R3) :
    (Matrix.of ![(Knot.mirrorMap m).ofLp, (Knot.mirrorMap b).ofLp,
      (Knot.mirrorMap a).ofLp]).det = planeDet m a b := by
  simp [Matrix.det_fin_three, planeDet, Knot.mirrorMap_apply]
  ring

/-- **The determinant of a frame over the sphere**: the radial part of the first vector, times a
positive number, times the determinant in space of the others in the other order. -/
theorem frameDet_skyPoint (x : R3) : ∃ J : ℝ, 0 < J ∧ ∀ (v : E4) (m a b : R3),
    frameDet (spaceTime v) (spaceTime (fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x m))
        (spaceTime (fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x b))
        (spaceTime (fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a)) =
      J * ⟪(skyPoint x : E4), v⟫ * planeDet m a b := by
  obtain ⟨J, hJ, hdet⟩ := Knot.det_stereoInv_frame (Knot.mirrorMap x)
  refine ⟨J, hJ, fun v m a b => ?_⟩
  set D := fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x
  set N : E4 := (skyPoint x : E4)
  have hN : ‖N‖ = 1 := mem_sphere_zero_iff_norm.1 (skyPoint x).2
  have hvN : ⟪N, v - ⟪N, v⟫ • N⟫ = 0 := by
    simp [inner_sub_right, inner_smul_right, hN]
  have hz := frameDet_eq_zero_of_inner (w := D m) (a := D b) (b := D a)
    (norm_ne_zero_iff.1 (hN ▸ one_ne_zero)) hvN (inner_skyPoint_fderiv x m)
    (inner_skyPoint_fderiv x b) (inner_skyPoint_fderiv x a)
  have hsum : spaceTime v = ⟪N, v⟫ • spaceTime N + spaceTime (v - ⟪N, v⟫ • N) := by
    rw [← map_smul, ← map_add, add_sub_cancel]
  rw [hsum, frameDet_smul_add, hz, add_zero]
  have hNdet : frameDet (spaceTime N) (spaceTime (D m)) (spaceTime (D b)) (spaceTime (D a)) =
      J * planeDet m a b := by
    rw [frameDet_eq_det, ← det_mirrorMap, ← hdet]
    congr 1
    ext i j
    fin_cases i <;> simp [stCoord_spaceTime, D, fderiv_coe_skyPoint] <;> rfl
  rw [hNdet]
  ring

variable {S : Surface (𝓡 4) E4} {c U : Set E4} {g : E4 → ℝ × ℝ}
  {p : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} {x : R3}

/-- Equations of a surface are surjective on the tangent space of a sphere that a frame crosses. -/
theorem exists_horizontal_preimage (hg : IsSurfaceEquation S c U g) (hp : p ∈ S.frames)
    (hpS : p.1.proj ∈ S.carrier) (hpU : p.1.proj ∈ U) (hv : ⟪(skyPoint x : E4), vec p.1⟫ ≠ 0)
    {ρ : ℝ} (hρ : ρ ≠ 0) (y : ℝ × ℝ) :
    ∃ a : R3, fderiv ℝ g p.1.proj
      (ρ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a) = y := by
  obtain ⟨w, hw, hwy⟩ :=
    hg.exists_preimage_mem_ker (ℓ := innerSL ℝ (skyPoint x : E4)) hp hpS hpU hv y
  obtain ⟨a, ha⟩ := exists_fderiv_skyPoint_eq x (v := ρ⁻¹ • w)
    (by rw [inner_smul_right]; exact mul_eq_zero_of_right _ hw)
  refine ⟨a, ?_⟩
  rw [ha, smul_inv_smul₀ hρ]
  exact hwy

/-- **The direction given by pulled equations.**  If the second vector of a frame is the image of
`m` and the first points outwards, space vectors `a`, `b` that the equations in the other order
send to the unit vectors complete `m` to a positive frame of space. -/
theorem planeDet_pos_of_frame (hg : IsSurfaceEquation S c U g) (hp : p ∈ S.frames)
    (hpU : p.1.proj ∈ U) (hv : 0 < ⟪(skyPoint x : E4), vec p.1⟫) {ρ κ : ℝ} (hρ : 0 < ρ)
    (hκ : 0 < κ) {m a b : R3}
    (hm : vec p.2 = κ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x m)
    (ha : fderiv ℝ g p.1.proj (ρ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x a) = (0, 1))
    (hb : fderiv ℝ g p.1.proj (ρ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) x b) = (1, 0)) :
    0 < planeDet m a b := by
  obtain ⟨J, hJ, hdet⟩ := frameDet_skyPoint x
  have h := hg.positive p hp hpU _ _ hb ha
  rw [hm, ← map_smul (fderiv ℝ _ x) κ m, ← map_smul (fderiv ℝ _ x) ρ a,
    ← map_smul (fderiv ℝ _ x) ρ b, hdet] at h
  have e : planeDet (κ • m) (ρ • a) (ρ • b) = κ * ρ * ρ * planeDet m a b := by
    simp [planeDet]
    ring
  rw [e] at h
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < κ * ρ * ρ)).1
    ((mul_pos_iff_of_pos_left (mul_pos hJ hv)).1 h)

/-- A ball that scales the closed unit ball by `ρ` has differential `ρ` times the identity there. -/
theorem fderiv_ball_eq_smul {b : Ball (Manifold.Orientation.euclidean 4)} {ρ : ℝ}
    (hb : ∀ q ∈ closedBall (0 : E4) 1, b.toFun q = ρ • q) {x : E4}
    (hx : x ∈ closedBall (0 : E4) 1) :
    fderiv ℝ b.toFun x = ρ • ContinuousLinearMap.id ℝ E4 := by
  obtain ⟨U, hU, hUc, hbs, -, -, -⟩ := b.exists_open'
  have hdiff : DifferentiableAt ℝ b.toFun x :=
    ((contMDiffOn_iff_contDiffOn.1 hbs).contDiffAt (hU.mem_nhds (hUc hx))).differentiableAt
      (by simp)
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : E4) 1) x :=
    uniqueDiffWithinAt_convex (convex_closedBall (0 : E4) 1)
      (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
      (subset_closure hx)
  exact hu.eq hdiff.hasFDerivAt.hasFDerivWithinAt
    (((hasFDerivAt_id x).const_smul ρ).hasFDerivWithinAt.congr hb (hb _ hx))

/-- The sphere link `K` runs along the image of the link `L` of space under `skyPoint`. -/
def IsSkyImage (K : SphereLink) (L : SpaceLink) : Prop :=
  ∀ i s, ∃ κ : ℝ, 0 < κ ∧
    (⟨skyPoint (L.2 i s),
      κ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => skyPoint (L.2 i u)) s (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) S3) ∈ K.tangents

/-- **A surface that crosses a sphere about the origin along the image of a link of space** has
over each point of the link a frame whose first vector points outwards and whose second one is
the image of the velocity. -/
theorem exists_frame_of_crosses {b : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink}
    {L : SpaceLink} (hcr : S.Crosses b K) (hK : IsSkyImage K L) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ q ∈ closedBall (0 : E4) 1, b.toFun q = ρ • q) (i : Fin L.1) (s : ℝ) :
    ∃ p ∈ S.frames, p.1.proj = ρ • (skyPoint (L.2 i s) : E4) ∧
      0 < ⟪(skyPoint (L.2 i s) : E4), vec p.1⟫ ∧ ∃ κ : ℝ, 0 < κ ∧
        vec p.2 = κ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) (L.2 i s) (deriv (L.2 i) s) := by
  obtain ⟨κ, hκ, hmem⟩ := hK i s
  obtain ⟨a, ha, hframe⟩ := hcr.2.1 _ hmem
  set N : S3 := skyPoint (L.2 i s)
  have hN : (N : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall N.2
  have hd := fderiv_ball_eq_smul hb hN
  refine ⟨_, hframe, hb _ hN, ?_, κ * ρ, mul_pos hκ hρ, ?_⟩
  · show 0 < ⟪(N : E4), (mfderiv (𝓡 4) (𝓡 4) b.toFun (N : E4) a : E4)⟫
    rw [mfderiv_eq_fderiv, hd]
    show 0 < ⟪(N : E4), ρ • a⟫
    rw [inner_smul_right, real_inner_comm]
    exact mul_pos hρ ha
  · have hℓ : DifferentiableAt ℝ (L.2 i) s := (L.2.contDiff i).differentiable (by simp) s
    have hsm : b.sphereMap = fun q : S3 => ρ • (q : E4) :=
      funext fun q => hb _ (sphere_subset_closedBall q.2)
    have hsky : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u => skyPoint (L.2 i u)) s :=
      (contMDiff_skyPoint.mdifferentiableAt (by simp)).comp s hℓ.mdifferentiableAt
    have hsd : MDifferentiableAt (𝓡 3) (𝓡 4) (fun q : S3 => ρ • (q : E4)) N :=
      (((((contDiff_id (E := E4)).const_smul ρ).contMDiff (n := ∞)).comp
        (contMDiff_coe_sphere (n := 3))).mdifferentiableAt (by simp))
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun u => ρ • (skyPoint (L.2 i u) : E4)) s (1 : ℝ) =
        mfderiv (𝓡 3) (𝓡 4) (fun q : S3 => ρ • (q : E4)) N
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => skyPoint (L.2 i u)) s (1 : ℝ)) :=
      mfderiv_comp_apply s hsd hsky (1 : ℝ)
    have h2 : HasDerivAt (fun u => ρ • (skyPoint (L.2 i u) : E4))
        (ρ • fderiv ℝ (fun u : R3 => (skyPoint u : E4)) (L.2 i s) (deriv (L.2 i) s)) s :=
      ((contDiff_coe_skyPoint.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        hℓ.hasDerivAt).const_smul ρ
    show (mfderiv (𝓡 3) (𝓡 4) b.sphereMap N
      (κ • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => skyPoint (L.2 i u)) s (1 : ℝ)) : E4) = _
    rw [hsm, map_smul, ← h1, mfderiv_eq_fderiv]
    show κ • fderiv ℝ (fun u => ρ • (skyPoint (L.2 i u) : E4)) s (1 : ℝ) = _
    rw [fderiv_apply_one_eq_deriv, h2.deriv, smul_smul]

end Lasagna.GlTwo

end
