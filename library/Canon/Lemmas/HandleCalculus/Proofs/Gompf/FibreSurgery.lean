/-
Surgeries on circles over a triangle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CarriedMap
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CoreHomotopy
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.DiscOver
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FibreCircle

/-!
# Surgeries on circles over a triangle

In a thin circle tube over a triangle the map to the triangulated manifold is deformed such that it
extends to the sphere tube which replaces the circle tube.  There the normal coordinate consists of
the first two coordinates of the point of the sphere, up to a positive factor, so the new map is
regular over the triangle.

## Main definitions

* `HandleCalculus.Gompf.fibreHomotopy`: the deformation.

## Main results

* `HandleCalculus.Gompf.IsFibreCircle.isCoreHomotopy`: it fits the surgery.
* `HandleCalculus.Gompf.IsFibreCircle.apply_sphere_mem_iff`: the points over the triangle.
* `HandleCalculus.Gompf.IsFibreCircle.isRegularOver_sphere`: regularity.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsCircleTube squash squash_zero
  norm_squash squashFactor_pos isLocalDiffeomorph_squash exists_meridian_coords)
open Manifold.CircleSurgery (circleVector norm_circleVector)
open FurtherTheorems.StableTheory (FourOver)
open EulerVect (carrier)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- The deformation of a map in a circle tube over a triangle, off the core of the tube.  On the
core, which the surgery removes, it is not continuous. -/
def fibreHomotopy (r : ℝ) (ψ : CellModel 2 2 → N.carrier)
    (x : CircleModel → EuclideanSpace ℝ (Fin 2)) (q : I × CircleModel) : N.carrier :=
  ψ ((1 - q.1 * (1 - capFactor ‖q.2.1‖) : ℝ) • x q.2,
    planePart (squash r ((1 - q.1 * (1 - capRadius ‖q.2.1‖ / ‖q.2.1‖) : ℝ) • q.2.1)))

namespace IsFibreCircle

variable {f : M.carrier → N.carrier} {s : T.Simplex 2} {r : ℝ} {ψ : CellModel 2 2 → N.carrier}
  {x : CircleModel → EuclideanSpace ℝ (Fin 2)} {U : CircleModel → M.carrier}

/-- The deformation for the surgery. -/
theorem isCoreHomotopy (h : IsFibreCircle f s r ψ x U) (hr : 0 < r) :
    IsCoreHomotopy (f ∘ U) (fibreHomotopy r ψ x) fun s => ψ (0, planePart (squash r s)) := by
  rw [show f ∘ U = fun p => ψ (x p, planePart (squash r p.1)) from funext h.apply_eq]
  exact isCoreHomotopy_cell ⟨ψ, h.isCellTube.isLocalDiffeomorph.contMDiff.continuous⟩
    ⟨x, h.contMDiff.continuous⟩ ⟨fun a => planePart (squash r a), planePart.continuous.comp
      (isLocalDiffeomorph_squash hr).contMDiff.continuous⟩

/-- The values of the deformation are in a compact part of the open star. -/
theorem exists_isCompact_values (h : IsFibreCircle f s r ψ x U) : ∃ C, IsCompact C ∧
    (∀ q ∈ C, s.1 ⊆ carrier T q) ∧ (∀ p, f (U p) ∈ C) ∧ (∀ q, fibreHomotopy r ψ x q ∈ C) ∧
    ∀ a, ψ (0, planePart (squash r a)) ∈ C := by
  obtain ⟨C, hC, hCs, h1⟩ := h.exists_isCompact
  refine ⟨C, hC, hCs, fun p => ?_, fun q => h1 _ ?_ _ _, fun a => ?_⟩
  · have h2 := h1 1 ⟨zero_le_one, le_rfl⟩ p p.1
    rwa [one_smul, ← h.apply_eq] at h2
  · obtain ⟨h2, h3⟩ := capFactor_mem ‖q.2.1‖
    obtain ⟨h4, h5⟩ := q.1.2
    constructor <;> nlinarith
  · have h2 := h1 0 ⟨le_rfl, zero_le_one⟩ (0, 1) a
    rwa [zero_smul] at h2

/-- The points of the tube over the triangle. -/
theorem apply_mem_iff (h : IsFibreCircle f s r ψ x U) (hr : 0 < r) (p : CircleModel) :
    f (U p) ∈ T.simplex s.1 ↔ planePart p.1 = 0 := by
  rw [h.apply_eq, h.mem_iff, squash, map_smul, smul_eq_zero,
    or_iff_right (squashFactor_pos hr p.1).ne']

/-- The end of the deformation is smooth off the core. -/
theorem contMDiffAt_fibreHomotopy (h : IsFibreCircle f s r ψ x U) (hr : 0 < r) {p : CircleModel}
    (hp : p.1 ≠ 0) :
    ContMDiffAt ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ (fun p => fibreHomotopy r ψ x (1, p)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 3) => ‖a‖) p.1 := contDiffAt_norm ℝ hp
  have h2 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 3) =>
      (1 - ((1 : I) : ℝ) * (1 - capFactor ‖a‖) : ℝ)) p.1 :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub
      (contDiff_capFactor.contDiffAt.comp p.1 h1)))
  have h3 : ContDiffAt ℝ ∞ (fun a : EuclideanSpace ℝ (Fin 3) =>
      (1 - ((1 : I) : ℝ) * (1 - capRadius ‖a‖ / ‖a‖) : ℝ) • a) p.1 :=
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.sub
      ((contDiff_capRadius.contDiffAt.comp p.1 h1).div h1 (norm_ne_zero_iff.2 hp))))).smul
        contDiffAt_id
  have h4 : ContMDiffAt (𝓡 3) (𝓡 2) ∞ (fun a : EuclideanSpace ℝ (Fin 3) => planePart (squash r
      ((1 - ((1 : I) : ℝ) * (1 - capRadius ‖a‖ / ‖a‖) : ℝ) • a))) p.1 :=
    planePart.contMDiff.contMDiffAt.comp p.1
      ((isLocalDiffeomorph_squash hr).contMDiff.contMDiffAt.comp p.1 h3.contMDiffAt)
  exact (h.isCellTube.isLocalDiffeomorph.contMDiff.contMDiffAt).comp p
    (((h2.contMDiffAt.comp p contMDiffAt_fst).smul h.contMDiff.contMDiffAt).prodMk
      (h4.comp p contMDiffAt_fst))

/-! ### The surgered manifold -/

variable {M' : ClosedFour} {g : C(M'.carrier, N.carrier)} {K : M.carrier → M'.carrier}
  {G : SphereModel → M'.carrier}

/-- **The new map in the sphere tube**: the normal coordinate consists of the first two coordinates
of the point of the sphere, up to a factor. -/
theorem exists_apply_sphere (hr : 0 < r)
    (hKG : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      K (U (a, θ)) = G (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    (hgU : ∀ p, p.1 ≠ 0 → g (K (U p)) = fibreHomotopy r ψ x (1, p))
    (hgG : ∀ s w, ‖w‖ ≤ 1 / 2 → g (G (s, w)) = ψ (0, planePart (squash r s)))
    (w : EuclideanSpace ℝ (Fin 2)) : ∃ c : ℝ, 0 < c ∧ ∀ s, ∃ y, g (G (s, w)) =
      ψ (y, c • planePart s) := by
  by_cases hw : w = 0
  · refine ⟨r / √(1 + 1 ^ 2), by positivity, fun s => ⟨0, ?_⟩⟩
    rw [hgG s w (by rw [hw, norm_zero]; norm_num), squash, norm_eq_of_mem_sphere, map_smul]
  · have hR := capRadius_pos ‖w‖
    refine ⟨r / √(1 + capRadius ‖w‖ ^ 2) * capRadius ‖w‖, by positivity, fun s => ?_⟩
    obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords (q := (s, w)) hw
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 haθ
    have haw : ‖a‖ = ‖w‖ := by
      rw [← show ‖a‖ • circleVector θ = w from h2, norm_smul, norm_norm, norm_circleVector, mul_one]
    have has : (‖a‖⁻¹ : ℝ) • a = s := by
      rw [← show Schoenflies.sphereRetraction 2 a = s from h1, Schoenflies.coe_sphereRetraction ha]
    refine ⟨(1 - ((1 : I) : ℝ) * (1 - capFactor ‖a‖) : ℝ) • x (a, θ), ?_⟩
    rw [← haθ, ← hKG a ha θ, hgU _ ha]
    refine congrArg ψ (Prod.ext rfl ?_)
    have h3 : (1 - ((1 : I) : ℝ) * (1 - capRadius ‖a‖ / ‖a‖) : ℝ) • a = capRadius ‖w‖ • (s :
        EuclideanSpace ℝ (Fin 3)) := by
      rw [← has, smul_smul, haw]
      congr 1
      simp [div_eq_mul_inv]
    show planePart (squash r ((1 - ((1 : I) : ℝ) * (1 - capRadius ‖a‖ / ‖a‖) : ℝ) • a)) = _
    rw [h3, squash, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hR.le, map_smul,
      map_smul, smul_smul]

/-- The new map is smooth in the sphere tube. -/
theorem contMDiffAt_sphere (h : IsFibreCircle f s r ψ x U) (hr : 0 < r)
    (hU : IsCircleTube M U) (hG : HandleCalculus.Wall.IsSphereTube M' G)
    (hK : ∀ p : CircleModel, p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ K (U p))
    (hKG : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      K (U (a, θ)) = G (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    (hgU : ∀ p, p.1 ≠ 0 → g (K (U p)) = fibreHomotopy r ψ x (1, p))
    (hgG : ∀ s w, ‖w‖ ≤ 1 / 2 → g (G (s, w)) = ψ (0, planePart (squash r s))) (q : SphereModel) :
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g (G q) := by
  by_cases hq : q.2 = 0
  · refine Manifold.contMDiffAt_of_eventually_comp_eq (hG.isLocalDiffeomorph q)
      (b := fun q => ψ (0, planePart (squash r q.1))) ?_ ?_
    · exact h.isCellTube.isLocalDiffeomorph.contMDiff.contMDiffAt.comp q
        (contMDiffAt_const.prodMk (planePart.contMDiff.contMDiffAt.comp q
          ((isLocalDiffeomorph_squash hr).contMDiff.contMDiffAt.comp q
            ((contMDiff_coe_sphere (m := ∞)).contMDiffAt.comp q contMDiffAt_fst))))
    · filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_lt
        continuousAt_const (show ‖q.2‖ < 1 / 2 by rw [hq, norm_zero]; norm_num)] with p hp
      exact hgG p.1 p.2 (le_of_lt hp)
  · obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords hq
    rw [← haθ, ← hKG a ha θ]
    refine Manifold.contMDiffAt_of_eventually_comp_eq (a := K ∘ U)
      ((hU.isLocalDiffeomorph (a, θ)).comp _ _ (hK _ ha)) (h.contMDiffAt_fibreHomotopy hr ha) ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds (x := (a, θ)) ha] with p hp
    exact hgU p hp

/-- The points of the sphere tube over the triangle. -/
theorem apply_sphere_mem_iff (h : IsFibreCircle f s r ψ x U) (hr : 0 < r)
    (hKG : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      K (U (a, θ)) = G (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    (hgU : ∀ p, p.1 ≠ 0 → g (K (U p)) = fibreHomotopy r ψ x (1, p))
    (hgG : ∀ s w, ‖w‖ ≤ 1 / 2 → g (G (s, w)) = ψ (0, planePart (squash r s))) (q : SphereModel) :
    g (G q) ∈ T.simplex s.1 ↔ planePart q.1 = 0 := by
  obtain ⟨c, hc, h1⟩ := exists_apply_sphere hr hKG hgU hgG q.2
  obtain ⟨y, hy⟩ := h1 q.1
  rw [show g (G q) = _ from hy, h.mem_iff, smul_eq_zero, or_iff_right hc.ne']

/-- **The new map is regular over the triangle** in the sphere tube. -/
theorem isRegularOver_sphere (h : IsFibreCircle f s r ψ x U) (hr : 0 < r)
    (hU : IsCircleTube M U) (hG : HandleCalculus.Wall.IsSphereTube M' G)
    (hK : ∀ p : CircleModel, p.1 ≠ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ K (U p))
    (hKG : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      K (U (a, θ)) = G (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    (hgU : ∀ p, p.1 ≠ 0 → g (K (U p)) = fibreHomotopy r ψ x (1, p))
    (hgG : ∀ s w, ‖w‖ ≤ 1 / 2 → g (G (s, w)) = ψ (0, planePart (squash r s))) {q : SphereModel}
    (hq : planePart q.1 = 0) : IsRegularOver g (T.simplex s.1) (G q) := by
  obtain ⟨c, hc, h1⟩ := exists_apply_sphere hr hKG hgU hgG q.2
  have hψ := h.isCellTube
  have hg : ∀ᶠ z in 𝓝 (G q), ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ g z := by
    filter_upwards [hG.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self q)]
    rintro _ ⟨q', rfl⟩
    exact h.contMDiffAt_sphere hr hU hG hK hKG hgU hgG q'
  refine ⟨ψ, hψ, h.mem_iff, ?_, hg, ?_⟩
  · obtain ⟨y, hy⟩ := h1 q.1
    exact ⟨_, hy.symm⟩
  -- a disc normal to the fibre
  have hq0 : (q.1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := congrArg (fun v => v 0) hq
  have hq1 : (q.1 : EuclideanSpace ℝ (Fin 3)) 1 = 0 := congrArg (fun v => v 1) hq
  let a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun v =>
    !₂[v 0, v 1, (q.1 : EuclideanSpace ℝ (Fin 3)) 2]
  have ha : ContDiff ℝ ∞ a := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff, contDiff_const]
  have ha0 : a 0 = q.1 := by
    ext i
    fin_cases i
    exacts [hq0.symm, hq1.symm, rfl]
  have hq2 : (q.1 : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h2 := EuclideanSpace.norm_sq_eq (q.1 : EuclideanSpace ℝ (Fin 3))
    rw [norm_eq_of_mem_sphere] at h2
    simpa [Fin.sum_univ_three, hq0, hq1] using h2.symm
  have han : ∀ v, ‖a v‖ = √(1 + ‖v‖ ^ 2) := fun v => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [a, Fin.sum_univ_three, hq2]
    ring
  have han0 : ∀ v, a v ≠ 0 := fun v => norm_ne_zero_iff.1 (by rw [han]; positivity)
  let j : EuclideanSpace ℝ (Fin 2) → M'.carrier := fun v =>
    G (Schoenflies.sphereRetraction 2 (a v), q.2)
  have hj0 : j 0 = G q := by
    show G (Schoenflies.sphereRetraction 2 (a 0), q.2) = _
    rw [ha0, Schoenflies.sphereRetraction_coe]
  have hj : MDifferentiableAt (𝓡 2) (𝓡∂ 4) j 0 :=
    ((hG.isLocalDiffeomorph _).mdifferentiableAt (by simp)).comp 0
      ((((Schoenflies.contMDiffAt_sphereRetraction (han0 0)).mdifferentiableAt (by simp)).comp 0
        (ha.contMDiff.contMDiffAt.mdifferentiableAt (by simp))).prodMk mdifferentiableAt_const)
  have hν : (fun z => (invFun ψ (g z)).2) ∘ j = fun v => c • squash 1 v := funext fun v => by
    obtain ⟨y, hy⟩ := h1 (Schoenflies.sphereRetraction 2 (a v))
    have h2 : planePart (a v) = v := by ext i; fin_cases i <;> rfl
    show (invFun ψ (g (G _))).2 = _
    rw [hy, leftInverse_invFun hψ.injective, Schoenflies.coe_sphereRetraction (han0 v), map_smul,
      h2, han, squash, one_div]
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓡 2) (fun z => (invFun ψ (g z)).2) (j 0) := by
    obtain ⟨y, hy⟩ := h1 q.1
    have h2 := (hψ.isLocalDiffeomorphAt_invFun (y, c • planePart q.1)).contMDiffAt
    rw [← hy, ← hj0] at h2
    rw [← hj0] at hg
    exact (contMDiffAt_snd.comp _ (h2.comp _ hg.self_of_nhds)).mdifferentiableAt (by simp)
  have h3 := hd.hasMFDerivAt.comp 0 hj.hasMFDerivAt
  have h4 : HasMFDerivAt (𝓡 2) (𝓡 2) ((fun z => (invFun ψ (g z)).2) ∘ j) 0
      (c • (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
    rw [hν]
    exact ((HandleCalculus.Wall.hasFDerivAt_squash_zero 1).const_smul c).hasMFDerivAt
  have h5 := hasMFDerivAt_unique h3 h4
  rw [← hj0]
  refine fun v => ⟨mfderiv (𝓡 2) (𝓡∂ 4) j 0 (c⁻¹ • v), (DFunLike.congr_fun h5 _).trans ?_⟩
  show c • (1 : ℝ) • c⁻¹ • v = v
  rw [one_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

end IsFibreCircle

end HandleCalculus.Gompf
