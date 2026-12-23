/-
The map of a half space onto the upper half of a spun domain.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageSurfaces
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunFrame
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The map of the upper fan of a spun domain

The half space `v₂ ≥ 0` is mapped onto the upper half of a spun domain: the vertical line over
`(v₀, v₁)` goes to the curve over the line `l = v₁ + 1` on the surface with the parameter `S = -v₀`,
which is parametrised by the heights of `PageLines.heights`.

## Main definitions

* `FurtherProofs.KuperbergHennings.PageLines.fanMap`: the map.

## Main results

* `PageLines.continuousOn_fanMap`, `contMDiffAt_fanMap`, `bijective_mfderiv_fanMap`, `injOn_fanMap`:
  the map is continuous, and a diffeomorphism of the open half space onto its image.
* `PageLines.valDeriv_mfderiv_fanMap`, `exists_fderiv_fanParam`: its differential.
-/

open Set Filter Manifold Manifold.SpunDomain
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergHennings

namespace PageLines

variable {f : Plane → ℝ} {slit base top : Set Plane} (L : PageLines f slit base top)

/-- The line, the surface and the height of a point of the half space. -/
def fanParam (v : Space) : (ℝ × ℝ) × ℝ :=
  ((v 1 + 1, -v 0), heightInv 1 L.heights (v 1 + 1, -v 0) (v 2))

open Classical in
/-- The fan of the upper half of the spun domain. -/
def fanMap (h : IsDefining f) (x₀ : h.Carrier) (v : Space) : h.Carrier :=
  if hv : spinFun f (L.spunPoint (L.fanParam v)) = 0 then h.point _ hv else x₀

variable {L} (h : IsDefining f) {x₀ : h.Carrier}

include h in
/-- The parameters are on the line or at its end. -/
theorem onLine_fanParam {v : Space} (hv : 0 ≤ v 2) : L.OnLine (L.fanParam v) := by
  obtain ⟨h1, h2, h3⟩ := heightInv_mem (L := L) h (v 1 + 1, -v 0) hv
  exact ⟨h1, h2, h3⟩

/-- The coordinates of the map. -/
theorem val_fanMap {v : Space} (hv : 0 ≤ v 2) :
    h.val (L.fanMap h x₀ v) = L.spunPoint (L.fanParam v) := by
  rw [fanMap, dif_pos (spinFun_spunPoint (onLine_fanParam h hv).depthSq_nonneg)]
  rfl

include h in
/-- The parameters depend continuously on the point of the half space. -/
theorem continuousOn_fanParam : ContinuousOn L.fanParam {v | 0 ≤ v 2} := by
  have h1 : Continuous fun v : Space => ((v 1 + 1, -v 0), v 2) := by fun_prop
  have h2 : Continuous fun v : Space => (v 1 + 1, -v 0) := by fun_prop
  exact h2.continuousOn.prodMk
    ((isHeight (L := L) h).continuousOn_heightInv.comp h1.continuousOn fun v hv => hv)

/-- **The map is continuous** on the closed half space. -/
theorem continuousOn_fanMap : ContinuousOn (L.fanMap h x₀) {v | 0 ≤ v 2} := by
  refine h.isEmbedding_val.continuousOn_iff.2 (ContinuousOn.congr (fun v hv => ?_)
    fun v hv => val_fanMap h hv)
  exact ((onLine_fanParam h hv).continuousAt_spunPoint h).comp_continuousWithinAt
    (continuousOn_fanParam h v hv)

section Interior

variable {v : Space} (hv : 0 < v 2)

include hv h

/-- On the open half space the last coordinate is positive. -/
theorem depthSq_fanParam_pos : 0 < L.depthSq (L.fanParam v) :=
  (onLine_fanParam h hv.le).depthSq_pos_iff.2 (heightInv_pos h (v 1 + 1, -v 0) hv).2

/-- On the open half space the line has not reached a slit. -/
theorem gap_fanParam_pos : 0 < L.gap ((L.fanParam v).1.1, (L.fanParam v).2) :=
  (heightInv_pos h (v 1 + 1, -v 0) hv).1

/-- The height is the last coordinate. -/
theorem heights_fanParam : L.heights (L.fanParam v).1 (L.fanParam v).2 = v 2 :=
  (isHeight (L := L) h).apply_heightInv hv.le

/-- The parameters depend smoothly on the point of the open half space. -/
theorem contDiffAt_fanParam : ContDiffAt ℝ ∞ L.fanParam v := by
  have h1 : ContDiff ℝ ∞ fun v : Space => ((v 1 + 1, -v 0), v 2) := by
    have := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff (n := ∞)
    exact (((this 1).add contDiff_const).prodMk (this 0).neg).prodMk (this 2)
  exact (contDiff_fst.comp h1).contDiffAt.prodMk (ContDiffAt.comp
    (g := Function.uncurry (heightInv 1 L.heights)) v
      ((isHeight (L := L) h).contDiffAt_heightInv hv) h1.contDiffAt)

/-- **The map is smooth** on the open half space. -/
theorem contMDiffAt_fanMap : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (L.fanMap h x₀) v := by
  refine h.contMDiffAt_of_comp_val (ContDiffAt.contMDiffAt ?_)
  refine (ContDiffAt.comp (g := L.spunPoint) v ((onLine_fanParam h hv.le).contDiffAt_spunPoint h
    (depthSq_fanParam_pos h hv)) (contDiffAt_fanParam h hv)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    ).mem_nhds hv] with w hw using val_fanMap h (le_of_lt hw)

/-- The differential of the map. -/
theorem valDeriv_mfderiv_fanMap (w : Space) :
    valDeriv h _ (mfderiv (𝓡 3) (𝓡 3) (L.fanMap h x₀) v w) =
      fderiv ℝ L.spunPoint (L.fanParam v) (fderiv ℝ L.fanParam v w) := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, Ambient) (fun v => h.val (L.fanMap h x₀ v)) v = _ :=
    mfderiv_comp (f := L.fanMap h x₀) v (h.contMDiff_val.mdifferentiableAt (by simp))
      ((contMDiffAt_fanMap h hv).mdifferentiableAt (by simp))
  have e : (fun v => h.val (L.fanMap h x₀ v)) =ᶠ[𝓝 v] fun v => L.spunPoint (L.fanParam v) := by
    filter_upwards [(isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).mem_nhds hv] with w hw
    exact val_fanMap h (le_of_lt hw)
  have h2 : HasFDerivAt (fun v => L.spunPoint (L.fanParam v)) _ v :=
    HasFDerivAt.comp v (((onLine_fanParam h hv.le).contDiffAt_spunPoint h
      (depthSq_fanParam_pos h hv)).differentiableAt (by simp)).hasFDerivAt
      ((contDiffAt_fanParam h hv).differentiableAt (by simp)).hasFDerivAt
  rw [mfderiv_eq_fderiv, e.fderiv_eq, h2.fderiv] at h1
  exact (congrArg (fun l : Space →L[ℝ] Ambient => l w) h1).symm

/-- The velocity of the parameters along the vertical lines. -/
theorem exists_fderiv_fanParam : ∃ c : ℝ, 0 < c ∧
    fderiv ℝ L.fanParam v (EuclideanSpace.single 2 1) = c • ((0 : ℝ × ℝ), (1 : ℝ)) := by
  have hz := isHeight (L := L) h
  have h1 := hz.hasDerivAt_heightInv (q := (v 1 + 1, -v 0)) hv
  have h2 := hz.deriv_pos (hz.heightInv_lt hv.le) ((hz.apply_heightInv (q := (v 1 + 1, -v 0))
    hv.le).symm ▸ hv)
  refine ⟨_, inv_pos.2 h2, ?_⟩
  have h3 := HasFDerivAt.hasLineDerivAt ((contDiffAt_fanParam (L := L) h hv).differentiableAt
    (by simp)).hasFDerivAt (EuclideanSpace.single 2 1)
  have h4 : HasDerivAt (fun t => heightInv 1 L.heights (v 1 + 1, -v 0) (v 2 + t)) _ 0 :=
    HasDerivAt.comp_const_add (v 2) 0 (by rwa [add_zero])
  have h5 : HasDerivAt (fun t => ((v 1 + 1, -v 0),
      heightInv 1 L.heights (v 1 + 1, -v 0) (v 2 + t))) ((0 : ℝ × ℝ), _) 0 :=
    (hasDerivAt_const (0 : ℝ) (v 1 + 1, -v 0)).prodMk h4
  refine (HasDerivAt.unique h3 (HasDerivAt.congr_of_eventuallyEq h5
    (.of_forall fun t => ?_))).trans ?_
  · simp [fanParam]
  · simp

/-- The differential of the parameters is injective. -/
theorem fderiv_fanParam_eq_zero {w : Space} (hw : fderiv ℝ L.fanParam v w = 0) : w = 0 := by
  obtain ⟨c, hc, hc'⟩ := exists_fderiv_fanParam (L := L) h hv
  have h1 : HasFDerivAt (fun v : Space => (v 1 + 1, -v 0)) ((EuclideanSpace.proj (𝕜 := ℝ)
      (1 : Fin 3)).prod (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.add_const 1).prodMk
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.neg
  have h2 := ((contDiffAt_fanParam (L := L) h hv).differentiableAt
    (by simp)).hasFDerivAt.fst.unique h1
  have h3 := (congrArg (fun l : Space →L[ℝ] ℝ × ℝ => l w) h2).symm.trans (congrArg Prod.fst hw)
  have h4 : w 1 = 0 := congrArg Prod.fst h3
  have h5 : w 0 = 0 := neg_eq_zero.1 (congrArg Prod.snd h3)
  have h6 : w = w 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [h4, h5]
  rw [h6, map_smul, hc', smul_smul] at hw
  have h7 := congrArg Prod.snd hw
  simp [hc.ne'] at h7
  rw [h6, h7, zero_smul]

/-- **The map is an immersion** on the open half space. -/
theorem bijective_mfderiv_fanMap :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (L.fanMap h x₀) v) := by
  have h1 : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (L.fanMap h x₀) v) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => fderiv_fanParam_eq_zero (L := L) h hv
      ((onLine_fanParam (L := L) h hv.le).fderiv_spunPoint_eq_zero h (depthSq_fanParam_pos h hv)
        ((valDeriv_mfderiv_fanMap (L := L) (x₀ := x₀) h hv w).symm.trans ?_))
    rw [hw]
    exact map_zero _
  let A : Space ≃ₗ[ℝ] Space := LinearEquiv.ofInjectiveEndo
    (mfderiv (𝓡 3) (𝓡 3) (L.fanMap h x₀) v).toLinearMap h1
  exact ⟨h1, A.surjective⟩

end Interior

/-- **The map is injective** on the open half space. -/
theorem injOn_fanMap : InjOn (L.fanMap h x₀) {v | 0 < v 2} := fun v hv w hw hvw => by
  have hv' : 0 < v 2 := hv
  have hw' : 0 < w 2 := hw
  have h1 := (val_fanMap h hv'.le).symm.trans ((congrArg h.val hvw).trans (val_fanMap h hw'.le))
  have h2 : (L.fanParam v).2 = (L.fanParam w).2 := congrArg (fun p : Ambient => p.1 1) h1
  have h3 : L.pos ((L.fanParam v).1.1, (L.fanParam v).2) =
      L.pos ((L.fanParam w).1.1, (L.fanParam w).2) := congrArg (fun p : Ambient => p.1 0) h1
  have h4 : (L.fanParam v).1.2 * L.spread ((L.fanParam v).1.1, (L.fanParam v).2) =
      (L.fanParam w).1.2 * L.spread ((L.fanParam w).1.1, (L.fanParam w).2) :=
    congrArg (fun p : Ambient => p.2 0) h1
  have H := onLine_fanParam (L := L) h hv'.le
  have h5 : (L.fanParam v).1.1 = (L.fanParam w).1.1 := by
    rw [← h2] at h3
    refine L.injective _ _ _ H.lt (gap_fanParam_pos h hv') ?_ (apply_neg (q := ((L.fanParam v).1.1,
      (L.fanParam v).2)) H.lt (H.depthSq_pos_iff.1 (depthSq_fanParam_pos h hv'))) h3
    rw [h2]
    exact gap_fanParam_pos h hw'
  rw [← h5, ← h2] at h4
  have h6 := mul_right_cancel₀ H.spread_pos.ne' h4
  have h7 : L.fanParam v = L.fanParam w := Prod.ext (Prod.ext h5 h6) h2
  have h8 := heights_fanParam (L := L) h hv'
  rw [h7, heights_fanParam h hw'] at h8
  ext i
  fin_cases i
  · exact neg_injective h6
  · exact add_right_cancel h5
  · exact h8.symm

end PageLines

end FurtherProofs.KuperbergHennings

end
