/-
Motions of the cube that carry an embedded cube to a small cube.
-/
import Canon.Lemmas.Kirby.DiskValue.Core
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Embedded cubes

A cube that is embedded into the open cube, with its orientation, is carried to a small cube in the
middle by a motion of the open cube.  This is the disc theorem, for the norm with cubes as balls.

## Main results

* `Kirby.DiskValue.exists_motion_to_cube`: the motion.
-/

open Set Filter Function Metric RibbonGraphB Manifold FurtherNotions.CubeReplace
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- The map that applies a function to every coordinate of the space. -/
def coordwise (k : ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (k x.1, k x.2.1, k x.2.2)

theorem contDiffOn_coordwise {k : ℝ → ℝ} {S : Set ℝ} (hk : ContDiffOn ℝ ∞ k S) :
    ContDiffOn ℝ ∞ (coordwise k) (S ×ˢ S ×ˢ S) :=
  (hk.comp contDiff_fst.contDiffOn fun _ h => h.1).prodMk
    ((hk.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun _ h => h.2.1).prodMk
      (hk.comp (contDiff_snd.comp contDiff_snd).contDiffOn fun _ h => h.2.2))

theorem det3_coordwise_pos {k : ℝ → ℝ} (hk : Differentiable ℝ k) (hk' : ∀ t, 0 < deriv k t)
    (x : ℝ × ℝ × ℝ) : 0 < det3 (fderiv ℝ (coordwise k) x (1, 0, 0))
      (fderiv ℝ (coordwise k) x (0, 1, 0)) (fderiv ℝ (coordwise k) x (0, 0, 1)) := by
  have h1 := (hk x.1).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
  have h2 := (hk x.2.1).hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).fst)
  have h3 := (hk x.2.2).hasDerivAt.comp_hasFDerivAt x
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)).snd)
  have hf : HasFDerivAt (coordwise k) _ x := h1.prodMk (h2.prodMk h3)
  have := mul_pos (hk' x.1) (mul_pos (hk' x.2.1) (hk' x.2.2))
  rw [hf.fderiv]
  simpa [det3] using this

/-- A smooth increasing function from the line onto an interval. -/
theorem exists_squeeze : ∃ k l : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (∀ t, 0 < deriv k t) ∧
    (∀ t, k t ∈ Ioo (0 : ℝ) 1) ∧ ContDiffOn ℝ ∞ l (Ioo 0 1) ∧ (∀ t, l (k t) = t) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, k (l s) = s) ∧ ∀ t, |t| ≤ 2 → k t = 1 / 2 + t / 8 := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hfix, -⟩ :=
    exists_radialSqueeze (E := ℝ) (b := 4) (c := 2) (by norm_num) (by norm_num)
  have hmono : StrictMono ψ := by
    rcases hψ.continuous.strictMono_of_inj (LeftInverse.injective hσψ) with h | h
    · exact h
    · have := h (zero_lt_one (α := ℝ))
      rw [hfix 0 (by simp), hfix 1 (by simp)] at this
      linarith
  have hψ' : ∀ t, 0 < deriv ψ t := fun t => by
    refine (hmono.monotone.deriv_nonneg).lt_of_ne fun h => ?_
    have h1 := ((hσ.contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb t)))).differentiableAt
      (by simp)).hasDerivAt.comp t (hψ.differentiable (by simp) t).hasDerivAt
    rw [← h, mul_zero] at h1
    exact zero_ne_one (h1.unique ((hasDerivAt_id t).congr_of_eventuallyEq (.of_forall hσψ)))
  have hb : ∀ s ∈ Ioo (0 : ℝ) 1, ‖8 * (s - 1 / 2)‖ < 4 := fun s hs => by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  refine ⟨fun t => 1 / 2 + ψ t / 8, fun s => σ (8 * (s - 1 / 2)),
    contDiff_const.add (hψ.div_const 8), fun t => ?_, fun t => ?_,
    hσ.comp (by fun_prop) fun s hs => mem_ball_zero_iff.2 (hb s hs), fun t => ?_, fun s hs => ?_,
    fun t ht => ?_⟩
  · rw [(((hψ.differentiable (by simp) t).hasDerivAt.div_const 8).const_add _).deriv]
    exact div_pos (hψ' t) (by norm_num)
  · have := abs_lt.1 (hψb t)
    constructor <;> linarith
  · show σ (8 * (1 / 2 + ψ t / 8 - 1 / 2)) = t
    rw [show 8 * (1 / 2 + ψ t / 8 - 1 / 2) = ψ t by ring, hσψ]
  · show 1 / 2 + ψ (σ (8 * (s - 1 / 2))) / 8 = s
    rw [hψσ _ (hb s hs)]
    ring
  · show 1 / 2 + ψ t / 8 = _
    rw [hfix t ht]

/-- **Embedded cubes are carried to a small cube** by motions of the open cube. -/
theorem exists_motion_to_cube {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hinj : InjOn Φ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))) :
    ∃ M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube M ∧
      ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), M 1 (Φ x) = midBox (1 / 8) (1 / 8) (1 / 8) x := by
  obtain ⟨k, l, hk, hk', hkI, hl, hlk, hkl, hkm⟩ := exists_squeeze
  obtain ⟨Ψ, hΨ, hleft, -⟩ := exists_inverse hΦ hinj hmem hdet
  have hcube : (openCube : Set (ℝ × ℝ × ℝ)) = Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Ioo 0 1 := by
    ext x
    exact and_assoc
  have hκ : ContDiff ℝ ∞ (coordwise k) := by
    have := contDiffOn_coordwise (S := univ) hk.contDiffOn
    rwa [univ_prod_univ, univ_prod_univ, contDiffOn_univ] at this
  have hκd := hκ.differentiable (by simp)
  have hΦd := hΦ.differentiable (by simp)
  have hκl : ∀ x ∈ openCube, coordwise k (coordwise l x) = x := fun x hx =>
    Prod.ext (hkl _ hx.1.1) (Prod.ext (hkl _ hx.1.2) (hkl _ hx.2))
  have hlκ : ∀ x, coordwise l (coordwise k x) = x := fun x =>
    Prod.ext (hlk _) (Prod.ext (hlk _) (hlk _))
  have hlo : ContDiffOn ℝ ∞ (coordwise l) openCube := by
    rw [hcube]
    exact contDiffOn_coordwise hl
  -- the cube as a ball
  set a : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => (1 / 2 : ℝ) • (u + 1) with ha
  have has : ContDiff ℝ ∞ a := (contDiff_id.add contDiff_const).const_smul _
  have had : ∀ u v, fderiv ℝ a u v = (1 / 2 : ℝ) • v := fun u v => by
    have h : HasFDerivAt a ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ _) u :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).add_const 1).const_smul (1 / 2 : ℝ)
    rw [h.fderiv]
    rfl
  have haa : ∀ x, a ((2 : ℝ) • x - 1) = x := fun x => by
    rw [ha]
    simp only [sub_add_cancel, smul_smul]
    norm_num
  have hball : ∀ u ∈ closedBall (0 : ℝ × ℝ × ℝ) 1, a u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun u hu => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hu
    simp only [Real.norm_eq_abs, abs_le] at hu
    simp only [ha, mem_Icc, Prod.le_def]
    simp
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith
  set W : Set (ℝ × ℝ × ℝ) := a ⁻¹' (Φ ⁻¹' openCube ∩ interior {x | Ψ (Φ x) = x}) with hW
  have hWo : IsOpen W := ((isOpen_openCube'.preimage hΦ.continuous).inter isOpen_interior).preimage
    has.continuous
  have hDW : closedBall (0 : ℝ × ℝ × ℝ) 1 ⊆ W := fun u hu =>
    ⟨hmem _ (hball u hu), mem_interior_iff_mem_nhds.2 (hleft _ (hball u hu))⟩
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => coordwise l (Φ (a u)) with hf
  have hfs : ContDiffOn ℝ ∞ f W := hlo.comp (hΦ.comp has).contDiffOn fun u hu => hu.1
  have hκf : ∀ u ∈ W, coordwise k (f u) = Φ (a u) := fun u hu => hκl _ hu.1
  have hleft' : ∀ u ∈ W, (2 : ℝ) • Ψ (coordwise k (f u)) - 1 = u := fun u hu => by
    rw [hκf u hu, interior_subset hu.2, ha, smul_smul]
    norm_num
  have hfd : ∀ u ∈ W, DifferentiableAt ℝ f u := fun u hu =>
    (hfs.contDiffAt (hWo.mem_nhds hu)).differentiableAt (by simp)
  have hfdet : ∀ u ∈ closedBall (0 : ℝ × ℝ × ℝ) 1, 0 < det3 (fderiv ℝ f u (1, 0, 0))
      (fderiv ℝ f u (0, 1, 0)) (fderiv ℝ f u (0, 0, 1)) := fun u hu => by
    have h1 : fderiv ℝ (coordwise k ∘ f) u = fderiv ℝ (Φ ∘ a) u :=
      EventuallyEq.fderiv_eq (eventually_of_mem (hWo.mem_nhds (hDW hu)) hκf)
    have h2 := det3_comp_pos (f := a) (g := Φ) (x := u) (has.differentiable (by simp) u) (hΦd _)
      (by simp [had, det3]) (hdet _ (hball u hu))
    simp only [← h1, fderiv_comp u (hκd _) (hfd u (hDW hu)), ContinuousLinearMap.comp_apply] at h2
    rw [det3_map] at h2
    exact (mul_pos_iff_of_pos_left (det3_coordwise_pos (hk.differentiable (by simp)) hk' _)).1 h2
  obtain ⟨Θ, hΘ, hΘf⟩ := exists_supportedFamily_eqOn_ball hWo hDW hfs
    (fun u hu v hv e => by
      have e' : f u = f v := e
      rw [← hleft' u hu, ← hleft' v hv, e'])
    (fun u hu => by
      have h1 := (((hΨ.comp hκ).differentiable (by simp) (f u)).hasFDerivAt.comp u
        (hfd u hu).hasFDerivAt).const_smul (2 : ℝ) |>.sub_const 1
      have h2 := h1.unique ((hasFDerivAt_id u).congr_of_eventuallyEq
        (eventually_of_mem (hWo.mem_nhds hu) hleft'))
      have h3 : Injective (fderiv ℝ f u) :=
        LeftInverse.injective (g := (2 : ℝ) • fderiv ℝ (Ψ ∘ coordwise k) (f u))
          fun v => DFunLike.congr_fun h2 v
      exact ⟨h3, LinearMap.injective_iff_surjective.1 h3⟩)
    ((hfdet 0 (mem_closedBall_self zero_le_one)).trans_eq (det3_eq_det _))
  obtain ⟨N, hN, hNκ⟩ := hΘ.exists_conj isOpen_univ hκ.contDiffOn (LeftInverse.injective hlκ).injOn
    fun u _ => by
      have h := injective_of_det3_pos _ (det3_coordwise_pos (hk.differentiable (by simp)) hk' u)
      exact ⟨h, LinearMap.injective_iff_surjective.1 h⟩
  obtain ⟨M, hM, hMN⟩ := (hN.mono (O' := openCube) (by
    rintro _ ⟨u, -, rfl⟩
    exact ⟨⟨hkI _, hkI _⟩, hkI _⟩)).exists_inverse
  refine ⟨M, hM, ?_⟩
  have hb : Continuous fun x : ℝ × ℝ × ℝ => (2 : ℝ) • x - 1 := by fun_prop
  refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
  have hxb : (2 : ℝ) • x - 1 ∈ closedBall (0 : ℝ × ℝ × ℝ) 1 := by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hx
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    simp only [Real.norm_eq_abs, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  filter_upwards [hb.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hΘf _ hxb),
    hb.continuousAt.eventually (hWo.mem_nhds (hDW hxb)),
    hb.continuousAt.eventually (closedBall_mem_nhds_of_mem (show (2 : ℝ) • x - 1 ∈ ball 0 2 from
      closedBall_subset_ball (by norm_num) hxb))] with y h1 h2 h3
  have h4 : a ((2 : ℝ) • y - 1) = y := haa y
  have h5 := hNκ 1 ((2 : ℝ) • y - 1) (mem_univ _)
  rw [h1, hκf _ h2, h4] at h5
  rw [dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h3
  rw [← h5, (hMN 1 _).1]
  refine Prod.ext ((hkm _ h3.1).trans ?_) (Prod.ext ((hkm _ h3.2.1).trans ?_)
    ((hkm _ h3.2.2).trans ?_)) <;> simp [midBox] <;> ring

end Kirby.DiskValue

end
