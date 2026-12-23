/-
The unit normal field of a regular level of a map that is the angle of a tube near a knot.
-/
import Canon.Lemmas.Knot.TubeAngleEdge
import Canon.Lemmas.Analysis.CircleValued
import Canon.Knot.Complement
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The unit normal field of a regular level

Let `ψ` be a smooth map from the complement of a knot `K` in `ℝ³` to the circle `ℝ / 4π` which,
near the knot, is twice the angle of a tube, up to a sign `σ = ± 1`, and let `c` be a regular
value of `ψ`.  The level set `ψ = c` with the knot is a surface with boundary curve the knot.
This file gives it a continuous field of unit normals: off the knot the normalised gradient of a
local real lift of `ψ`, and near the knot `σ` times the normalised gradient of the function
`Im (e^{-iθ₀} w)` of the disc coordinate `w` of the tube, which vanishes on the level set; on the
level set inside the tube the two agree.

## Main results

* `Knot.Tube.fderiv_lift_of_angleMap`: the differential of a local lift of such a map at a point
  of the tube off the core is `2σ Im (dw / w)`.
* `Knot.Tube.exists_normal_of_angleMap`: the field of unit normals.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- If a circle-valued map is, on a tube of radius `r` off the core, an integer multiple `σ` of
twice the angle of the disc coordinate `w`, then the differential of every smooth local lift of
the map at a point of that tube off the core is `2σ Im (dw / w)`. -/
theorem fderiv_lift_of_angleMap (T : Tube K) {σ : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)} {r : ℝ}
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ r →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)))
    {t : ℝ} {w : ℂ} (hw : w ≠ 0) (hwr : ‖w‖ < r) {N : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hN : IsOpen N) (hy : T 0 (t, w) ∈ N)
    (hg : ContDiffOn ℝ ∞ g N) (hgψ : ∀ y ∈ N, (g y : AddCircle (4 * Real.pi)) = ψ y)
    (u : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g (T 0 (t, w)) u =
      2 * σ * (fderiv ℝ (T.discCoordE 0) (T 0 (t, w)) u / w).im := by
  obtain ⟨V, A, hV, hwV, hVne, hA, hAarg, hAd⟩ := Complex.exists_contDiffOn_arg_branch hw
  set N₂ : Set (EuclideanSpace ℝ (Fin 3)) := T 0 '' (univ ×ˢ (V ∩ Metric.ball (0 : ℂ) r))
    with hN₂
  have hN₂open : IsOpen N₂ := T.isOpen_image_prod 0 (hV.inter Metric.isOpen_ball)
  have hN₂r : N₂ ⊆ range (T 0) := image_subset_range _ _
  have hyN₂ : T 0 (t, w) ∈ N₂ :=
    ⟨(t, w), ⟨mem_univ _, hwV, mem_ball_zero_iff.2 hwr⟩, rfl⟩
  have hWV : ∀ x ∈ N₂, T.discCoordE 0 x ∈ V := by
    rintro _ ⟨⟨t', w'⟩, ⟨-, hw', -⟩, rfl⟩
    rw [T.discCoordE_apply]
    exact hw'
  have hg₂ : ContDiffOn ℝ ∞ (fun x => 2 * (σ : ℝ) * A (T.discCoordE 0 x)) N₂ :=
    contDiffOn_const.mul (hA.comp ((T.contDiffOn_discCoordE 0).mono hN₂r) hWV)
  have hg₂ψ : ∀ y ∈ N₂, ((2 * (σ : ℝ) * A (T.discCoordE 0 y) : ℝ) : AddCircle (4 * Real.pi)) =
      ψ y := by
    rintro _ ⟨⟨t', w'⟩, ⟨-, hw', hw'r⟩, rfl⟩
    rw [T.discCoordE_apply, hT t' w' (hVne w' hw') (mem_ball_zero_iff.1 hw'r).le]
    obtain ⟨k, hk⟩ := hAarg w' hw'
    exact coe_two_mul_int_mul_eq hk σ
  rw [AddCircle.fderiv_eq_of_lifts hN hy hg hgψ hN₂open hyN₂ hg₂ hg₂ψ]
  have hWd : DifferentiableAt ℝ (T.discCoordE 0) (T 0 (t, w)) :=
    ((T.contDiffOn_discCoordE 0).contDiffAt
      ((T.isOpen_range 0).mem_nhds (mem_range_self _))).differentiableAt (by simp)
  have hAd' : DifferentiableAt ℝ A (T.discCoordE 0 (T 0 (t, w))) := by
    rw [T.discCoordE_apply]
    exact (hA.contDiffAt (hV.mem_nhds hwV)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fun x => A (T.discCoordE 0 x)) (T 0 (t, w)) =
      (fderiv ℝ A (T.discCoordE 0 (T 0 (t, w)))).comp
        (fderiv ℝ (T.discCoordE 0) (T 0 (t, w))) :=
    fderiv_comp (T 0 (t, w)) hAd' hWd
  have h2 : DifferentiableAt ℝ (fun x => A (T.discCoordE 0 x)) (T 0 (t, w)) :=
    hAd'.comp (T 0 (t, w)) hWd
  rw [fderiv_const_mul h2, smul_apply, h1, ContinuousLinearMap.comp_apply,
    T.discCoordE_apply, hAd w hwV, smul_eq_mul]

/-- The surface made of a knot and a regular level of a circle-valued map that is twice the angle
of a tube, up to sign, near the knot carries a continuous field of unit normals. -/
theorem exists_normal_of_angleMap (T : Tube K) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)} {r : ℝ} (hr : 0 < r)
    (hψ : AddCircle.HasSmoothLiftsOn ψ K.carrierᶜ)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ r →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)))
    {c : AddCircle (4 * Real.pi)} (hc : AddCircle.IsRegularValueOn ψ K.carrierᶜ c) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn ν (K.carrier ∪ {x | ψ x = c}) ∧
      (∀ p ∈ K.carrier ∪ {x | ψ x = c}, ‖ν p‖ = 1) ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ K.carrier ∪ {x | ψ x = c}) →
        HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 := by
  classical
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : ℝ, (c₀ : AddCircle (4 * Real.pi)) = c :=
    QuotientAddGroup.mk_surjective c
  set e : ℂ := Complex.exp (-(σ * c₀ / 2 : ℝ) * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set W : EuclideanSpace ℝ (Fin 3) → ℂ := T.discCoordE 0 with hW
  let Lf : ℂ →L[ℝ] ℝ := Complex.imCLM.comp (e • (1 : ℂ →L[ℝ] ℂ))
  have hLf : ∀ z : ℂ, Lf z = (e * z).im := fun z => by simp [Lf]
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Lf (W x) with hf
  set U : Set (EuclideanSpace ℝ (Fin 3)) := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) r) with hU
  have hUopen : IsOpen U := T.isOpen_image_prod 0 Metric.isOpen_ball
  have hUr : U ⊆ range (T 0) := image_subset_range _ _
  have hKcl : IsClosed K.carrier := K.isClosed_carrier
  have hmemK : ∀ t : ℝ, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  have hKU : K.carrier ⊆ U := by
    intro x hx
    simp only [Link.carrier, mem_iUnion, mem_range] at hx
    obtain ⟨a, t, h⟩ := hx
    exact ⟨(t, 0), ⟨mem_univ _, Metric.mem_ball_self hr⟩, by
      rw [T.core, ← h, Subsingleton.elim a 0]⟩
  set G : Set (EuclideanSpace ℝ (Fin 3)) :=
    K.carrier ∪ {x | ψ x = (c₀ : AddCircle (4 * Real.pi))} with hG
  -- the function `f` on the tube
  have hfU : ContDiffOn ℝ ∞ f U :=
    Lf.contDiff.comp_contDiffOn ((T.contDiffOn_discCoordE 0).mono hUr)
  have hWd : ∀ x ∈ U, DifferentiableAt ℝ W x := fun x hx =>
    ((T.contDiffOn_discCoordE 0).contDiffAt
      ((T.isOpen_range 0).mem_nhds (hUr hx))).differentiableAt (by simp)
  have hdf : ∀ x ∈ U, ∀ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ f x u = Lf (fderiv ℝ W x u) := by
    intro x hx u
    have h1 : fderiv ℝ f x = Lf.comp (fderiv ℝ W x) :=
      (Lf.hasFDerivAt.comp x (hWd x hx).hasFDerivAt).fderiv
    rw [h1]
    rfl
  have hdf0 : ∀ x ∈ U, fderiv ℝ f x ≠ 0 := by
    intro x hx h0
    obtain ⟨u, hu⟩ := T.exists_fderiv_discCoordE_eq 0 (hUr hx) (e⁻¹ * Complex.I)
    have h1 := hdf x hx u
    rw [h0, hu, hLf, mul_inv_cancel_left₀ he0] at h1
    simp at h1
  -- the knot and the level set in the coordinates of the tube
  have hkey : ∀ x ∈ U, (x ∈ K.carrier ↔ W x = 0) ∧
      (W x ≠ 0 → (ψ x = (c₀ : AddCircle (4 * Real.pi)) ↔
        (e * W x).im = 0 ∧ 0 ≤ (e * W x).re)) := by
    rintro _ ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    rw [hW, T.discCoordE_apply]
    refine ⟨⟨fun hK => ?_, ?_⟩, fun hz0 => ?_⟩
    · by_contra hz0
      simp only [Link.carrier, mem_iUnion, mem_range] at hK
      obtain ⟨a, s, h⟩ := hK
      exact T.apply_mem_compl_range 0 t hz0 ⟨s, by rw [← h, Subsingleton.elim a 0]⟩
    · rintro rfl
      rw [T.core]
      exact hmemK t
    · rw [hT t z hz0 (mem_ball_zero_iff.1 hz).le]
      exact coe_two_mul_arg_eq_iff hσ hz0 c₀
  have hfG : ∀ x ∈ G, x ∈ U → f x = 0 := by
    intro x hxG hxU
    obtain ⟨h1, h2⟩ := hkey x hxU
    change Lf (W x) = 0
    rw [hLf]
    by_cases hz : W x = 0
    · rw [hz]
      simp
    · rcases hxG with hx | hx
      · exact absurd (h1.1 hx) hz
      · exact ((h2 hz).1 hx).1
  -- local lifts off the knot
  have hlift : ∀ x ∈ K.carrierᶜ, ∃ (N : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → ℝ), IsOpen N ∧ x ∈ N ∧ N ⊆ K.carrierᶜ ∧
      ContDiffOn ℝ ∞ g N ∧ ∀ y ∈ N, (g y : AddCircle (4 * Real.pi)) = ψ y := by
    intro x hx
    obtain ⟨N, hN, hxN, g, hg, hgψ⟩ := hψ x hx
    exact ⟨N ∩ K.carrierᶜ, g, hN.inter hKcl.isOpen_compl, ⟨hxN, hx⟩, inter_subset_right,
      hg.mono inter_subset_left, fun y hy => hgψ y hy.1⟩
  choose! N g hNopen hxN hNK hg hgψ using hlift
  have hD : ∀ x ∈ K.carrierᶜ, ∀ y ∈ N x, fderiv ℝ (g y) y = fderiv ℝ (g x) y := by
    intro x hx y hy
    have hyK := hNK x hx hy
    exact AddCircle.fderiv_eq_of_lifts (hNopen y hyK) (hxN y hyK) (hg y hyK) (hgψ y hyK)
      (hNopen x hx) hy (hg x hx) (hgψ x hx)
  have hreg : ∀ x ∈ K.carrierᶜ, ψ x = (c₀ : AddCircle (4 * Real.pi)) →
      fderiv ℝ (g x) x ≠ 0 := fun x hx hxc =>
    hc x hx hxc (N x) (g x) (hNopen x hx) (hxN x hx) (hg x hx) (hgψ x hx)
  -- gradients and normalisation
  let grad : (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) → EuclideanSpace ℝ (Fin 3) := fun φ =>
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm φ
  have hgrad_inner : ∀ (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      inner ℝ (grad φ) w = φ w := fun φ w => InnerProductSpace.toDual_symm_apply
  have hgrad_cont : Continuous grad :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous
  have hgrad_ne : ∀ φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, φ ≠ 0 → grad φ ≠ 0 := fun φ hφ h =>
    hφ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h)
  have hgrad_smul : ∀ (a : ℝ) (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      grad (a • φ) = a • grad φ := fun a φ => by
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (a • φ) = _
    rw [map_smulₛₗ]
    rfl
  have hn_cont : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      ContinuousAt (fun u : EuclideanSpace ℝ (Fin 3) => NormedSpace.normalize u) v := fun v hv =>
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv)).smul continuousAt_id
  -- on the level inside the tube the two normals agree
  have hagree : ∀ x ∈ K.carrierᶜ, ∀ y ∈ N x, y ∈ U → y ∈ G →
      NormedSpace.normalize (grad (fderiv ℝ (g x) y)) =
        (σ : ℝ) • NormedSpace.normalize (grad (fderiv ℝ f y)) := by
    intro x hx y hy hyU hyG
    have hyK : y ∉ K.carrier := hNK x hx hy
    obtain ⟨h1, h2⟩ := hkey y hyU
    have hWy : W y ≠ 0 := fun h => hyK (h1.2 h)
    have hyc : ψ y = (c₀ : AddCircle (4 * Real.pi)) := hyG.resolve_left hyK
    obtain ⟨him, hre⟩ := (h2 hWy).1 hyc
    obtain ⟨⟨t, w⟩, ⟨-, hwr⟩, rfl⟩ := hyU
    rw [hW, T.discCoordE_apply] at hWy him hre
    set ρ : ℝ := (e * w).re with hρ
    have hew : e * w = (ρ : ℂ) := Complex.ext (by simp [hρ]) (by simp [him])
    have hρ0 : 0 < ρ := by
      refine lt_of_le_of_ne hre fun h => ?_
      rw [← h] at hew
      exact (mul_ne_zero he0 hWy) (by simpa using hew)
    have hfd : fderiv ℝ (g x) (T 0 (t, w)) = (2 * (σ : ℝ) / ρ) • fderiv ℝ f (T 0 (t, w)) := by
      ext u
      rw [T.fderiv_lift_of_angleMap hT hWy (mem_ball_zero_iff.1 hwr) (hNopen x hx) hy (hg x hx)
        (hgψ x hx) u, smul_apply,
        hdf _ ⟨(t, w), ⟨mem_univ _, hwr⟩, rfl⟩ u, hLf, smul_eq_mul]
      have h3 : fderiv ℝ (T.discCoordE 0) (T 0 (t, w)) u / w =
          e * fderiv ℝ W (T 0 (t, w)) u / (ρ : ℂ) := by
        rw [← hew, hW]
        field_simp
      rw [h3, Complex.div_ofReal_im]
      ring
    rw [hfd, hgrad_smul]
    rcases hσ with rfl | rfl
    · have ha : (0 : ℝ) < 2 * ((1 : ℤ) : ℝ) / ρ := by
        push_cast
        positivity
      rw [NormedSpace.normalize_smul_of_pos ha]
      push_cast
      rw [one_smul]
    · have ha : (0 : ℝ) < 2 / ρ := by positivity
      have h4 : (2 * ((-1 : ℤ) : ℝ) / ρ) • grad (fderiv ℝ f (T 0 (t, w))) =
          -((2 / ρ) • grad (fderiv ℝ f (T 0 (t, w)))) := by
        rw [← neg_smul]
        congr 1
        push_cast
        ring
      rw [h4, NormedSpace.normalize_neg, NormedSpace.normalize_smul_of_pos ha]
      push_cast
      rw [neg_one_smul]
  -- the normal field
  set ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    if x ∈ U then (σ : ℝ) • NormedSpace.normalize (grad (fderiv ℝ f x))
    else NormedSpace.normalize (grad (fderiv ℝ (g x) x)) with hν
  have hνU : ∀ x ∈ U, ν x = (σ : ℝ) • NormedSpace.normalize (grad (fderiv ℝ f x)) :=
    fun x hx => if_pos hx
  have hνN : ∀ x ∈ K.carrierᶜ, ∀ y ∈ N x, y ∈ G →
      ν y = NormedSpace.normalize (grad (fderiv ℝ (g x) y)) := by
    intro x hx y hy hyG
    by_cases hyU : y ∈ U
    · rw [hνU y hyU, hagree x hx y hy hyU hyG]
    · rw [hν]
      simp only [if_neg hyU]
      rw [hD x hx y hy]
  have hσ1 : |(σ : ℝ)| = 1 := by
    rcases hσ with rfl | rfl <;> simp
  refine ⟨ν, ?_, ?_, ?_⟩
  · -- continuity
    intro x hxG
    by_cases hxU : x ∈ U
    · have h1 : ContinuousAt (fun y => fderiv ℝ f y) x :=
        (hfU.continuousOn_fderiv_of_isOpen hUopen (by simp)).continuousAt
          (hUopen.mem_nhds hxU)
      have h2 : ContinuousAt (fun y => grad (fderiv ℝ f y)) x :=
        hgrad_cont.continuousAt.comp h1
      have h3 : ContinuousAt (fun y => NormedSpace.normalize (grad (fderiv ℝ f y))) x :=
        ContinuousAt.comp (f := fun y => grad (fderiv ℝ f y))
          (hn_cont _ (hgrad_ne _ (hdf0 x hxU))) h2
      have h4 : ContinuousAt (fun y => (σ : ℝ) •
          NormedSpace.normalize (grad (fderiv ℝ f y))) x := h3.const_smul (σ : ℝ)
      refine (h4.congr ?_).continuousWithinAt
      filter_upwards [hUopen.mem_nhds hxU] with y hy
      rw [hνU y hy]
    · have hxK : x ∈ K.carrierᶜ := fun h => hxU (hKU h)
      have hxc : ψ x = (c₀ : AddCircle (4 * Real.pi)) := hxG.resolve_left hxK
      have h1 : ContinuousAt (fun y => fderiv ℝ (g x) y) x :=
        ((hg x hxK).continuousOn_fderiv_of_isOpen (hNopen x hxK) (by simp)).continuousAt
          ((hNopen x hxK).mem_nhds (hxN x hxK))
      have h2 : ContinuousAt (fun y => grad (fderiv ℝ (g x) y)) x :=
        hgrad_cont.continuousAt.comp h1
      have h3 : ContinuousAt (fun y =>
          NormedSpace.normalize (grad (fderiv ℝ (g x) y))) x :=
        ContinuousAt.comp (f := fun y => grad (fderiv ℝ (g x) y))
          (hn_cont _ (hgrad_ne _ (hreg x hxK hxc))) h2
      refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ (hνN x hxK x (hxN x hxK) hxG)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((hNopen x hxK).mem_nhds (hxN x hxK)),
        self_mem_nhdsWithin] with y hy hyG
      exact hνN x hxK y hy hyG
  · -- unit length
    intro x hxG
    by_cases hxU : x ∈ U
    · rw [hνU x hxU, norm_smul, Real.norm_eq_abs, hσ1, one_mul,
        NormedSpace.norm_normalize (hgrad_ne _ (hdf0 x hxU))]
    · have hxK : x ∈ K.carrierᶜ := fun h => hxU (hKU h)
      have hxc : ψ x = (c₀ : AddCircle (4 * Real.pi)) := hxG.resolve_left hxK
      rw [hνN x hxK x (hxN x hxK) hxG, NormedSpace.norm_normalize (hgrad_ne _ (hreg x hxK hxc))]
  · -- orthogonality to the one-sided velocities
    intro γ w hγ hγ'
    have hxG : γ 0 ∈ G := hγ 0 le_rfl
    have hcont : ContinuousWithinAt γ (Ici 0) 0 := hγ'.continuousWithinAt
    have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 self_mem_Ici
    by_cases hxU : γ 0 ∈ U
    · have h1 : HasDerivWithinAt (f ∘ γ) (fderiv ℝ f (γ 0) w) (Ici 0) 0 :=
        ((hfU.contDiffAt (hUopen.mem_nhds hxU)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivWithinAt 0 hγ'
      have h2 : HasDerivWithinAt (f ∘ γ) 0 (Ici 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_
          (hfG _ hxG hxU)
        filter_upwards [hcont.preimage_mem_nhdsWithin (hUopen.mem_nhds hxU),
          self_mem_nhdsWithin] with s hsU hs
        exact hfG _ (hγ s hs) hsU
      have h3 : fderiv ℝ f (γ 0) w = 0 := huniq.eq_deriv _ h1 h2
      rw [hνU _ hxU, NormedSpace.normalize, real_inner_smul_left, real_inner_smul_left,
        hgrad_inner, h3, mul_zero, mul_zero]
    · have hxK : γ 0 ∈ K.carrierᶜ := fun h => hxU (hKU h)
      have hxc : ψ (γ 0) = (c₀ : AddCircle (4 * Real.pi)) := hxG.resolve_left hxK
      have hgc : ContinuousAt (g (γ 0)) (γ 0) :=
        (hg _ hxK).continuousOn.continuousAt ((hNopen _ hxK).mem_nhds (hxN _ hxK))
      have h1 : HasDerivWithinAt (g (γ 0) ∘ γ) (fderiv ℝ (g (γ 0)) (γ 0) w) (Ici 0) 0 :=
        (((hg _ hxK).contDiffAt ((hNopen _ hxK).mem_nhds (hxN _ hxK))).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivWithinAt 0 hγ'
      have hpi : (0 : ℝ) < |4 * Real.pi| := abs_pos.2 (by positivity)
      have h2 : HasDerivWithinAt (g (γ 0) ∘ γ) 0 (Ici 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (g (γ 0) (γ 0))).congr_of_eventuallyEq
          ?_ rfl
        have hnear := (hgc.comp_continuousWithinAt hcont).eventually
          (Metric.ball_mem_nhds (g (γ 0) (γ 0)) hpi)
        filter_upwards [hcont.preimage_mem_nhdsWithin ((hNopen _ hxK).mem_nhds (hxN _ hxK)),
          self_mem_nhdsWithin, hnear] with s hsN hs hsd
        have hsK : γ s ∉ K.carrier := hNK _ hxK hsN
        have hsc : ψ (γ s) = (c₀ : AddCircle (4 * Real.pi)) := (hγ s hs).resolve_left hsK
        refine AddCircle.eq_of_coe_eq_of_abs_sub_lt (p := 4 * Real.pi) ?_ ?_
        · rw [Function.comp_apply, hgψ _ hxK _ hsN, hgψ _ hxK _ (hxN _ hxK), hsc, hxc]
        · rwa [Function.comp_apply, Real.dist_eq] at hsd
      have h3 : fderiv ℝ (g (γ 0)) (γ 0) w = 0 := huniq.eq_deriv _ h1 h2
      rw [hνN _ hxK _ (hxN _ hxK) hxG, NormedSpace.normalize, real_inner_smul_left,
        hgrad_inner, h3, mul_zero]

end Knot.Tube
