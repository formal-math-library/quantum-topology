/-
Discrete groups preserving a simply connected domain: the model in the half plane and the tilings.
-/
import Canon.Lemmas.Kleinian.Deformation.Representation
import Canon.Lemmas.Kleinian.Gluing.ChartMass
import Canon.Lemmas.Kleinian.Skinning.Plane
import Canon.Lemmas.Port.Topology.InvarianceOfDomain
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# Tilings of an invariant disc

Let a group `H` of `PSL(2, ℂ)` carry the image `V` of the upper half plane under a univalent map
`h` into itself.  Then each element is seen in the half plane as a real Möbius map; if `H` is
discrete these form a discrete subgroup of `SL(2, ℝ)`, so `H` tiles `V`.

## Main results

* `Kleinian.Gluing.exists_chartGroup`: the group in the half plane.
* `Kleinian.Gluing.exists_isTiling_disc`: the tiling.
-/

open MeasureTheory Set Filter Topology Function Metric Complex Hyperbolic
open Kleinian.PoincareSeries Kleinian.Deformation Kleinian.Skinning
open scoped ENNReal UpperHalfPlane MatrixGroups OnePoint Pointwise

noncomputable section

namespace Kleinian.Gluing

variable {H : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)} {V : Set ℂ} {h : ℂ → ℂ}
  (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hinj : InjOn h {z : ℂ | 0 < z.im})
  (himage : h '' {z : ℂ | 0 < z.im} = V)
  (hHV : ∀ a ∈ H, ∀ z ∈ V, ∃ w ∈ V, sphereMoebius a (z : OnePoint ℂ) = (w : OnePoint ℂ))

include hHV in
/-- On the disc the maps of the plane give the action. -/
theorem planeMap_mem {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ H) {z : ℂ}
    (hz : z ∈ V) : planeMap a z ∈ V ∧ a.out 1 0 * z + a.out 1 1 ≠ 0 ∧
      ((planeMap a z : ℂ) : OnePoint ℂ) = sphereMoebius a (z : OnePoint ℂ) := by
  obtain ⟨w, hw, he⟩ := hHV a ha z hz
  have hne : sphereMoebius a (z : OnePoint ℂ) ≠ OnePoint.infty := he ▸ OnePoint.coe_ne_infty w
  have hc := coe_planeMap a hne
  rw [sphereMoebius_eq_out] at hne
  exact ⟨by rwa [OnePoint.coe_eq_coe.1 (hc.trans he)], denom_ne_zero_of_ne_infty hne, hc⟩

include hHV in
/-- The maps of the plane compose on the disc. -/
theorem planeMap_mul {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ H)
    (hb : b ∈ H) {z : ℂ} (hz : z ∈ V) : planeMap (a * b) z = planeMap a (planeMap b z) := by
  obtain ⟨hbz, -, hb'⟩ := planeMap_mem hHV hb hz
  refine OnePoint.coe_injective ?_
  rw [(planeMap_mem hHV (mul_mem ha hb) hz).2.2, (planeMap_mem hHV ha hbz).2.2, hb', map_mul,
    Equiv.Perm.mul_apply]

include hHV in
/-- The identity acts as the identity. -/
theorem planeMap_one_disc {z : ℂ} (hz : z ∈ V) : planeMap 1 z = z := by
  refine OnePoint.coe_injective ?_
  rw [(planeMap_mem hHV H.one_mem hz).2.2, map_one, Equiv.Perm.one_apply]

include hh hinj himage hHV in
/-- Each element is seen in the half plane as a real Möbius map. -/
theorem exists_chartMatrix {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ H) :
    ∃ M : SL(2, ℝ), ∀ w : ℍ, h ↑(M • w) = planeMap a (h w) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set inv : ℂ → ℂ := invFunOn h {z : ℂ | 0 < z.im}
  have hinvd : DifferentiableOn ℂ inv V :=
    himage ▸ Uniformisation.differentiableOn_invFunOn hopen hh hinj
  have hmem : ∀ {z : ℂ}, 0 < z.im → h z ∈ V := fun hz => himage ▸ mem_image_of_mem h hz
  have hpos : ∀ w ∈ V, 0 < (inv w).im ∧ h (inv w) = w := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := himage ▸ hw
    exact ⟨invFunOn_mem ⟨z, hz, hzw⟩, invFunOn_eq ⟨z, hz, hzw⟩⟩
  let F : ∀ b ∈ H, ℍ → ℍ := fun b hb w =>
    ⟨inv (planeMap b (h w)), (hpos _ (planeMap_mem hHV hb (hmem w.im_pos)).1).1⟩
  have hF : ∀ b hb w, h ↑(F b hb w) = planeMap b (h w) := fun b hb w =>
    (hpos _ (planeMap_mem hHV hb (hmem w.im_pos)).1).2
  have hcancel : ∀ b hb c hc, c * b = 1 → ∀ w, F c hc (F b hb w) = w := fun b hb c hc hcb w =>
    UpperHalfPlane.ext (hinj (F c hc (F b hb w)).im_pos w.im_pos (by
      rw [hF c hc, hF b hb, ← planeMap_mul hHV hc hb (hmem w.im_pos), hcb,
        planeMap_one_disc hHV (hmem w.im_pos)]))

  have hd : ∀ b hb, DifferentiableOn ℂ
      (fun z => ((F b hb (UpperHalfPlane.ofComplex z) : ℍ) : ℂ)) {z : ℂ | 0 < z.im} := fun b hb => by
    refine DifferentiableOn.congr (f := fun z => inv (planeMap b (h z))) ?_ fun z hz => ?_
    · refine hinvd.comp (fun z hz => ?_) fun z hz => (planeMap_mem hHV hb (hmem hz)).1
      exact ((hasDerivAt_moebiusMap (planeMap_mem hHV hb (hmem hz)).2.1).differentiableAt.comp z
        (hh.differentiableAt (hopen.mem_nhds hz))).differentiableWithinAt
    · rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  let G : ℍ ≃ ℍ := ⟨F a ha, F a⁻¹ (inv_mem ha),
    hcancel a ha _ (inv_mem ha) (inv_mul_cancel a), hcancel _ (inv_mem ha) a ha (mul_inv_cancel a)⟩
  obtain ⟨M, hM⟩ := Uniformisation.exists_smul_eq_of_differentiableOn G (hd a ha)
    (hd a⁻¹ (inv_mem ha))
  exact ⟨M, fun w => by rw [← hM]; exact hF a ha w⟩

include hh hinj in
/-- The chart carries open sets to open sets. -/
theorem isOpen_image_chart {S : Set ℍ} (hS : IsOpen S) :
    IsOpen ((fun w : ℍ => h w) '' S) := by
  rw [← image_image h (fun w : ℍ => (w : ℂ)) S]
  exact Port.isOpen_image_of_continuousOn_injOn (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap S hS)
    (hh.continuousOn.mono (by rintro _ ⟨w, -, rfl⟩; exact w.im_pos))
    (hinj.mono (by rintro _ ⟨w, -, rfl⟩; exact w.im_pos))

include hh hinj himage in
/-- The disc is open. -/
theorem isOpen_disc : IsOpen V :=
  himage ▸ Port.isOpen_image_of_continuousOn_injOn (isOpen_lt continuous_const continuous_im)
    hh.continuousOn hinj

include hh hinj himage hHV in
/-- Elements that agree on the disc are equal. -/
theorem eq_of_planeMap_eq {a b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ H)
    (hb : b ∈ H) (hab : ∀ z ∈ V, planeMap a z = planeMap b z) : a = b := by
  by_contra hne
  have hV : IsOpen V := isOpen_disc hh hinj himage
  have hVne : V.Nonempty := ⟨_, himage ▸ mem_image_of_mem h UpperHalfPlane.I.im_pos⟩
  refine (hV.measure_pos volume hVne).ne' ((countable_fixed (b⁻¹ * a) fun h1 =>
    hne (inv_mul_eq_one.1 h1).symm).mono (fun z hz => ?_) |>.measure_zero _)
  show sphereMoebius _ _ = _
  rw [map_mul, Equiv.Perm.mul_apply, ← (planeMap_mem hHV ha hz).2.2, hab z hz,
    (planeMap_mem hHV hb hz).2.2, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

include hh hinj himage hHV in
/-- **The group in the half plane.**  The matrices that act as the elements of a discrete group
form a discrete subgroup. -/
theorem exists_chartGroup (hdisc : DiscreteTopology H) :
    ∃ Γ : Subgroup SL(2, ℝ), DiscreteTopology Γ ∧
      ∀ M, M ∈ Γ ↔ ∃ a ∈ H, ∀ w : ℍ, h ↑(M • w) = planeMap a (h w) := by
  have hmem : ∀ w : ℍ, h w ∈ V := fun w => himage ▸ mem_image_of_mem h w.im_pos
  let Γ : Subgroup SL(2, ℝ) :=
    { carrier := {M | ∃ a ∈ H, ∀ w : ℍ, h ↑(M • w) = planeMap a (h w)}
      mul_mem' := by
        rintro M N ⟨a, ha, hM⟩ ⟨b, hb, hN⟩
        exact ⟨a * b, mul_mem ha hb, fun w => by
          rw [mul_smul, hM, hN, planeMap_mul hHV ha hb (hmem w)]⟩
      one_mem' := ⟨1, H.one_mem, fun w => by rw [one_smul, planeMap_one_disc hHV (hmem w)]⟩
      inv_mem' := by
        rintro M ⟨a, ha, hM⟩
        refine ⟨a⁻¹, inv_mem ha, fun w => ?_⟩
        have h1 := hM (M⁻¹ • w)
        rw [smul_inv_smul] at h1
        rw [h1, ← planeMap_mul hHV (inv_mem ha) ha (hmem _), inv_mul_cancel,
          planeMap_one_disc hHV (hmem _)] }
  refine ⟨Γ, ?_, fun M => Iff.rfl⟩
  choose a ha hMa using fun M : Γ => M.2
  -- near the identity of `Γ` the elements of `H` are near the identity on three points
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ : ∃ p q r : ℍ, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    refine ⟨⟨I, by simp⟩, ⟨2 * I, by simp⟩, ⟨3 * I, by simp⟩, ?_, ?_, ?_⟩ <;>
      norm_num [UpperHalfPlane.ext_iff, Complex.ext_iff]
  have hne : ∀ {u v : ℍ}, u ≠ v → ((h u : ℂ) : OnePoint ℂ) ≠ ((h v : ℂ) : OnePoint ℂ) :=
    fun {u v} huv e => huv (UpperHalfPlane.ext (hinj u.im_pos v.im_pos (OnePoint.coe_injective e)))
  obtain ⟨g, hg0, hg1, hginf⟩ := exists_moebiusAtInfinity_three (hne hpq) (hne hpr) (hne hqr)
  set c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have hlim : ∀ w : ℍ, Tendsto (fun M : Γ => sphereMoebius (c * a M * c⁻¹)
      (sphereMoebius c (h w : OnePoint ℂ))) (𝓝 1) (𝓝 (sphereMoebius c (h w : OnePoint ℂ))) := by
    intro w
    have h1 : Tendsto (fun M : Γ => h ↑((M : SL(2, ℝ)) • w)) (𝓝 1) (𝓝 (h w)) :=
      ((continuous_chart hh).comp (continuous_subtype_val.smul continuous_const)).tendsto' 1 (h w)
        (by simp)
    refine (((continuous_sphereMoebius c).comp OnePoint.continuous_coe).tendsto _ |>.comp h1).congr
      fun M => ?_
    simp only [comp_apply, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv,
      Equiv.symm_apply_apply]
    rw [hMa M w, (planeMap_mem hHV (ha M) (hmem w)).2.2]
  have hc : ∀ (u : OnePoint ℂ) (w : ℍ), moebiusAtInfinity g (h w : OnePoint ℂ) = u →
      Tendsto (fun M : Γ => sphereMoebius (c * a M * c⁻¹) u) (𝓝 1) (𝓝 u) := fun u w e => by
    have := hlim w
    rwa [sphereMoebius_mk, e] at this
  have hone : Tendsto a (𝓝 1) (𝓝 1) := by
    have := ((tendsto_one_of_three (hc _ p hg0) (hc _ q hg1) (hc _ r hginf)).const_mul
      c⁻¹).mul_const c
    simpa [mul_assoc] using this
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set H))
  have h1U : (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ U := by
    have : (1 : H) ∈ Subtype.val ⁻¹' U := hU1.symm ▸ mem_singleton 1
    exact this
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [isOpen_singleton_iff_nhds_eq_pure]
  refine le_antisymm ?_ (pure_le_nhds _)
  rw [le_pure_iff]
  have hneg : ∀ᶠ M : Γ in 𝓝 1, (M : SL(2, ℝ)) ≠ -1 :=
    continuous_subtype_val.continuousAt.eventually_ne fun e => by
      have := congrArg (fun A : SL(2, ℝ) => A 0 0) e
      norm_num at this
  filter_upwards [hone.eventually (hU.mem_nhds h1U), hneg] with M hM hM'
  have ha1 : a M = 1 := by
    have : (⟨a M, ha M⟩ : H) ∈ ({1} : Set H) := hU1 ▸ hM
    exact congrArg Subtype.val this
  have hfix : ∀ w : ℍ, (M : SL(2, ℝ)) • w = w := fun w =>
    UpperHalfPlane.ext (hinj ((M : SL(2, ℝ)) • w).im_pos w.im_pos (by
      rw [hMa M w, ha1, planeMap_one_disc hHV (hmem w)]))
  have h2 : (M : SL(2, ℝ)) = 1 ∨ (M : SL(2, ℝ)) = -1 := by
    have hI := hfix UpperHalfPlane.I
    have h2I := hfix ⟨2 * I, by simp⟩
    have hdet := Matrix.det_fin_two (M : SL(2, ℝ)).1
    rw [(M : SL(2, ℝ)).2] at hdet
    rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply,
      div_eq_iff (by simpa [UpperHalfPlane.denom] using
        UpperHalfPlane.denom_ne_zero ((M : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I)] at hI
    rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply,
      div_eq_iff (by simpa [UpperHalfPlane.denom] using
        UpperHalfPlane.denom_ne_zero ((M : SL(2, ℝ)) : GL (Fin 2) ℝ) ⟨2 * I, by simp⟩)] at h2I
    simp [Complex.ext_iff] at hI h2I
    obtain ⟨e1, e2⟩ := hI
    obtain ⟨e3, e4⟩ := h2I
    have h10 : (M : SL(2, ℝ)) 1 0 = 0 := by linarith
    have h01 : (M : SL(2, ℝ)) 0 1 = 0 := by linarith
    have h00 : (M : SL(2, ℝ)) 0 0 = (M : SL(2, ℝ)) 1 1 := by linarith
    rw [h00, h01, h10] at hdet
    rcases mul_self_eq_one_iff.1 (by linarith : (M : SL(2, ℝ)) 1 1 * (M : SL(2, ℝ)) 1 1 = 1)
      with h11 | h11
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp_all
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp_all
  exact Subtype.ext (h2.resolve_right hM')

include hh hinj himage hHV in
/-- Only finitely many elements move some point of a neighbourhood into it. -/
theorem exists_finite_disc (hdisc : DiscreteTopology H) {c : ℂ} (hc : c ∈ V) :
    ∃ W ∈ 𝓝 c, {a : H | (planeMap a '' (W ∩ V) ∩ W).Nonempty}.Finite := by
  obtain ⟨z, hz, rfl⟩ := himage ▸ hc
  lift z to ℍ using hz
  obtain ⟨Γ, hΓd, hΓ⟩ := exists_chartGroup hh hinj himage hHV hdisc
  refine ⟨(fun w : ℍ => h w) '' ball z 1,
    (isOpen_image_chart hh hinj isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self one_pos)), ?_⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_closedBall z 1) (isCompact_closedBall z 1)
  refine (hfin.biUnion (t := fun M =>
    {a : H | ∀ w : ℍ, h ↑((M : SL(2, ℝ)) • w) = planeMap a (h w)}) fun M _ => ?_).subset ?_
  · refine Subsingleton.finite fun a ha b hb => Subtype.ext
      (eq_of_planeMap_eq hh hinj himage hHV a.2 b.2 fun v hv => ?_)
    obtain ⟨v, hv', rfl⟩ : v ∈ h '' {z : ℂ | 0 < z.im} := himage.symm ▸ hv
    exact (ha ⟨v, hv'⟩).symm.trans (hb ⟨v, hv'⟩)
  · rintro a ⟨_, ⟨_, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩, v, hv, he⟩
    obtain ⟨M, hM⟩ := exists_chartMatrix hh hinj himage hHV a.2
    refine mem_biUnion (x := (⟨M, (hΓ M).2 ⟨a, a.2, hM⟩⟩ : Γ)) ?_ hM
    have huv : M • u = v := UpperHalfPlane.ext (hinj (M • u).im_pos v.im_pos ((hM u).trans he.symm))
    exact ⟨v, ⟨u, ball_subset_closedBall hu, huv⟩, ball_subset_closedBall hv⟩

include hh hinj himage hHV in
/-- **The tiling of the disc.** -/
theorem exists_isTiling_disc [Countable H] (hdisc : DiscreteTopology H) :
    ∃ D, IsTiling (fun a : H => planeMap a) V D := by
  refine Skinning.exists_isTiling (isOpen_disc hh hinj himage)
    (fun a _ hz => (hasDerivAt_moebiusMap
      (planeMap_mem hHV a.2 hz).2.1).differentiableAt.differentiableWithinAt)
    (fun a _ hz => (planeMap_mem hHV a.2 hz).1) (fun _ hz => planeMap_one_disc hHV hz)
    (fun a b _ hz => planeMap_mul hHV a.2 b.2 hz)
    (fun _ hc => exists_finite_disc hh hinj himage hHV hdisc hc) fun a ha => ?_
  refine ((countable_fixed _ fun e => ha (Subtype.ext e)).mono fun z hz => ?_).measure_zero _
  show sphereMoebius _ _ = _
  rw [← (planeMap_mem hHV a.2 hz.1).2.2, hz.2]

end Kleinian.Gluing
