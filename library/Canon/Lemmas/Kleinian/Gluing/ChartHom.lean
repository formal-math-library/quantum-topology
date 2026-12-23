/-
The matrices of the half-plane that a univalent chart assigns to matrices preserving its image.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscTiling
import Canon.Lemmas.Kleinian.Gluing.MatrixLift
import Canon.Lemmas.Port.Topology.Plane.LogBranch
import Canon.Lemmas.Teichmuller.Moebius

/-!
# The homomorphism of a chart

Let a group `G` of complex matrices carry the image `V` of the upper half-plane under a univalent
map `h` into itself.  Each element acts in the chart as a real Möbius transformation, which fixes
the matrix up to sign.  A continuous square root of the derivative of `h` fixes the sign: so the
matrices form a homomorphism into `SL(2, ℝ)`, which is injective and, for discrete `G`, has
discrete image.

## Main results

* `Kleinian.Gluing.discreteTopology_map_center`: a discrete group of matrices has discrete image in
  `PSL(2, ℂ)`.
* `Kleinian.Gluing.exists_chartHom`: the homomorphism.
-/

open Set Filter Topology Function Complex Hyperbolic
open Kleinian.Deformation Kleinian.Skinning
open scoped UpperHalfPlane MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing

/-- A discrete group of matrices has discrete image in `PSL(2, ℂ)`. -/
theorem discreteTopology_map_center (G : Subgroup SL(2, ℂ)) [DiscreteTopology G] :
    DiscreteTopology (G.map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))) := by
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set G))
  set C : Set SL(2, ℂ) := Subtype.val '' {g : G | (g : SL(2, ℂ)) ≠ -1}
  have hcl : IsClosed (G : Set SL(2, ℂ)) := Subgroup.isClosed_of_discrete
  have hC : IsClosed C := hcl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2 ⟨QuotientGroup.mk ''
    (U ∩ (fun g : SL(2, ℂ) => -1 * g) ⁻¹' Cᶜ),
    QuotientGroup.isOpenMap_coe _ (hU.inter (hC.isOpen_compl.preimage (continuous_const_mul (-1 : SL(2, ℂ))))), ?_⟩)
  ext ⟨_, g, hg, rfl⟩
  refine ⟨fun ⟨w, ⟨hwU, hw⟩, he⟩ => Subtype.ext ?_, fun h => ?_⟩
  · show (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1
    rcases eq_or_eq_neg_of_coe_eq he with rfl | rfl
    · have : (⟨w, hg⟩ : G) ∈ ({1} : Set G) := hU1 ▸ hwU
      rw [show w = 1 from congrArg Subtype.val this]
      rfl
    · have h1 : g = -1 := by
        by_contra h
        exact hw ⟨⟨g, hg⟩, h, by simp⟩
      rw [h1]
      exact (coe_neg_eq 1).trans (QuotientGroup.mk_one _)
  · have h1 : (1 : SL(2, ℂ)) ∈ U := (hU1.symm ▸ mem_singleton 1 : (1 : G) ∈ Subtype.val ⁻¹' U)
    refine ⟨1, ⟨h1, ?_⟩, (congrArg Subtype.val h).symm⟩
    rintro ⟨⟨v, hv⟩, hne, e⟩
    exact hne (by simpa using e)

/-- Along a chart the derivatives of a matrix before and after it agree. -/
theorem deriv_chart_eq {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) {g : SL(2, ℂ)}
    {M : SL(2, ℝ)} (hM : ∀ w : ℍ, h ↑(M • w) = moebiusMap g (h w))
    (hden : ∀ w : ℍ, g 1 0 * h w + g 1 1 ≠ 0) (w : ℍ) :
    deriv h ↑(M • w) / ((M 1 0 : ℂ) * w + M 1 1) ^ 2 =
      deriv h w / (g 1 0 * h w + g 1 1) ^ 2 := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set A : SL(2, ℂ) := Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ) M with hA
  have hcoe : ∀ v : ℍ, moebiusMap A v = ((M • v : ℍ) : ℂ) := fun v => by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [A, moebiusMap]
  have hAden : A 1 0 * w + A 1 1 ≠ 0 := by
    simpa [A, UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero ((M : SL(2, ℝ)) : GL (Fin 2) ℝ) w
  have h1 : HasDerivAt (h ∘ moebiusMap A) (deriv h ↑(M • w) * moebiusDeriv A w) w := by
    have := (hh.differentiableAt (hopen.mem_nhds (M • w).im_pos)).hasDerivAt
    rw [← hcoe] at this ⊢
    exact this.comp (w : ℂ) (hasDerivAt_moebiusMap hAden)
  have h2 : HasDerivAt (moebiusMap g ∘ h) (moebiusDeriv g (h w) * deriv h w) w :=
    (hasDerivAt_moebiusMap (hden w)).comp (w : ℂ)
      (hh.differentiableAt (hopen.mem_nhds w.im_pos)).hasDerivAt
  have he : (h ∘ moebiusMap A) =ᶠ[𝓝 (w : ℂ)] (moebiusMap g ∘ h) :=
    (hopen.eventually_mem w.im_pos).mono fun z hz => by
      rw [comp_apply, comp_apply, ← hM ⟨z, hz⟩, ← hcoe]
  have := (h1.congr_of_eventuallyEq he.symm).unique h2
  simpa [moebiusDeriv, A, div_eq_mul_inv, mul_comm] using this

/-- The cocycle of the denominators. -/
theorem denom_mul_complex {g h : SL(2, ℂ)} {z : ℂ} (hz : h 1 0 * z + h 1 1 ≠ 0) :
    (g * h) 1 0 * z + (g * h) 1 1 =
      (g 1 0 * moebiusMap h z + g 1 1) * (h 1 0 * z + h 1 1) := by
  simp only [moebiusMap, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The cocycle of the real denominators. -/
theorem denom_mul_real (M N : SL(2, ℝ)) (w : ℍ) :
    (((M * N) 1 0 : ℝ) : ℂ) * w + ((M * N) 1 1 : ℝ) =
      ((M 1 0 : ℂ) * ↑(N • w) + M 1 1) * ((N 1 0 : ℂ) * w + N 1 1) := by
  have hN : (N 1 0 : ℂ) * w + N 1 1 ≠ 0 := by
    simpa [UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero ((N : SL(2, ℝ)) : GL (Fin 2) ℝ) w
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- **The homomorphism of a chart.**  A group of matrices preserving the image of a univalent chart
maps into `SL(2, ℝ)`, injectively, each element to a matrix acting as it does in the chart, and a
discrete group onto a discrete group. -/
theorem exists_chartHom {h : ℂ → ℂ} {V : Set ℂ} (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinj : InjOn h {z : ℂ | 0 < z.im}) (himage : h '' {z : ℂ | 0 < z.im} = V)
    {G : Subgroup SL(2, ℂ)}
    (hV : ∀ g ∈ G, ∀ z ∈ V, g 1 0 * z + g 1 1 ≠ 0 ∧ moebiusMap g z ∈ V) :
    ∃ φ : G →* SL(2, ℝ), Injective φ ∧
      (∀ (g : G) (w : ℍ), h ↑(φ g • w) = moebiusMap (g : SL(2, ℂ)) (h w)) ∧
      (DiscreteTopology G → DiscreteTopology φ.range) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  set H := G.map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))) with hH
  have hmem : ∀ w : ℍ, h w ∈ V := fun w => himage ▸ mem_image_of_mem h w.im_pos
  have hmoe : ∀ g ∈ G, ∀ z ∈ V, sphereMoebius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (z : OnePoint ℂ) = (moebiusMap g z : ℂ) := fun g hg z hz => by
    rw [sphereMoebius_mk, moebiusAtInfinity_coe_of_ne (hV g hg z hz).1]
  have hHV : ∀ a ∈ H, ∀ z ∈ V, ∃ w ∈ V, sphereMoebius a (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
    rintro _ ⟨g, hg, rfl⟩ z hz
    exact ⟨_, (hV g hg z hz).2, hmoe g hg z hz⟩
  have hplane : ∀ g ∈ G, ∀ z ∈ V,
      planeMap (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) z = moebiusMap g z :=
    fun g hg z hz => OnePoint.coe_injective <| by
      rw [(planeMap_mem hHV (show (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ H from
        Subgroup.mem_map_of_mem _ hg) hz).2.2, hmoe g hg z hz]
  -- the square root of the derivative
  obtain ⟨θ, hθc, hθ⟩ := Port.hasLogOn_of_convex (convex_halfSpace_im_gt 0)
    ((hh.deriv hopen).continuousOn) fun z hz =>
      StableMappingClass.Moduli.deriv_ne_zero_of_injOn hopen hh hinj hz
  set s : ℍ → ℂ := fun w => exp (θ w / 2)
  have hs : Continuous s := continuous_exp.comp
    ((hθc.comp_continuous UpperHalfPlane.continuous_coe fun w => w.im_pos).div_const 2)
  have hs2 : ∀ w, s w ^ 2 = deriv h w := fun w => by
    rw [← Complex.exp_nat_mul, ← hθ _ w.im_pos]
    congr 1
    push_cast
    ring
  have hMden : ∀ (M : SL(2, ℝ)) (w : ℍ), (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := fun M w => by
    simpa [UpperHalfPlane.denom] using
      UpperHalfPlane.denom_ne_zero ((M : SL(2, ℝ)) : GL (Fin 2) ℝ) w
  -- the matrices
  let P : G → SL(2, ℝ) → Prop := fun g M => ∀ w : ℍ,
    h ↑(M • w) = moebiusMap (g : SL(2, ℂ)) (h w) ∧
      s (M • w) * ((g : SL(2, ℂ)) 1 0 * h w + (g : SL(2, ℂ)) 1 1) =
        s w * ((M 1 0 : ℂ) * w + M 1 1)
  have hPuniq : ∀ g M M', P g M → P g M' → M = M' := fun g M M' hM hM' => by
    have hact : ∀ w : ℍ, M • w = M' • w := fun w =>
      UpperHalfPlane.ext (hinj (M • w).im_pos (M' • w).im_pos ((hM w).1.trans (hM' w).1.symm))
    rcases Teichmuller.sl2_eq_one_or_neg_one_of_eventually_fix (M⁻¹ * M') UpperHalfPlane.I
      (Filter.Eventually.of_forall fun w => by rw [mul_smul, ← hact, inv_smul_smul]) with e | e
    · exact inv_mul_eq_one.1 e
    · have hM'eq : M' = -M := by
        rw [← mul_inv_cancel_left M M', e, mul_neg_one]
      have e1 := (hM UpperHalfPlane.I).2
      have e2 := (hM' UpperHalfPlane.I).2
      rw [← hact, e1] at e2
      have e3 := mul_left_cancel₀ (exp_ne_zero _) e2
      rw [hM'eq] at e3
      refine absurd ?_ (hMden M UpperHalfPlane.I)
      simp at e3
      simp only [UpperHalfPlane.coe_I]
      linear_combination e3 / 2
  have hPex : ∀ g : G, ∃ M, P g M := fun g => by
    obtain ⟨M, hM⟩ := exists_chartMatrix hh hinj himage hHV
      (Subgroup.mem_map_of_mem _ g.2)
    have hM' : ∀ w : ℍ, h ↑(M • w) = moebiusMap (g : SL(2, ℂ)) (h w) := fun w =>
      (hM w).trans (hplane g g.2 _ (hmem w))
    have hden : ∀ w : ℍ, (g : SL(2, ℂ)) 1 0 * h w + (g : SL(2, ℂ)) 1 1 ≠ 0 := fun w =>
      (hV g g.2 _ (hmem w)).1
    set ζ : ℍ → ℂ := fun w => s (M • w) * ((g : SL(2, ℂ)) 1 0 * h w + (g : SL(2, ℂ)) 1 1) /
      (s w * ((M 1 0 : ℂ) * w + M 1 1))
    have hζc : Continuous ζ :=
      ((hs.comp (continuous_const_smul M)).mul ((continuous_const.mul
        (continuous_chart hh)).add continuous_const)).div
        (hs.mul ((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const))
        fun w => mul_ne_zero (exp_ne_zero _) (hMden M w)
    have hζ : ∀ w, ζ w ^ 2 = 1 := fun w => by
      have e := deriv_chart_eq hh hM' hden w
      rw [← hs2, ← hs2, div_eq_div_iff (pow_ne_zero 2 (hMden M w)) (pow_ne_zero 2 (hden w))] at e
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (mul_ne_zero (exp_ne_zero _) (hMden M w))),
        mul_pow, mul_pow, e]
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq hζc.continuousOn
      (continuousOn_const (c := (1 : ℂ))) (fun w _ => by simp [hζ])
      (fun _ => one_ne_zero) with hsign | hsign
    · refine ⟨M, fun w => ⟨hM' w, ?_⟩⟩
      have := hsign (mem_univ w)
      rwa [div_eq_one_iff_eq (mul_ne_zero (exp_ne_zero _) (hMden M w))] at this
    · refine ⟨-M, fun w => ?_⟩
      rw [show (-M) • w = M • w from UpperHalfPlane.ext (by
        simp only [UpperHalfPlane.coe_specialLinearGroup_apply]
        simp [← sub_eq_add_neg]
        rw [← neg_add', ← neg_add', neg_div_neg_eq])]
      refine ⟨hM' w, ?_⟩
      have := hsign (mem_univ w)
      simp only [Pi.neg_apply, ζ] at this
      rw [div_eq_iff (mul_ne_zero (exp_ne_zero _) (hMden M w))] at this
      rw [this]
      simp
      ring
  choose φ hφ using hPex
  have hmul : ∀ g k, φ (g * k) = φ g * φ k := fun g k => hPuniq _ _ _ (hφ _) fun w => by
    have hk := (hV k k.2 _ (hmem w))
    refine ⟨?_, ?_⟩
    · rw [mul_smul, (hφ g _).1, (hφ k w).1]
      exact OnePoint.coe_injective <| by
        rw [← hmoe g g.2 _ hk.2, ← hmoe k k.2 _ (hmem w), ← Equiv.Perm.mul_apply, ← map_mul,
          ← hmoe _ (g * k).2 _ (hmem w)]
        rfl
    · rw [Subgroup.coe_mul, denom_mul_complex hk.1, ← (hφ k w).1, mul_smul, ← mul_assoc,
        (hφ g _).2, denom_mul_real]
      rw [mul_comm (s (φ k • w)), mul_assoc, (hφ k w).2]
      ring
  refine ⟨MonoidHom.mk' φ hmul, (injective_iff_map_eq_one _).2 fun g hg => ?_,
    fun g w => (hφ g w).1, fun hG => ?_⟩
  · have hfix : ∀ w : ℍ, moebiusMap (g : SL(2, ℂ)) (h w) = h w := fun w => by
      rw [← (hφ g w).1, show φ g = 1 from hg, one_smul]
    have hone : ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = 1 :=
      eq_of_planeMap_eq hh hinj himage hHV (Subgroup.mem_map_of_mem _ g.2) H.one_mem fun z hz => by
        obtain ⟨w, hw, rfl⟩ := himage ▸ hz
        rw [hplane g g.2 _ hz, hfix ⟨w, hw⟩, planeMap_one_disc hHV hz]
    rcases eq_or_eq_neg_of_coe_eq (hone.trans (QuotientGroup.mk_one _).symm) with e | e
    · exact Subtype.ext e
    · have e2 := (hφ g UpperHalfPlane.I).2
      rw [show φ g = 1 from hg, one_smul, e] at e2
      have e3 := mul_left_cancel₀ (exp_ne_zero _) e2
      simp at e3
      norm_num at e3
  · have hd := discreteTopology_map_center G
    obtain ⟨Γ, hΓd, hΓ⟩ := exists_chartGroup hh hinj himage hHV hd
    refine DiscreteTopology.of_subset hΓd ?_
    rintro _ ⟨g, rfl⟩
    exact (hΓ _).2 ⟨_, Subgroup.mem_map_of_mem _ g.2, fun w => by
      rw [show (MonoidHom.mk' φ hmul g : SL(2, ℝ)) = φ g from rfl, (hφ g w).1]
      exact (hplane g g.2 _ (hmem w)).symm⟩

end Kleinian.Gluing
