import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.Lemmas.Knot.SphereRegions
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Links2.ThinPosition.Width
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width

/-!
# Thin position of knots in space and in the three-sphere

In the proofs the width belongs to a knot of `ℝ³`, whose height is the last coordinate of its
stereographic image in the three-sphere. The official width belongs to that image and to the
standard height of the sphere. The critical points, the levels and the widths are the same, and a
knot is thin in the one sense exactly if it is in the other: ambient isotopic images in the sphere
belong to knots that are isotopic up to their direction, which the width does not see.

## Main results

* `Published2.Links.ThinPosition.image_critical`
* `Published2.Links.ThinPosition.isGeneric_iff`
* `Published2.Links.ThinPosition.width_eq`
* `Published2.Links.ThinPosition.isThin_iff`
-/

open scoped Manifold ContDiff
open Set Function Metric Real
open Published2.ThinPosition

noncomputable section

namespace Published2.Links.ThinPosition

/-- The origin goes to the only critical point of the height among the images of the points of
space. -/
theorem isCriticalPoint_stereoInv_iff (x : EuclideanSpace ℝ (Fin 3)) :
    Manifold.IsCriticalPoint (𝓡 3) sphereHeight (Knot.stereoInv x) ↔ x = 0 := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) sphereHeight (Knot.stereoInv x) :=
    sphereHeight.contMDiff.mdifferentiable (by simp) _
  have hpos : (0 : ℝ) < ‖x‖ ^ 2 + 1 := by positivity
  have hf : HasFDerivAt (fun y => sphereHeight (Knot.stereoInv y))
      ((2 / (‖x‖ ^ 2 + 1) ^ 2) • (2 • innerSL ℝ x)) x := by
    have h1 : (fun y => sphereHeight (Knot.stereoInv y)) =
        fun y : EuclideanSpace ℝ (Fin 3) => 1 - 2 * (‖y‖ ^ 2 + 1)⁻¹ := funext fun y => by
      have : (0 : ℝ) < ‖y‖ ^ 2 + 1 := by positivity
      refine (Knot.stereoInv_apply_three y).trans ?_
      field_simp
      ring
    rw [h1]
    have h2 := (((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const 1)).const_mul 2).const_sub 1
    refine h2.congr_fderiv ?_
    ext v
    simp
    ring
  -- the differentials as linear maps of `ℝ³`
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) sphereHeight (Knot.stereoInv x)
  have hc : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (sphereHeight ∘ Knot.stereoInv) x = D.comp S :=
    mfderiv_comp x hd (Knot.contMDiff_stereoInv.mdifferentiable (by simp) x)
  rw [mfderiv_eq_fderiv] at hc
  have hD : ∀ v, D (S v) = 2 / (‖x‖ ^ 2 + 1) ^ 2 * (2 * inner ℝ x v) := fun v => by
    have h : D.comp S = (2 / (‖x‖ ^ 2 + 1) ^ 2) • (2 • innerSL ℝ x) := hc.symm.trans hf.fderiv
    have h' := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h
    simpa using h'
  have hS : Surjective S := (Knot.mfderiv_stereoInv_bijective x).2
  have key : D = 0 ↔ x = 0 := by
    constructor
    · intro h0
      have h := hD x
      rw [h0, zero_apply, real_inner_self_eq_norm_sq] at h
      have h2 : 2 / (‖x‖ ^ 2 + 1) ^ 2 ≠ 0 := by positivity
      have h3 := (mul_eq_zero.1 h.symm).resolve_left h2
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
    · intro h0
      ext w
      obtain ⟨v, rfl⟩ := hS w
      rw [hD, h0, inner_zero_left, mul_zero, mul_zero, zero_apply]
  exact ⟨fun h => key.1 h.2, fun h => ⟨hd, key.2 h⟩⟩

/-- The pole that is left out is a critical point of the height, too. -/
theorem isCriticalPoint_spherePole :
    Manifold.IsCriticalPoint (𝓡 3) sphereHeight Knot.spherePole := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3 + 1))
  obtain ⟨hd, h0⟩ := (isCriticalPoint_stereoInv_iff 0).2 rfl
  have hneg : -Knot.spherePole = Knot.stereoInv 0 := Subtype.ext <| by
    rw [Knot.stereoInv_zero]
    ext i
    fin_cases i <;> simp [Knot.spherePole]
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) sphereHeight (-Knot.spherePole) 0 := by
    rw [hneg, ← h0]
    exact hd.hasMFDerivAt
  have h2 := (h1.comp Knot.spherePole
    ((contMDiff_neg_sphere (m := ∞)).mdifferentiable (by simp) _).hasMFDerivAt).neg
  have h3 : -(sphereHeight ∘ fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => -x) =
      sphereHeight := funext fun x => neg_neg ((x : EuclideanSpace ℝ (Fin 4)) 3)
  rw [h3] at h2
  refine ⟨h2.mdifferentiableAt, h2.mfderiv.trans ?_⟩
  ext v
  exact neg_zero

variable (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The height of the proofs is the official height of the image in the sphere. -/
theorem height_eq : Canon.ThinPosition.height k.toPeriodOneKnot =
    fun t => sphereHeight (k.toSphere 0 (2 * π * t)) :=
  funext fun t => by
    show (Canon.toSphereThree (k 0 (2 * π * t))).1 3 = _
    rw [Knot.toSphereThree_eq_stereoInv]
    rfl

/-- The derivatives of the two heights. -/
theorem deriv_height (t : ℝ) : deriv (Canon.ThinPosition.height k.toPeriodOneKnot) t =
    2 * π * deriv (fun s => sphereHeight (k.toSphere 0 s)) (2 * π * t) := by
  rw [height_eq, deriv_comp_mul_left (2 * π) (fun s => sphereHeight (k.toSphere 0 s)), smul_eq_mul]

/-- The critical points of the height on one turn of the knot of the proofs are the parameters of
the official critical points of its image in the sphere. -/
theorem image_critical :
    (fun t => k.toSphere 0 (2 * π * t)) '' Canon.ThinPosition.critical k.toPeriodOneKnot =
      criticalPoints k.toSphere sphereHeight := by
  rw [criticalPoints_eq_image k.toSphere sphereHeight 0, zero_add]
  have hp := Real.two_pi_pos
  ext p
  constructor
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    refine ⟨2 * π * t, ⟨⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩, ?_⟩, rfl⟩
    rw [deriv_height] at ht'
    exact (mul_eq_zero.1 ht').resolve_left hp.ne'
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    have he : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hp.ne'
    refine ⟨t / (2 * π), ⟨⟨div_nonneg ht.1 hp.le, (div_lt_one hp).2 ht.2⟩, ?_⟩, ?_⟩
    · rw [deriv_height, he, ht', mul_zero]
    · show k.toSphere 0 (2 * π * (t / (2 * π))) = _
      rw [he]

/-- Different parameters of one turn give different points. -/
theorem injOn_turn : InjOn (fun t => k.toSphere 0 (2 * π * t)) (Ico 0 1) := by
  have hp := Real.two_pi_pos
  intro s hs t ht he
  have h := injOn_Ico k.toSphere 0 (x₁ := 2 * π * s) (x₂ := 2 * π * t)
    ⟨mul_nonneg hp.le hs.1, by nlinarith [hs.2]⟩ ⟨mul_nonneg hp.le ht.1, by nlinarith [ht.2]⟩ he
  exact mul_left_cancel₀ hp.ne' h

/-- **General position** of a knot with respect to the height means the same in both versions. -/
theorem isGeneric_iff : Canon.ThinPosition.HasGenericHeight k.toPeriodOneKnot ↔
    IsGeneric k.toSphere sphereHeight := by
  have hp := Real.two_pi_pos
  have hsurj : ∀ s : ℝ, 2 * π * (s / (2 * π)) = s := fun s => mul_div_cancel₀ s hp.ne'
  have hd2 : ∀ t, deriv (deriv (Canon.ThinPosition.height k.toPeriodOneKnot)) t =
      2 * π * (2 * π * deriv (deriv fun s => sphereHeight (k.toSphere 0 s)) (2 * π * t)) :=
    fun t => by
      rw [funext (deriv_height k), deriv_const_mul_field,
        deriv_comp_mul_left (2 * π) (deriv fun s => sphereHeight (k.toSphere 0 s)), smul_eq_mul]
  have hinj : InjOn (Canon.ThinPosition.height k.toPeriodOneKnot)
      (Canon.ThinPosition.critical k.toPeriodOneKnot) ↔
        InjOn sphereHeight (criticalPoints k.toSphere sphereHeight) := by
    rw [← image_critical, height_eq]
    exact InjOn.comp_iff (g := sphereHeight) ((injOn_turn k).mono fun _ ht => ht.1)
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun t => ?_, fun t ht => ?_, hinj.1 h2⟩
    · have h := h0 (t / (2 * π))
      rw [Knot.Link.toPeriodOneKnot_curve, hsurj] at h
      exact fun hc => h ((isCriticalPoint_stereoInv_iff _).1 hc)
    · have h := h1 (t / (2 * π))
      rw [hd2, deriv_height, hsurj, ht, mul_zero] at h
      exact fun hc => h rfl (by rw [hc, mul_zero, mul_zero])
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun t h => ?_, fun t ht => ?_, hinj.2 h2⟩
    · exact h0 (2 * π * t) ((isCriticalPoint_stereoInv_iff _).2 h)
    · rw [deriv_height] at ht
      rw [hd2]
      exact mul_ne_zero hp.ne' (mul_ne_zero hp.ne'
        (h1 _ ((mul_eq_zero.1 ht).resolve_left hp.ne')))

/-- The numbers of points at a height agree. -/
theorem levelCount_eq (c : ℝ) : Canon.ThinPosition.levelCount k.toPeriodOneKnot c =
    levelCount k.toSphere sphereHeight c := by
  have hp := Real.two_pi_pos
  rw [levelCount_eq_ncard k.toSphere sphereHeight 0 c, zero_add, Canon.ThinPosition.levelCount,
    ← ncard_image_of_injective _ (mul_right_injective₀ hp.ne'), height_eq]
  congr 1
  ext t
  constructor
  · rintro ⟨s, ⟨hs, h⟩, rfl⟩
    exact ⟨⟨mul_nonneg hp.le hs.1, by nlinarith [hs.2]⟩, h⟩
  · rintro ⟨ht, h⟩
    have he : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ t hp.ne'
    exact ⟨t / (2 * π), ⟨⟨div_nonneg ht.1 hp.le, (div_lt_one hp).2 ht.2⟩, by
      show sphereHeight (k.toSphere 0 (2 * π * (t / (2 * π)))) = c
      rwa [he]⟩, he⟩

/-- **The widths agree** for knots in general position. -/
theorem width_eq (hk : IsGeneric k.toSphere sphereHeight) :
    Canon.ThinPosition.width k.toPeriodOneKnot = heightWidth k.toSphere sphereHeight := by
  rw [hk.heightWidth_eq_finsum, ← image_critical,
    finsum_mem_image ((injOn_turn k).mono fun t ht => ht.1), Canon.ThinPosition.width]
  refine finsum_mem_congr rfl fun t _ => ?_
  rw [levelCount_eq, height_eq]

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (K : Knot.Link I M 1) (h : C^∞⟮I, M; ℝ⟯)

/-- The derivative of the height along the reversed knot. -/
theorem deriv_reverse : deriv (fun s => h (K.reverse 0 s)) =
    fun t => -deriv (fun s => h (K 0 s)) (-t) :=
  funext fun t => deriv_comp_neg (fun s => h (K 0 s)) t

/-- The reversed knot has the same critical points. -/
theorem criticalPoints_reverse : criticalPoints K.reverse h = criticalPoints K h := by
  ext p
  constructor
  · rintro ⟨t, rfl, ht⟩
    rw [deriv_reverse] at ht
    exact ⟨-t, rfl, neg_eq_zero.1 ht⟩
  · rintro ⟨t, rfl, ht⟩
    refine ⟨-t, ?_, ?_⟩
    · rw [Knot.Link.reverse_apply, neg_neg]
    · rw [deriv_reverse]
      show -deriv (fun s => h (K 0 s)) (- -t) = 0
      rw [neg_neg, ht, neg_zero]

variable {K h}

/-- The reversed knot is in general position, too. -/
theorem isGeneric_reverse (hK : IsGeneric K h) : IsGeneric K.reverse h where
  not_isCriticalPoint t := hK.not_isCriticalPoint (-t)
  nondegenerate t ht := by
    rw [deriv_reverse] at ht ⊢
    have h2 : deriv (fun t => -deriv (fun s => h (K 0 s)) (-t)) t =
        deriv (deriv fun s => h (K 0 s)) (-t) := by
      rw [deriv.fun_neg, deriv_comp_neg (deriv fun s => h (K 0 s)), neg_neg]
    rw [h2]
    exact hK.nondegenerate _ (neg_eq_zero.1 ht)
  injOn := by
    rw [criticalPoints_reverse]
    exact hK.injOn

/-- The reversed knot has the same width. -/
theorem heightWidth_reverse : heightWidth K.reverse h = heightWidth K h := by
  simp only [heightWidth, levelCount, criticalPoints_reverse, Knot.Link.carrier_reverse]

end Reverse

/-- A knot is in thin position exactly if it is in general position and no isotopic knot in general
position has a smaller width. -/
theorem isThin_iff_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {K : Knot.Link I M 1} {h : C^∞⟮I, M; ℝ⟯} :
    IsThin K h ↔ IsGeneric K h ∧ ∀ K' : Knot.Link I M 1, K.IsotopicB K' → IsGeneric K' h →
      heightWidth K h ≤ heightWidth K' h := by
  refine and_congr_right fun hK => ⟨fun he K' hKK' hK' => he ▸ Nat.sInf_le ⟨K', hKK', hK', rfl⟩,
    fun hle => le_antisymm ?_ (Nat.sInf_le ⟨K, Knot.Link.IsotopicB.refl K, hK, rfl⟩)⟩
  obtain ⟨K', hKK', hK', he⟩ := Nat.sInf_mem (s := {w | ∃ K' : Knot.Link I M 1, K.IsotopicB K' ∧
    IsGeneric K' h ∧ w = heightWidth K' h}) ⟨_, K, Knot.Link.IsotopicB.refl K, hK, rfl⟩
  exact (hle K' hKK' hK').trans he.ge

/-- Every knot of the proofs comes from an official one by the change of the period. -/
theorem exists_toPeriodOneKnot (L : Canon.Knot) :
    ∃ l : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, l.toPeriodOneKnot = L := by
  obtain ⟨⟨c, γ, h₁, h₂, h₃, h₄⟩, hc⟩ := L
  obtain rfl : c = 1 := hc
  refine ⟨Knot.Link.ofPeriodOne ⟨1, γ, h₁, h₂, h₃, h₄⟩ (Equiv.refl (Fin 1)), Subtype.ext ?_⟩
  have h : (fun (i : Fin 1) (t : ℝ) => γ i ((2 * π)⁻¹ * (2 * π * t))) = γ :=
    funext fun i => funext fun t => by rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  show Canon.Link.mk 1 (fun i t => γ i ((2 * π)⁻¹ * (2 * π * t))) _ _ _ _ = _
  congr

/-- **Thin position** means the same in both versions. -/
theorem isThin_iff : Canon.ThinPosition.IsThin k.toPeriodOneKnot ↔
    IsThin k.toSphere sphereHeight := by
  rw [isThin_iff_forall]
  constructor
  · rintro ⟨hg, hle⟩
    have hg' := (isGeneric_iff k).1 hg
    refine ⟨hg', fun K' hK' hgK' => ?_⟩
    obtain ⟨l, rfl, -⟩ := K'.exists_toSphere_eq fun i t hpole => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hgK'.not_isCriticalPoint t (hpole ▸ isCriticalPoint_spherePole)
    have h := hle l.toPeriodOneKnot (by
      rw [show k.toPeriodOneKnot.1 = k.toPeriodOne from rfl,
        show l.toPeriodOneKnot.1 = l.toPeriodOne from rfl, Knot.Link.sphereImage_toPeriodOne,
        Knot.Link.sphereImage_toPeriodOne]
      exact hK'.areAmbientIsotopic_carrier) ((isGeneric_iff l).2 hgK')
    rwa [width_eq k hg', width_eq l hgK'] at h
  · rintro ⟨hg, hle⟩
    refine ⟨(isGeneric_iff k).2 hg, fun L hL hgL => ?_⟩
    obtain ⟨l, rfl⟩ := exists_toPeriodOneKnot L
    have hgl := (isGeneric_iff l).1 hgL
    rw [width_eq k hg, width_eq l hgl]
    rw [show k.toPeriodOneKnot.1 = k.toPeriodOne from rfl,
      show l.toPeriodOneKnot.1 = l.toPeriodOne from rfl, Knot.Link.sphereImage_toPeriodOne,
      Knot.Link.sphereImage_toPeriodOne] at hL
    rcases Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier_toSphere
      (Knot.ambientIsotopic_of_areAmbientIsotopic hL) with h | h
    · exact hle _ h.toSphere hgl
    · have h' := h.reverse.toSphere
      rw [Knot.Link.reverse_reverse, Knot.Link.toSphere_reverse] at h'
      exact (hle _ h' (isGeneric_reverse hgl)).trans heightWidth_reverse.le

end Published2.Links.ThinPosition

end
