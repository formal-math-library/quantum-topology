/-
Cobordisms exist for every isotopy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Tamed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of cobordisms

A diffeomorphism of space that is the identity far away and carries one knot with a point to another
is the map of a cobordism between any almost complex structures.

## Main results

* `KnotContact.IsCylindrical.isCompatible`
* `KnotContact.contDiffOn_interpolate`
* `KnotContact.exists_cobordism`
-/

open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable {J : Phase → Phase →L[ℝ] Phase}

theorem IsCylindrical.isTamed (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) : IsTamed (J x) :=
  ⟨hJ.apply_apply x hx, fun _ hv => hJ.liouvillePairing_pos hx hv⟩

/-- A cylindrical structure is compatible with `dp ∧ dq`. -/
theorem IsCylindrical.isCompatible (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) :
    IsCompatible (J x) where
  toIsTamed := hJ.isTamed hx
  pairing_map v v' := by
    set q := x.2 with hq
    have hr : 0 < ‖q‖ := norm_pos_iff.2 hx
    have hqq : ⟪q, q⟫ = ‖q‖ ^ 2 := real_inner_self_eq_norm_sq q
    have hJ0 : J x (0, q) = (‖q‖⁻¹ • q, 0) := hJ.apply_radial x hx
    have hJ1 : J x (q, 0) = -(‖q‖ • ((0, q) : Phase)) := by
      have h1 : ((q, 0) : Phase) = ‖q‖ • J x (0, q) := by
        rw [hJ0, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero]
      rw [h1, map_smul, hJ.apply_apply x hx, smul_neg]
    have hdec : ∀ v : Phase, ∃ w ∈ contactSpace x, ∃ a b : ℝ,
        v = w + b • ((q, 0) : Phase) + a • ((0, q) : Phase) := by
      intro v
      refine ⟨(v.1 - (⟪q, v.1⟫ / ‖q‖ ^ 2) • q, v.2 - (⟪q, v.2⟫ / ‖q‖ ^ 2) • q), ⟨?_, ?_⟩,
        ⟪q, v.2⟫ / ‖q‖ ^ 2, ⟪q, v.1⟫ / ‖q‖ ^ 2, ?_⟩
      · rw [← hq, inner_sub_right, real_inner_smul_right, hqq]
        field_simp
        ring
      · rw [← hq, inner_sub_right, real_inner_smul_right, hqq]
        field_simp
        ring
      · ext <;> simp
    obtain ⟨w, hw, a, b, rfl⟩ := hdec v
    obtain ⟨w', hw', a', b', rfl⟩ := hdec v'
    have h1 := hJ.pairing_map x hx w hw w' hw'
    have hJw := hJ.mapsTo_contact x hx w hw
    have hJw' := hJ.mapsTo_contact x hx w' hw'
    have e1 : ⟪q, (J x w).1⟫ = 0 := hJw.1
    have e2 : ⟪q, (J x w).2⟫ = 0 := hJw.2
    have e3 : ⟪q, (J x w').1⟫ = 0 := hJw'.1
    have e4 : ⟪q, (J x w').2⟫ = 0 := hJw'.2
    have e5 : ⟪q, w.1⟫ = 0 := hw.1
    have e6 : ⟪q, w.2⟫ = 0 := hw.2
    have e7 : ⟪q, w'.1⟫ = 0 := hw'.1
    have e8 : ⟪q, w'.2⟫ = 0 := hw'.2
    simp only [map_add, map_smul, hJ0, hJ1]
    simp only [liouvillePairing, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_zero, add_zero, neg_zero, inner_add_left,
      inner_add_right, inner_neg_left, smul_neg, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm q, e1, e2, e3, e4, e5, e6, e7, e8, hqq] at h1 ⊢
    field_simp
    linear_combination ‖q‖ * h1

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

theorem contDiffOn_inverse {A : E → Phase →L[ℝ] Phase} (hA : ContDiffOn ℝ ∞ A s)
    (h : ∀ x ∈ s, (A x).IsInvertible) : ContDiffOn ℝ ∞ (fun x => (A x).inverse) s := fun x hx =>
  (h x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hA x hx)

/-- Interpolation is smooth. -/
theorem contDiffOn_interpolate {J₀ J J' : E → Phase →L[ℝ] Phase} {t : E → ℝ}
    (h₀ : ContDiffOn ℝ ∞ J₀ s) (h : ContDiffOn ℝ ∞ J s) (h' : ContDiffOn ℝ ∞ J' s)
    (ht : ContDiffOn ℝ ∞ t s) (hc : ∀ x ∈ s, IsCompatible (J₀ x)) (hJ : ∀ x ∈ s, IsTamed (J x))
    (hJ' : ∀ x ∈ s, IsTamed (J' x)) (htI : ∀ x ∈ s, t x ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun x => interpolate (J₀ x) (t x) (J x) (J' x)) s := by
  have h1 : ContDiffOn ℝ ∞ (fun x => cayley (J₀ x) (J x)) s :=
    (h.sub h₀).clm_comp (contDiffOn_inverse (h.add h₀) fun x hx =>
      (hc x hx).isInvertible_add (hJ x hx))
  have h2 : ContDiffOn ℝ ∞ (fun x => cayley (J₀ x) (J' x)) s :=
    (h'.sub h₀).clm_comp (contDiffOn_inverse (h'.add h₀) fun x hx =>
      (hc x hx).isInvertible_add (hJ' x hx))
  have h3 : ContDiffOn ℝ ∞
      (fun x => (1 - t x) • cayley (J₀ x) (J x) + t x • cayley (J₀ x) (J' x)) s :=
    ((contDiffOn_const.sub ht).smul h1).add (ht.smul h2)
  refine (contDiffOn_inverse (contDiffOn_const.sub h3) fun x hx => ?_).clm_comp
    ((contDiffOn_const.add h3).clm_comp h₀)
  exact ((hc x hx).isContraction_combination ((hc x hx).isContraction_cayley (hJ x hx))
    ((hc x hx).isContraction_cayley (hJ' x hx)) (htI x hx)).isInvertible_sub

end Smooth

/-- The pull-back of a tamed structure under a cotangent lift. -/
theorem isTamed_pullBack (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {x : Phase}
    (h : IsTamed (J (cotangentLift φ x))) : IsTamed (pullBack (cotangentLift φ) J x) := by
  have h1 := isInvertible_fderiv_cotangentLift φ x
  have h2 : ∀ v, fderiv ℝ (cotangentLift φ) x (pullBack (cotangentLift φ) J x v) =
      J (cotangentLift φ x) (fderiv ℝ (cotangentLift φ) x v) := fun v => h1.self_apply_inverse _
  have h3 : ∀ v w, fderiv ℝ (cotangentLift φ) x v = fderiv ℝ (cotangentLift φ) x w → v = w := by
    intro v w hvw
    rw [← h1.inverse_apply_self v, hvw, h1.inverse_apply_self]
  constructor
  · intro v
    apply h3
    rw [h2, h2, h.apply_apply, map_neg]
  · intro v hv
    rw [← liouvillePairing_fderiv_cotangentLift φ x, h2]
    refine h.pairing_pos _ fun h0 => hv (h3 _ _ ?_)
    rw [h0, map_zero]

/-- The pull-back of a smooth structure is smooth. -/
theorem contDiffOn_pullBack (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) :
    ContDiffOn ℝ ∞ (pullBack (cotangentLift φ) J) {x | x.2 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (cotangentLift φ)) :=
    (contDiff_cotangentLift φ).fderiv_right (by simp)
  exact (contDiffOn_inverse h1.contDiffOn fun x _ => isInvertible_fderiv_cotangentLift φ x).clm_comp
    ((hJ.comp (contDiff_cotangentLift φ).contDiffOn fun x hx =>
      cotangentLift_snd_ne_zero φ hx).clm_comp h1.contDiffOn)

/-- Where the diffeomorphism is the identity nothing changes. -/
theorem cotangentLift_eventuallyEq {φ : Space → Space} {x : Phase} (h : φ =ᶠ[nhds x.1] id) :
    cotangentLift φ =ᶠ[nhds x] id := by
  have h1 : ∀ᶠ y : Phase in nhds x, φ =ᶠ[nhds y.1] id :=
    (continuous_fst.tendsto x).eventually h.eventuallyEq_nhds
  filter_upwards [h1] with y hy
  have h2 : fderiv ℝ φ y.1 = fderiv ℝ id y.1 := hy.fderiv_eq
  have h3 : cotangentLift φ y = cotangentLift id y := by
    simp only [cotangentLift, h2, hy.eq_of_nhds]
  rw [h3, cotangentLift_id]

theorem pullBack_cotangentLift_of_eventuallyEq {φ : Space → Space} {x : Phase}
    (h : φ =ᶠ[nhds x.1] id) : pullBack (cotangentLift φ) J x = J x := by
  have h1 := cotangentLift_eventuallyEq h
  have h2 : pullBack (cotangentLift φ) J x = pullBack id J x := by
    simp only [pullBack, h1.eq_of_nhds, h1.fderiv_eq]
  rw [h2, pullBack_id]

/-- Cobordisms exist: a diffeomorphism that is the identity far away and carries one knot with a
point to another is the map of a cobordism between any structures that are standard far away.  The
two structures are interpolated by any function `χ` that is zero on the lower end and one on the
upper end. -/
theorem exists_cobordism_interpolate {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (h₀ : IsCylindrical J₀) (h₁ : IsCylindrical J₁)
    (hfar₀ : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hfar₁ : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J₁ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hp : φ p₀ = p₁) (hφ : ∃ R : ℝ, ∀ q : Space, R ≤ ‖q‖ → φ q = q) {r : ℝ}
    (hr : ∀ x : Phase, ‖x.2‖ ≤ 1 → ‖(cotangentLift φ x).2‖ < r) {χ : Phase → ℝ}
    (hχs : ContDiff ℝ ∞ χ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ0 : ∀ x : Phase, ‖x.2‖ ≤ 1 → χ x = 0)
    (hχ1 : ∀ x, r ≤ ‖(cotangentLift φ x).2‖ → χ x = 1) :
    ∃ C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C.map = φ ∧ C.ratio = r ∧
      ∀ x, C.acs x = interpolate (J₀ x) (χ x) (J₀ x) (pullBack (cotangentLift φ) J₁ x) := by
  set J' := pullBack (cotangentLift φ) J₁ with hJ'
  have ht : ∀ x : Phase, x.2 ≠ 0 → IsTamed (J' x) := fun x hx =>
    isTamed_pullBack φ (h₁.isTamed (cotangentLift_snd_ne_zero φ hx))
  have hT : ∀ x : Phase, x.2 ≠ 0 → IsTamed (interpolate (J₀ x) (χ x) (J₀ x) (J' x)) := fun x hx =>
    (h₀.isCompatible hx).isTamed_interpolate (h₀.isTamed hx) (ht x hx) (hχ x)
  refine ⟨{
    map := φ
    map_knot := hK
    map_point := hp
    acs := fun x => interpolate (J₀ x) (χ x) (J₀ x) (J' x)
    ratio := r
    lift_lt := hr
    contDiffOn := contDiffOn_interpolate h₀.contDiffOn h₀.contDiffOn
      (contDiffOn_pullBack φ h₁.contDiffOn) hχs.contDiffOn (fun x hx => h₀.isCompatible hx)
      (fun x hx => h₀.isTamed hx) ht fun x _ => hχ x
    apply_apply := fun x hx => (hT x hx).apply_apply
    pairing_pos := fun x hx => (hT x hx).pairing_pos
    lower := fun x hx hx1 => by
      rw [hχ0 x hx1]
      exact (h₀.isCompatible hx).interpolate_zero (h₀.isTamed hx)
    upper := fun x hx => by
      change interpolate (J₀ x) (χ x) (J₀ x) (J' x) = J' x
      have hx0 : x.2 ≠ 0 := by
        intro h
        have h1 := hr x (by rw [h, norm_zero]; exact zero_le_one)
        exact hx.not_gt h1
      rw [hχ1 x hx]
      exact (h₀.isCompatible hx0).interpolate_one (ht x hx0)
    far := ?_ }, rfl, rfl, fun x => rfl⟩
  obtain ⟨R₀, hR₀⟩ := hfar₀
  obtain ⟨R₁, hR₁⟩ := hfar₁
  obtain ⟨R, hR⟩ := hφ
  refine ⟨max (max R₀ R₁) (R + 1), fun x hx hxR => ⟨hR _ ?_, fun v => ?_⟩⟩
  · linarith [le_max_right (max R₀ R₁) (R + 1)]
  · have h1 : φ =ᶠ[nhds x.1] id := by
      have h3 : R < ‖x.1‖ := by linarith [le_max_right (max R₀ R₁) (R + 1)]
      filter_upwards [continuous_norm.tendsto x.1 |>.eventually (lt_mem_nhds h3)] with q hq
      exact hR q hq.le
    have h2 : J' x = J₀ x := by
      refine DFunLike.ext _ _ fun v => ?_
      rw [hJ', pullBack_cotangentLift_of_eventuallyEq h1,
        hR₁ x hx (((le_max_right _ _).trans (le_max_left _ _)).trans hxR),
        hR₀ x hx (((le_max_left _ _).trans (le_max_left _ _)).trans hxR)]
    rw [h2, (h₀.isCompatible hx).interpolate_self (h₀.isTamed hx)]
    exact hR₀ x hx (((le_max_left _ _).trans (le_max_left _ _)).trans hxR) v

/-- Cobordisms exist for any size of the upper end. -/
theorem exists_cobordism {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
    (h₀ : IsCylindrical J₀) (h₁ : IsCylindrical J₁)
    (hfar₀ : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hfar₁ : ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
      J₁ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hp : φ p₀ = p₁) (hφ : ∃ R : ℝ, ∀ q : Space, R ≤ ‖q‖ → φ q = q) {r : ℝ}
    (hr : ∀ x : Phase, ‖x.2‖ ≤ 1 → ‖(cotangentLift φ x).2‖ < r) :
    ∃ C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁, C.map = φ ∧ C.ratio = r := by
  have hc1 : IsClosed {x : Phase | ‖x.2‖ ≤ 1} :=
    isClosed_le continuous_snd.norm continuous_const
  have hc2 : IsClosed {x : Phase | r ≤ ‖(cotangentLift φ x).2‖} :=
    isClosed_le continuous_const (contDiff_cotangentLift φ).continuous.snd.norm
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, Phase) hc1 hc2
    (Set.disjoint_left.2 fun x hx hx' => (hr x hx).not_ge hx')
  obtain ⟨C, h, h', -⟩ := exists_cobordism_interpolate h₀ h₁ hfar₀ hfar₁ φ hK hp hφ hr
    (contMDiff_iff_contDiff.1 χ.contMDiff) hχ (fun x hx => hχ0 hx) fun x hx => hχ1 hx
  exact ⟨C, h, h'⟩

end KnotContact
