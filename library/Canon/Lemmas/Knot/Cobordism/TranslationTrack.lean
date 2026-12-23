/-
The surface swept out by a link that is translated.
-/
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Translate

/-!
# The track of a translation

A link `L` of `ℝ³` that is moved to its translate `L + e` along the vectors `θ t • e`, for a
smooth function `θ` which is `0` up to the time `1 / 3` and `1` from the time `2 / 3` on, sweeps
out a link cobordism from `L` to `L + e`.  Followed by the same surface seen backwards in time,
and preceded by it, it is isotopic to a product cobordism: the isotopy pushes the levels of the
cylinder sideways, by the maps `(x, t) ↦ (x + (u * β t) • e, t)`.

## Main definitions

* `Knot.profileShear`: the diffeomorphism `(x, t) ↦ (x + (u * β t) • e, t)` of `ℝ³ × ℝ`.
* `Knot.LinkCobordism.translationTrack`: the surface swept out by the translates of a link.

## Main results

* `Knot.LinkCobordism.isotopic_cylinder_of_shear`: a link cobordism whose levels are translates
  of one link, by vectors that vanish at both ends, is isotopic to the product cobordism.
* `Knot.LinkCobordism.isotopic_cylinder_translationTrack_stack_reverse`,
  `Knot.LinkCobordism.isotopic_cylinder_reverse_stack_translationTrack`: the track of a
  translation and its reverse are inverse to each other up to isotopy.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

section Translate

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The points of a translated link. -/
theorem Link.mem_carrier_translate (L : Link 𝓘(ℝ, F) F n) (v x : F) :
    x ∈ (L.translate v).carrier ↔ x - v ∈ L.carrier := by
  constructor
  · intro hx
    obtain ⟨i, s, rfl⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨i, s, ?_⟩
    show L i s = L i s + v - v
    rw [add_sub_cancel_right]
  · intro hx
    obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨i, s, ?_⟩
    show L i s + v = x
    have hs' : L i s = x - v := hs
    rw [hs', sub_add_cancel]

/-- The velocity of a translated link at a point is the velocity of the link at the point
translated back. -/
theorem Link.velocityAt_translate (L : Link 𝓘(ℝ, F) F n) (v x : F) :
    (L.translate v).velocityAt x = L.velocityAt (x - v) := by
  by_cases h : ∃ i s, L i s = x - v
  · obtain ⟨i, s, hs⟩ := h
    have hx : x = (L.translate v) i s := by
      rw [Link.translate_apply, hs, sub_add_cancel]
    have hd : deriv ((L.translate v) i) s = deriv (L i) s := by
      show deriv (fun t => L i t + v) s = deriv (L i) s
      exact deriv_add_const v
    rw [← hs, L.velocityAt_apply, hx, (L.translate v).velocityAt_apply, hd]
  · have h' : ¬ ∃ i s, (L.translate v) i s = x := by
      rintro ⟨i, s, hs⟩
      refine h ⟨i, s, ?_⟩
      rw [← hs, Link.translate_apply, add_sub_cancel_right]
    rw [Link.velocityAt, dif_neg h', Link.velocityAt, dif_neg h]

end Translate

section Shear

variable (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (e : EuclideanSpace ℝ (Fin 3))

/-- The diffeomorphism `(x, t) ↦ (x + (u * β t) • e, t)` of `ℝ³ × ℝ`, which pushes the level of
height `t` by the vector `(u * β t) • e`. -/
def profileShear (u : ℝ) :
    (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toFun p := (p.1 + (u * β p.2) • e, p.2)
  invFun p := (p.1 - (u * β p.2) • e, p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  contMDiff_toFun := contMDiff_iff_contDiff.2
    ((contDiff_fst.add (((contDiff_const (c := u)).mul
      (hβ.comp contDiff_snd)).smul contDiff_const)).prodMk contDiff_snd)
  contMDiff_invFun := contMDiff_iff_contDiff.2
    ((contDiff_fst.sub (((contDiff_const (c := u)).mul
      (hβ.comp contDiff_snd)).smul contDiff_const)).prodMk contDiff_snd)

/-- The shear with profile `β` moves the point `(x, t)` to `(x + (u * β t) • e, t)`. -/
theorem profileShear_apply (u : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    profileShear β hβ e u p = (p.1 + (u * β p.2) • e, p.2) := rfl

/-- The derivative of the shear `(x, t) ↦ (x + β t • e, t)`. -/
theorem fderiv_profileShear_one_apply (p u : EuclideanSpace ℝ (Fin 3) × ℝ) :
    fderiv ℝ (profileShear β hβ e 1) p u = (u.1 + (deriv β p.2 * u.2) • e, u.2) := by
  have hβ' : HasDerivAt β (deriv β p.2) p.2 :=
    (hβ.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (1 * β q.2) • e)
      ((((1 : ℝ) • (ContinuousLinearMap.toSpanSingleton ℝ (deriv β p.2)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ))).smulRight e) p :=
    ((hβ'.hasFDerivAt.comp p hasFDerivAt_snd).const_mul 1).smul_const e
  have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (q.1 + (1 * β q.2) • e, q.2)) _ p := (hasFDerivAt_fst.add h1).prodMk hasFDerivAt_snd
  have h3 : fderiv ℝ (profileShear β hβ e 1) p = _ := h2.fderiv
  rw [h3]
  simp [mul_comm]

end Shear

namespace LinkCobordism

variable {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
  (e : EuclideanSpace ℝ (Fin 3))

/-- A link cobordism from `L` to `L` whose level at every height `t` is the translate of `L` by
`β t • e`, for a smooth function `β` that vanishes up to the height `0` and from the height `1`
on, and which is oriented by the pair (inner product with the velocity of the translate, height
form), is isotopic to the product cobordism of `L`. -/
theorem isotopic_cylinder_of_shear {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (h0 : ∀ t ≤ 0, β t = 0)
    (h1 : ∀ t, 1 ≤ t → β t = 0) (T : LinkCobordism L L)
    (hc : ∀ x t, (x, t) ∈ T.carrier ↔ x - β t • e ∈ L.carrier)
    (hf : ∀ p, T.coframe p = collarCoframe (L.velocityAt (p.1 - β p.2 • e))) :
    (cylinder L).IsotopicB T := by
  have him : profileShear β hβ e 1 '' (cylinder L).carrier = T.carrier := by
    ext ⟨x, t⟩
    rw [hc]
    constructor
    · rintro ⟨p, hp, hpx⟩
      have h2 : p.2 = t := congrArg Prod.snd hpx
      have h3 : p.1 + (1 * β p.2) • e = x := congrArg Prod.fst hpx
      rw [← h3, h2, one_mul, add_sub_cancel_right]
      exact hp
    · intro hx
      refine ⟨(x - β t • e, t), hx, ?_⟩
      rw [profileShear_apply, one_mul, sub_add_cancel]
  refine ⟨profileShear β hβ e, ?_, fun p => ?_, ?_, him, fun V φ hφ => ?_⟩
  · show ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) =>
      (p.2.1 + (p.1 * β p.2.2) • e, p.2.2))
    exact ((contDiff_fst.comp contDiff_snd).add ((contDiff_fst.mul
      (hβ.comp (contDiff_snd.comp contDiff_snd))).smul contDiff_const)).prodMk
      (contDiff_snd.comp contDiff_snd)
  · rw [profileShear_apply, zero_mul, zero_smul, add_zero]
  · rintro u p (hp | hp)
    · rw [profileShear_apply, h0 _ hp, mul_zero, zero_smul, add_zero]
    · rw [profileShear_apply, h1 _ hp, mul_zero, zero_smul, add_zero]
  · have key := hφ.comp_homeomorph (profileShear β hβ e 1).toHomeomorph
      (profileShear β hβ e 1).contDiff (c' := T.coframe) (fun q hq => by
        show 0 < wedge (T.coframe (profileShear β hβ e 1 (φ q)))
          (fderiv ℝ (profileShear β hβ e 1) (φ q) (fderiv ℝ φ q (1, 0)))
          (fderiv ℝ (profileShear β hβ e 1) (φ q) (fderiv ℝ φ q (0, 1)))
        have hw : ∀ u w : EuclideanSpace ℝ (Fin 3) × ℝ,
            wedge (T.coframe (profileShear β hβ e 1 (φ q)))
              (fderiv ℝ (profileShear β hβ e 1) (φ q) u)
              (fderiv ℝ (profileShear β hβ e 1) (φ q) w) =
            wedge (collarCoframe (L.velocityAt (φ q).1)) u w := by
          intro u w
          rw [fderiv_profileShear_one_apply, fderiv_profileShear_one_apply, hf,
            profileShear_apply]
          simp only [one_mul, add_sub_cancel_right, wedge_apply, collarCoframe_eq,
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
            ContinuousLinearMap.coe_fst', innerSL_apply_apply, inner_add_right,
            inner_smul_right]
          ring
        rw [hw]
        exact hφ.wedge_pos hq)
    have hset : (profileShear β hβ e 1).toHomeomorph '' (cylinder L).carrier = T.carrier := him
    rw [hset] at key
    exact key

/-- The time profile of the track of a translation: a smooth function that is `0` up to the
time `1 / 3` and `1` from the time `2 / 3` on. -/
def trackProfile (t : ℝ) : ℝ := smoothStep (1 / 3) (2 / 3) t

/-- The time profile of the track of a translation is smooth. -/
theorem contDiff_trackProfile : ContDiff ℝ ∞ trackProfile := contDiff_smoothStep _ _

/-- The time profile of the track of a translation is `0` up to the time `1 / 3`. -/
theorem trackProfile_of_le {t : ℝ} (ht : t ≤ 1 / 3) : trackProfile t = 0 :=
  smoothStep_of_le (by norm_num) ht

/-- The time profile of the track of a translation is `1` from the time `2 / 3` on. -/
theorem trackProfile_of_ge {t : ℝ} (ht : 2 / 3 ≤ t) : trackProfile t = 1 :=
  smoothStep_of_ge (by norm_num) ht

/-- The surface swept out by the translates of `L` by the vectors `trackProfile t • e`, as a
link cobordism between its two ends. -/
def translationTrace :
    LinkCobordism (L.translate (trackProfile 0 • e)) (L.translate (trackProfile 1 • e)) :=
  ofFamily (fun t => L.translate (trackProfile t • e))
    (fun i => ((L.contDiff i).comp contDiff_snd).add
      ((contDiff_trackProfile.comp contDiff_fst).smul contDiff_const))
    (ε := 1 / 3) (by norm_num)
    (fun t ht => by
      rw [trackProfile_of_le ht.le, trackProfile_of_le (by norm_num)])
    (fun t ht => by
      rw [trackProfile_of_ge (by linarith), trackProfile_of_ge (by norm_num)])

/-- The track of the translation of the link `L` by the vector `e`: the link cobordism from `L`
to its translate by `e` whose level at every time `t` is the translate of `L` by
`trackProfile t • e`, oriented so that the pair (velocity of the translate, upward vector) is
positive. -/
def translationTrack : LinkCobordism L (L.translate e) where
  carrier := {p | p.1 ∈ (L.translate (trackProfile p.2 • e)).carrier}
  coframe p := collarCoframe ((L.translate (trackProfile p.2 • e)).velocityAt p.1)
  exists_chart' := (translationTrace L e).exists_chart'
  isCompact' := (translationTrace L e).isCompact'
  bottom' := by
    refine ⟨1 / 3, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (L.translate (trackProfile t • e)).carrier ↔ _
      rw [trackProfile_of_le ht.le, zero_smul, Link.mem_carrier_translate, sub_zero]
    · show collarCoframe ((L.translate (trackProfile t • e)).velocityAt (L i s)) = _
      rw [trackProfile_of_le ht.le, zero_smul, Link.velocityAt_translate, sub_zero,
        L.velocityAt_apply]
  top' := by
    refine ⟨1 / 3, by norm_num, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · show x ∈ (L.translate (trackProfile t • e)).carrier ↔ _
      rw [trackProfile_of_ge (by linarith), one_smul]
    · show collarCoframe ((L.translate (trackProfile t • e)).velocityAt ((L.translate e) i s)) = _
      rw [trackProfile_of_ge (by linarith), one_smul, (L.translate e).velocityAt_apply]

/-- The levels of the track of a translation are the translates of the link. -/
theorem mem_translationTrack_carrier (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ (translationTrack L e).carrier ↔ x - trackProfile t • e ∈ L.carrier :=
  Link.mem_carrier_translate L _ x

/-- The pair of forms of the track of a translation. -/
theorem translationTrack_coframe (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (translationTrack L e).coframe p =
      collarCoframe (L.velocityAt (p.1 - trackProfile p.2 • e)) := by
  show collarCoframe ((L.translate (trackProfile p.2 • e)).velocityAt p.1) = _
  rw [Link.velocityAt_translate]

/-- The track of a translation followed by the same surface seen backwards in time is isotopic
to the product cobordism of the link. -/
theorem isotopic_cylinder_translationTrack_stack_reverse :
    (cylinder L).IsotopicB
      ((translationTrack L e).stack (translationTrack L e).reverse) := by
  have hA : ∀ t : ℝ, t ≤ 1 / 2 →
      trackProfile (2 * t) * trackProfile (2 - 2 * t) = trackProfile (2 * t) := by
    intro t ht
    rw [trackProfile_of_ge (t := 2 - 2 * t) (by linarith), mul_one]
  have hB : ∀ t : ℝ, 1 / 2 ≤ t →
      trackProfile (2 * t) * trackProfile (2 - 2 * t) = trackProfile (2 - 2 * t) := by
    intro t ht
    rw [trackProfile_of_ge (t := 2 * t) (by linarith), one_mul]
  refine isotopic_cylinder_of_shear L e
    (β := fun t => trackProfile (2 * t) * trackProfile (2 - 2 * t))
    ((contDiff_trackProfile.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_trackProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
    (fun t ht => ?_) (fun t ht => ?_) _ (fun x t => ?_) (fun p => ?_)
  · show trackProfile (2 * t) * trackProfile (2 - 2 * t) = 0
    rw [trackProfile_of_le (t := 2 * t) (by linarith), zero_mul]
  · show trackProfile (2 * t) * trackProfile (2 - 2 * t) = 0
    rw [trackProfile_of_le (t := 2 - 2 * t) (by linarith), mul_zero]
  · show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ (translationTrack L e).carrier ∨
        1 / 2 ≤ t ∧ (x, 1 - (2 * t - 1)) ∈ (translationTrack L e).carrier) ↔
      x - (trackProfile (2 * t) * trackProfile (2 - 2 * t)) • e ∈ L.carrier
    have e1 : 1 - (2 * t - 1) = 2 - 2 * t := by ring
    rw [mem_translationTrack_carrier, mem_translationTrack_carrier, e1]
    constructor
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · rwa [hA t ht]
      · rwa [hB t ht]
    · intro h
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by rwa [hA t ht] at h⟩
      · exact Or.inr ⟨ht, by rwa [hB t ht] at h⟩
  · show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 ((translationTrack L e).coframe (p.1, 2 * p.2))
        else rescaleCoframe 2 (rescaleCoframe (-1)
          ((translationTrack L e).coframe (p.1, 1 - (2 * p.2 - 1))))) =
      collarCoframe (L.velocityAt
        (p.1 - (trackProfile (2 * p.2) * trackProfile (2 - 2 * p.2)) • e))
    have e1 : 1 - (2 * p.2 - 1) = 2 - 2 * p.2 := by ring
    rw [translationTrack_coframe, translationTrack_coframe,
      rescaleCoframe_collarCoframe (by norm_num), rescaleCoframe_collarCoframe (by norm_num),
      rescaleCoframe_collarCoframe (by norm_num), e1]
    by_cases hp : p.2 ≤ 1 / 2
    · rw [if_pos hp, hA _ hp]
    · rw [if_neg hp, hB _ (le_of_not_ge hp)]

/-- The track of a translation preceded by the same surface seen backwards in time is isotopic
to the product cobordism of the translated link. -/
theorem isotopic_cylinder_reverse_stack_translationTrack :
    (cylinder (L.translate e)).IsotopicB
      ((translationTrack L e).reverse.stack (translationTrack L e)) := by
  have hA : ∀ t : ℝ, t ≤ 1 / 2 →
      trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = trackProfile (1 - 2 * t) - 1 := by
    intro t ht
    rw [trackProfile_of_le (t := 2 * t - 1) (by linarith), add_zero]
  have hB : ∀ t : ℝ, 1 / 2 ≤ t →
      trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = trackProfile (2 * t - 1) - 1 := by
    intro t ht
    rw [trackProfile_of_le (t := 1 - 2 * t) (by linarith), zero_add]
  have hmod : ∀ (x : EuclideanSpace ℝ (Fin 3)) (a : ℝ), x - (a - 1) • e - e = x - a • e := by
    intro x a
    rw [sub_smul, one_smul]
    abel
  refine isotopic_cylinder_of_shear (L.translate e) e
    (β := fun t => trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1)
    (((contDiff_trackProfile.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
      (contDiff_trackProfile.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
        contDiff_const)
    (fun t ht => ?_) (fun t ht => ?_) _ (fun x t => ?_) (fun p => ?_)
  · show trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = 0
    rw [trackProfile_of_ge (t := 1 - 2 * t) (by linarith),
      trackProfile_of_le (t := 2 * t - 1) (by linarith)]
    norm_num
  · show trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1 = 0
    rw [trackProfile_of_le (t := 1 - 2 * t) (by linarith),
      trackProfile_of_ge (t := 2 * t - 1) (by linarith)]
    norm_num
  · show (t ≤ 1 / 2 ∧ (x, 1 - 2 * t) ∈ (translationTrack L e).carrier ∨
        1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ (translationTrack L e).carrier) ↔
      x - (trackProfile (1 - 2 * t) + trackProfile (2 * t - 1) - 1) • e ∈
        (L.translate e).carrier
    rw [mem_translationTrack_carrier, mem_translationTrack_carrier, Link.mem_carrier_translate]
    constructor
    · rintro (⟨ht, h⟩ | ⟨ht, h⟩)
      · rwa [hA t ht, hmod]
      · rwa [hB t ht, hmod]
    · intro h
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by rwa [hA t ht, hmod] at h⟩
      · exact Or.inr ⟨ht, by rwa [hB t ht, hmod] at h⟩
  · show (if p.2 ≤ 1 / 2 then rescaleCoframe 2 (rescaleCoframe (-1)
          ((translationTrack L e).coframe (p.1, 1 - 2 * p.2)))
        else rescaleCoframe 2 ((translationTrack L e).coframe (p.1, 2 * p.2 - 1))) =
      collarCoframe ((L.translate e).velocityAt
        (p.1 - (trackProfile (1 - 2 * p.2) + trackProfile (2 * p.2 - 1) - 1) • e))
    rw [translationTrack_coframe, translationTrack_coframe,
      rescaleCoframe_collarCoframe (by norm_num), rescaleCoframe_collarCoframe (by norm_num),
      rescaleCoframe_collarCoframe (by norm_num), Link.velocityAt_translate]
    by_cases hp : p.2 ≤ 1 / 2
    · rw [if_pos hp, hA _ hp, hmod]
    · rw [if_neg hp, hB _ (le_of_not_ge hp), hmod]

end LinkCobordism

end Knot
