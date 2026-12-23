/-
The picture of two handlebodies side by side.
-/
import Canon.Lemmas.FurtherNotions.KirbySum.Bands
import Canon.Lemmas.FurtherNotions.KirbyValue.PictureMap

/-!
# Pictures of boundary connected sums

The picture of a boundary connected sum consists of the images of the two pictures.  Near the floor
and near the ceiling the two parts are moved by translations, so that the legs at the bottom and at
the top of the cube are carried to legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.picture_beside`
-/

open Set Function Metric Topology TopologicalSpace Skein CategoryTheory RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySum

open RelativeHandlebody

/-! ### Translations near the floor and near the ceiling -/

variable {s t : ℕ} {h : ℝ} {p : Space}

/-- Near a point where a map of space is a translation its differential is the identity. -/
theorem fderiv_eq_id_of_eventuallyEq {g : Space → Space} {d : Space}
    (h : g =ᶠ[𝓝 p] fun q => q + d) : fderiv ℝ g p = ContinuousLinearMap.id ℝ Space := by
  rw [h.fderiv_eq, fderiv_add_const, fderiv_fun_id]

/-- The coordinates of space are continuous. -/
theorem continuousAt_apply (i : Fin 3) (p : Space) : ContinuousAt (fun q : Space => q i) p :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.continuousAt

/-- Near the floor, to the left of the wall, the map to the left side is the identity. -/
theorem putLeft_floor (hh : 1 ≤ h) (h0 : p 0 + 1 / 4 < 2 * s) (h2 : p 2 < 1 / 4) :
    putLeft s t h p = p ∧ fderiv ℝ (putLeft s t h) p = ContinuousLinearMap.id ℝ Space := by
  have e : putLeft s t h =ᶠ[𝓝 p] fun q => q + 0 := by
    filter_upwards [((continuousAt_apply 0 p).add_const _).eventually_lt_const h0,
      (continuousAt_apply 2 p).eventually_lt_const h2] with q h0 h2
    rw [putLeft_eq (by rw [compress_of_le hh h2.le, wall_of_le s t h2.le]; exact h0.le),
      compress_of_le hh h2.le]
    ext i
    fin_cases i <;> simp
  exact ⟨e.self_of_nhds.trans (add_zero p), fderiv_eq_id_of_eventuallyEq e⟩

/-- Near the ceiling, to the left of the wall, the map to the left side moves the ceiling of the
slab of height `h` vertically to that of the slab of height `1`. -/
theorem putLeft_ceiling (hh : 1 ≤ h) (h0 : p 0 + 1 / 4 < 2 * t) (h2 : h - 1 / 4 < p 2) :
    putLeft s t h p = raise (1 - h) p ∧
      fderiv ℝ (putLeft s t h) p = ContinuousLinearMap.id ℝ Space := by
  have e : putLeft s t h =ᶠ[𝓝 p] fun q => q + EuclideanSpace.single 2 (1 - h) := by
    filter_upwards [((continuousAt_apply 0 p).add_const _).eventually_lt_const h0,
      (continuousAt_apply 2 p).eventually_const_lt h2] with q h0 h2
    rw [putLeft_eq (by rw [compress_of_ge hh h2.le, wall_of_ge s t (by linarith)]; exact h0.le),
      compress_of_ge hh h2.le]
    ext i
    fin_cases i <;> simp
    ring
  exact ⟨e.self_of_nhds, fderiv_eq_id_of_eventuallyEq e⟩

/-- Near the floor the map to the right side moves everything to the right by the width of the `s`
handles on the left. -/
theorem putRight_floor (hh : 1 ≤ h) (h0 : 1 / 4 < p 0) (h2 : p 2 < 1 / 4) :
    putRight s t h p = p + EuclideanSpace.single 0 (2 * (s : ℝ)) ∧
      fderiv ℝ (putRight s t h) p = ContinuousLinearMap.id ℝ Space := by
  have e : putRight s t h =ᶠ[𝓝 p] fun q => q + EuclideanSpace.single 0 (2 * (s : ℝ)) := by
    filter_upwards [(continuousAt_apply 0 p).eventually_const_lt h0,
      (continuousAt_apply 2 p).eventually_lt_const h2] with q h0 h2
    rw [putRight_eq h0.le, compress_of_le hh h2.le, wall_of_le s t h2.le]
    ext i
    fin_cases i <;> simp [add_comm]
  exact ⟨e.self_of_nhds, fderiv_eq_id_of_eventuallyEq e⟩

/-- Near the ceiling the map to the right side moves everything to the right by the width of the
`t` handles on the left, and the ceiling of the slab of height `h` to that of the slab of height
`1`. -/
theorem putRight_ceiling (hh : 1 ≤ h) (h0 : 1 / 4 < p 0) (h2 : h - 1 / 4 < p 2) :
    putRight s t h p = raise (1 - h) p + EuclideanSpace.single 0 (2 * (t : ℝ)) ∧
      fderiv ℝ (putRight s t h) p = ContinuousLinearMap.id ℝ Space := by
  have e : putRight s t h =ᶠ[𝓝 p] fun q => q + (EuclideanSpace.single 2 (1 - h) +
      EuclideanSpace.single 0 (2 * (t : ℝ))) := by
    filter_upwards [(continuousAt_apply 0 p).eventually_const_lt h0,
      (continuousAt_apply 2 p).eventually_const_lt h2] with q h0 h2
    rw [putRight_eq h0.le, compress_of_ge hh h2.le, wall_of_ge s t (by linarith)]
    ext i
    fin_cases i <;> simp [add_comm]
    ring
  exact ⟨e.self_of_nhds.trans (add_assoc _ _ _).symm, fderiv_eq_id_of_eventuallyEq e⟩

/-- The vertical line through the centre of a foot of the standard handle `i` lies in the strip of
that handle. -/
theorem axis_apply_zero_mem (i : ℕ) (e : Bool) (z z' : ℝ) :
    raise z (standardFoot i z' e 0) 0 ∈ Icc (2 * i + 1 / 2 : ℝ) (2 * i + 3 / 2) := by
  rw [raise_apply_zero]
  cases e <;> constructor <;> simp [standardFoot] <;> norm_num

/-- Below the floor, the vertical line through a foot of a handle on the floor stays where it is
on the left side. -/
theorem putLeft_axis_floor (hh : 1 ≤ h) {i : ℕ} (hi : i < s) (e : Bool) {z : ℝ} (hz : z ≤ 0) :
    putLeft s t h (raise z (standardFoot i 0 e 0)) = raise z (standardFoot i 0 e 0) ∧
      fderiv ℝ (putLeft s t h) (raise z (standardFoot i 0 e 0)) = .id ℝ Space := by
  have h0 := (axis_apply_zero_mem i e z 0).2
  have hi' : (i : ℝ) + 1 ≤ s := by exact_mod_cast hi
  exact putLeft_floor hh (by linarith) (by
    rw [raise_apply_two, standardFoot_zero_two]
    linarith)

/-- Above the ceiling, the vertical line through a foot of a handle on the ceiling becomes the
line through the same foot at height `1` on the left side. -/
theorem putLeft_axis_ceiling (hh : 1 ≤ h) {i : ℕ} (hi : i < t) (e : Bool) {z : ℝ} (hz : 0 ≤ z) :
    putLeft s t h (raise z (standardFoot i h e 0)) = raise z (standardFoot i 1 e 0) ∧
      fderiv ℝ (putLeft s t h) (raise z (standardFoot i h e 0)) = .id ℝ Space := by
  have h0 := (axis_apply_zero_mem i e z h).2
  have hi' : (i : ℝ) + 1 ≤ t := by exact_mod_cast hi
  have h1 := putLeft_ceiling (s := s) (t := t) hh (p := raise z (standardFoot i h e 0))
    (by linarith) (by
      rw [raise_apply_two, standardFoot_zero_two]
      linarith)
  refine ⟨h1.1.trans ?_, h1.2⟩
  ext j
  cases e <;> fin_cases j <;> simp [standardFoot]
  all_goals ring

/-- Below the floor, the vertical line through a foot of the handle `i` becomes the one through
the foot of the handle `s + i` on the right side. -/
theorem putRight_axis_floor (hh : 1 ≤ h) (i : ℕ) (e : Bool) {z : ℝ} (hz : z ≤ 0) :
    putRight s t h (raise z (standardFoot i 0 e 0)) = raise z (standardFoot (s + i) 0 e 0) ∧
      fderiv ℝ (putRight s t h) (raise z (standardFoot i 0 e 0)) = .id ℝ Space := by
  have h0 := (axis_apply_zero_mem i e z 0).1
  have h1 := putRight_floor (s := s) (t := t) hh (p := raise z (standardFoot i 0 e 0))
    (by linarith [i.cast_nonneg (α := ℝ)]) (by
      rw [raise_apply_two, standardFoot_zero_two]
      linarith)
  refine ⟨h1.1.trans ?_, h1.2⟩
  ext j
  cases e <;> fin_cases j <;> simp [standardFoot]
  all_goals ring

/-- Above the ceiling, the vertical line through a foot of the handle `i` becomes the one through
the foot of the handle `t + i` at height `1` on the right side. -/
theorem putRight_axis_ceiling (hh : 1 ≤ h) (i : ℕ) (e : Bool) {z : ℝ} (hz : 0 ≤ z) :
    putRight s t h (raise z (standardFoot i h e 0)) = raise z (standardFoot (t + i) 1 e 0) ∧
      fderiv ℝ (putRight s t h) (raise z (standardFoot i h e 0)) = .id ℝ Space := by
  have h0 := (axis_apply_zero_mem i e z h).1
  have h1 := putRight_ceiling (s := s) (t := t) hh (p := raise z (standardFoot i h e 0))
    (by linarith [i.cast_nonneg (α := ℝ)]) (by
      rw [raise_apply_two, standardFoot_zero_two]
      linarith)
  refine ⟨h1.1.trans ?_, h1.2⟩
  ext j
  cases e <;> fin_cases j <;> simp [standardFoot]
  all_goals ring

end FurtherNotions.KirbySum

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

open KirbySum

/-! ### The picture -/

variable {s t s' t' n n' : ℕ} {V : OneHandlebody s t} {V' : OneHandlebody s' t'}
  {b : Fin n → ℝ × ℝ → V.region.Front} {b' : Fin n' → ℝ × ℝ → V'.region.Front}
  {φ φ' : AttachingMap} {p τ ν : Space} {c : ℝ}

/-- The picture of two handlebodies side by side contains the image of the first picture. -/
theorem IsPicturePoint.beside_right (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (h : V.IsPicturePoint (cutRadius fun _ => c) b p τ ν) :
    (V.beside V').IsPicturePoint (cutRadius fun _ => c) (besideBands b b')
      (putLeft s t V.height p) (fderiv ℝ (putLeft s t V.height) p τ)
        (fderiv ℝ (putLeft s t V.height) p ν) := by
  have hL := isPositiveEmbedding_putLeft s t V.one_le_height
  obtain ⟨hf, hp⟩ | @⟨i, hi, e, z, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩ := h
  · refine .outside (Region.isFrame_append_iff.2 (Or.inl ((hL.isFrame_map_iff _).2
      ⟨_, _, _, hf, rfl, rfl, rfl⟩))) fun φ' hφ' e ⟨v, hv, hvp⟩ => ?_
    have hv2 : v ∈ closedBall (0 : Space) 2 :=
      closedBall_subset_closedBall (cutRadius_const_mem hc φ' e).2.le (ball_subset_closedBall hv)
    obtain ⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
    · rw [h e hv2] at hvp
      exact hp φ hφ e ⟨v, hv, hL.injective hvp⟩
    · rw [h e hv2] at hvp
      exact putLeft_ne_putRight _ _ hvp.symm
  · obtain ⟨h1, h2⟩ := putLeft_axis_floor (t := t) V.one_le_height hi e
      (by linarith [(cutRadius_const_mem hc (standardFoot i 0) e).1] : z ≤ 0)
    rw [h1, h2]
    exact .floor (by omega) hz hz'
  · obtain ⟨h1, h2⟩ := putLeft_axis_ceiling (s := s) V.one_le_height hi e
      (by linarith [(cutRadius_const_mem hc (standardFoot i V.height) e).1] : 0 ≤ z)
    rw [h1, h2]
    exact .ceiling (V := V.beside V') (by omega) hz hz'

/-- The picture of two handlebodies side by side contains the image of the second picture. -/
theorem IsPicturePoint.beside_left (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (h : V'.IsPicturePoint (cutRadius fun _ => c) b' p τ ν) :
    (V.beside V').IsPicturePoint (cutRadius fun _ => c) (besideBands b b')
      (putRight s t V'.height p) (fderiv ℝ (putRight s t V'.height) p τ)
        (fderiv ℝ (putRight s t V'.height) p ν) := by
  have hR := isPositiveEmbedding_putRight s t V'.one_le_height
  obtain ⟨hf, hp⟩ | @⟨i, hi, e, z, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩ := h
  · refine .outside (Region.isFrame_append_iff.2 (Or.inr ((hR.isFrame_map_iff _).2
      ⟨_, _, _, hf, rfl, rfl, rfl⟩))) fun φ' hφ' e ⟨v, hv, hvp⟩ => ?_
    have hv2 : v ∈ closedBall (0 : Space) 2 :=
      closedBall_subset_closedBall (cutRadius_const_mem hc φ' e).2.le (ball_subset_closedBall hv)
    obtain ⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
    · rw [h e hv2] at hvp
      exact putLeft_ne_putRight _ _ hvp
    · rw [h e hv2] at hvp
      exact hp φ hφ e ⟨v, hv, hR.injective hvp⟩
  · obtain ⟨h1, h2⟩ := putRight_axis_floor (s := s) (t := t) V'.one_le_height i e
      (by linarith [(cutRadius_const_mem hc (standardFoot i 0) e).1] : z ≤ 0)
    rw [h1, h2]
    exact .floor (by omega) hz hz'
  · obtain ⟨h1, h2⟩ := putRight_axis_ceiling (s := s) (t := t) V'.one_le_height i e
      (by linarith [(cutRadius_const_mem hc (standardFoot i V'.height) e).1] : 0 ≤ z)
    rw [h1, h2]
    exact .ceiling (V := V.beside V') (by omega) hz hz'

/-- The triple `(p, τ, ν)` is the image under the map `g` of space of one with the property `P`. -/
def IsImagePoint (g : Space → Space) (P : Space → Space → Space → Prop) (p τ ν : Space) : Prop :=
  ∃ p' τ' ν', P p' τ' ν' ∧ g p' = p ∧ fderiv ℝ g p' τ' = τ ∧ fderiv ℝ g p' ν' = ν

/-- Where the map of space has the identity as its differential, a triple with the property at the
point above is an image with the same two vectors. -/
theorem isImagePoint_of_fderiv_eq_id {g : Space → Space} {P : Space → Space → Space → Prop}
    {p' : Space} (hP : P p' τ ν) (h : g p' = p ∧ fderiv ℝ g p' = .id ℝ Space) :
    IsImagePoint g P p τ ν :=
  ⟨p', τ, ν, hP, h.1, by rw [h.2]; rfl, by rw [h.2]; rfl⟩

/-- The picture of two handlebodies side by side consists of the images of the two pictures. -/
theorem IsPicturePoint.isImagePoint_or (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (h : (V.beside V').IsPicturePoint (cutRadius fun _ => c) (besideBands b b') p τ ν) :
    IsImagePoint (putLeft s t V.height) (V.IsPicturePoint (cutRadius fun _ => c) b) p τ ν ∨
      IsImagePoint (putRight s t V'.height) (V'.IsPicturePoint (cutRadius fun _ => c) b')
        p τ ν := by
  obtain ⟨hf, hp⟩ | @⟨i, hi, e, z, hz, hz'⟩ | @⟨i, hi, e, z, hz, hz'⟩ := h
  · have hv2 : ∀ φ e v, v ∈ ball (0 : Space) (cutRadius (fun _ => c) φ e) →
        v ∈ closedBall (0 : Space) 2 := fun φ e v hv =>
      closedBall_subset_closedBall (cutRadius_const_mem hc φ e).2.le (ball_subset_closedBall hv)
    obtain hf | hf := Region.isFrame_append_iff.1 hf
    · obtain ⟨p', τ', ν', hf', rfl, h⟩ :=
        ((isPositiveEmbedding_putLeft s t V.one_le_height).isFrame_map_iff _).1 hf
      refine Or.inl ⟨p', τ', ν', .outside hf' fun φ hφ e ⟨v, hv, hvp⟩ => ?_, rfl, h⟩
      obtain ⟨φ', hφ', h'⟩ := V.exists_carriesFeet_putLeft V' hφ
      have h2 : φ' e v = putLeft s t V.height (φ e v) := h' e (hv2 φ e v hv)
      rw [cutRadius_const_eq c φ φ' e] at hv
      exact hp φ' hφ' e ⟨v, hv, h2.trans (congrArg _ hvp)⟩
    · obtain ⟨p', τ', ν', hf', rfl, h⟩ :=
        ((isPositiveEmbedding_putRight s t V'.one_le_height).isFrame_map_iff _).1 hf
      refine Or.inr ⟨p', τ', ν', .outside hf' fun φ hφ e ⟨v, hv, hvp⟩ => ?_, rfl, h⟩
      obtain ⟨φ', hφ', h'⟩ := V.exists_carriesFeet_putRight V' hφ
      have h2 : φ' e v = putRight s t V'.height (φ e v) := h' e (hv2 φ e v hv)
      rw [cutRadius_const_eq c φ φ' e] at hv
      exact hp φ' hφ' e ⟨v, hv, h2.trans (congrArg _ hvp)⟩
  · have hz0 : z ≤ 0 := by linarith [(cutRadius_const_mem hc (standardFoot i 0) e).1]
    rcases lt_or_ge i s with his | his
    · exact Or.inl (isImagePoint_of_fderiv_eq_id (.floor his hz hz')
        (putLeft_axis_floor V.one_le_height his e hz0))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le his
      rw [cutRadius_const_eq c _ (standardFoot j 0)] at hz'
      exact Or.inr (isImagePoint_of_fderiv_eq_id (.floor (by omega) hz hz')
        (putRight_axis_floor V'.one_le_height j e hz0))
  · have hz0 : 0 ≤ z := by
      linarith [(cutRadius_const_mem hc (standardFoot i (V.beside V').height) e).1]
    rcases lt_or_ge i t with hit | hit
    · rw [cutRadius_const_eq c _ (standardFoot i V.height)] at hz
      exact Or.inl (isImagePoint_of_fderiv_eq_id (.ceiling hit hz hz')
        (putLeft_axis_ceiling V.one_le_height hit e hz0))
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hit
      rw [cutRadius_const_eq c _ (standardFoot j V'.height)] at hz
      exact Or.inr (isImagePoint_of_fderiv_eq_id (.ceiling (by omega) hz hz')
        (putRight_axis_ceiling V'.one_le_height j e hz0))

variable {C : Type*} [Category C] (X : C) {u u' w : AttachingMap → Bool → Arrow C}

/-- The ribbons of the image of a picture. -/
theorem picture_map_fst {ρ : AttachingMap → Bool → ℝ} {g : Space → Space} (hg : ContDiff ℝ ∞ g)
    (h : ℝ) : ((V.picture ρ b X u).map (inCube V.height h g)).1 =
      {z | ∃ p τ ν, IsImagePoint g (V.IsPicturePoint ρ b) p τ ν ∧
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ k : ℝ,
          z = (toCube h p, a • fderiv ℝ (toCube h) p τ,
            b • fderiv ℝ (toCube h) p ν + k • fderiv ℝ (toCube h) p τ, X)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, rfl⟩
    refine ⟨_, _, _, ⟨p, τ, ν, hp, rfl, rfl, rfl⟩, a, ha, b, hb, k, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hg]
  · rintro _ ⟨_, _, _, ⟨p, τ, ν, hp, rfl, rfl, rfl⟩, a, ha, b, hb, k, rfl⟩
    refine ⟨_, ⟨p, τ, ν, hp, a, ha, b, hb, k, rfl⟩, ?_⟩
    simp only [inCube_toCube V.height_pos, map_add, map_smul, fderiv_inCube V.height_pos _ hg]

/-- The coupon in a carried foot is the image of the coupon in the given foot. -/
theorem coupon_eq_of_carriesFeet {h h' : ℝ} (hh : 0 < h) {g : Space → Space}
    (hφ : CarriesFeet g φ φ') {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) (e : Bool) :
    (unitSquare.domRestrict fun q => toCube h' (φ' e (couponSquare r e q))) =
      inCube h h' g ∘ unitSquare.domRestrict fun q => toCube h (φ e (couponSquare r e q)) := by
  funext q
  refine (congrArg (toCube h') (hφ e ?_)).trans (inCube_toCube hh h' g _).symm
  exact mem_closedBall_zero_iff.2 ((norm_couponSquare_le hr.1 e q.2).trans hr.2)

/-- **The picture of two handlebodies side by side** consists of the two pictures. -/
theorem picture_beside (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hu : ∀ φ ∈ V.region.feet, ∀ φ' ∈ (V.beside V').region.feet,
      CarriesFeet (putLeft s t V.height) φ φ' → w φ' = u φ)
    (hu' : ∀ φ ∈ V'.region.feet, ∀ φ' ∈ (V.beside V').region.feet,
      CarriesFeet (putRight s t V'.height) φ φ' → w φ' = u' φ) :
    (V.beside V').picture (cutRadius fun _ => c) (besideBands b b') X w =
      (V.picture (cutRadius fun _ => c) b X u).map (inCube V.height 1 (putLeft s t V.height)) ⊔
        (V'.picture (cutRadius fun _ => c) b' X u').map
          (inCube V'.height 1 (putRight s t V'.height)) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sup,
      picture_map_fst X (isPositiveEmbedding_putLeft s t V.one_le_height).contDiff,
      picture_map_fst X (isPositiveEmbedding_putRight s t V'.one_le_height).contDiff]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, τ, ν, hp, h⟩
      exact (hp.isImagePoint_or hc).imp (fun h' => ⟨p, τ, ν, h', h⟩) fun h' => ⟨p, τ, ν, h', h⟩
    · rintro _ ⟨_, _, _, ⟨p, τ, ν, hp, rfl, rfl, rfl⟩, h⟩
      exact ⟨_, _, _, hp.beside_right hc, h⟩
    · rintro _ ⟨_, _, _, ⟨p, τ, ν, hp, rfl, rfl, rfl⟩, h⟩
      exact ⟨_, _, _, hp.beside_left hc, h⟩
  · have hr := fun φ e => Ioo_subset_Icc_self (Ioo_subset_Ioo_left (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (cutRadius_const_mem hc φ e))
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨φ', hφ', e, rfl⟩
      obtain ⟨φ, hφ, h⟩ | ⟨φ, hφ, h⟩ := V.exists_carriesFeet_of_mem_beside V' hφ'
      · refine Or.inl ⟨_, ⟨φ, hφ, e, rfl⟩, Prod.ext ?_ (congrFun (hu φ hφ φ' hφ' h) e).symm⟩
        rw [cutRadius_const_eq c φ' φ e]
        exact (coupon_eq_of_carriesFeet V.height_pos h (hr φ e) e).symm
      · refine Or.inr ⟨_, ⟨φ, hφ, e, rfl⟩, Prod.ext ?_ (congrFun (hu' φ hφ φ' hφ' h) e).symm⟩
        rw [cutRadius_const_eq c φ' φ e]
        exact (coupon_eq_of_carriesFeet V'.height_pos h (hr φ e) e).symm
    · rintro _ ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
      obtain ⟨φ', hφ', h⟩ := V.exists_carriesFeet_putLeft V' hφ
      refine ⟨φ', hφ', e, Prod.ext ?_ (congrFun (hu φ hφ φ' hφ' h) e).symm⟩
      rw [cutRadius_const_eq c φ' φ e]
      exact (coupon_eq_of_carriesFeet V.height_pos h (hr φ e) e).symm
    · rintro _ ⟨_, ⟨φ, hφ, e, rfl⟩, rfl⟩
      obtain ⟨φ', hφ', h⟩ := V.exists_carriesFeet_putRight V' hφ
      refine ⟨φ', hφ', e, Prod.ext ?_ (congrFun (hu' φ hφ φ' hφ' h) e).symm⟩
      rw [cutRadius_const_eq c φ' φ e]
      exact (coupon_eq_of_carriesFeet V'.height_pos h (hr φ e) e).symm

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
