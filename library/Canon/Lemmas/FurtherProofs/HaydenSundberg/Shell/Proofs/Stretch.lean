/-
Homeomorphisms of a normed space that stretch the unit ball along the rays from its centre.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.OnePointFamily
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Bend

/-!
# Stretches of the unit ball

Along every ray from the centre the unit ball is stretched by a piecewise linear map, so that the
sphere of radius `a` goes to the sphere of radius `b`.  Outside the ball the points rest.  These
homeomorphisms depend continuously on the two radii, also where both tend to zero, so they give
families of homeomorphisms of the one-point compactification.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.stretch a b`: the map.
* `FurtherProofs.HaydenSundberg.isFamily_stretch`: the family of homeomorphisms.
-/

open Set Filter Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b t : ℝ} {y : V}

/-- The radius `a` can be stretched to the radius `b`. -/
abbrev IsStretch (a b : ℝ) : Prop := IsBend (-1) 1 (-a) a (-b) b

theorem isStretch_of_mem_Ico (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (h : a = 0 ↔ b = 0) : IsStretch a b :=
  ⟨by linarith [ha.2], by linarith [ha.1], ha.2, by linarith [hb.2], by linarith [hb.1], hb.2, by
    rw [neg_eq_self, neg_eq_self, h]⟩

/-- The stretch of the unit ball along the rays that carries the radius `a` to the radius `b`. -/
def stretch (a b : ℝ) (y : V) : V := (bend (-1) 1 (-a) a (-b) b ‖y‖ / ‖y‖) • y

private theorem bend_zero (h : IsStretch a b) : bend (-1) 1 (-a) a (-b) b 0 = 0 := by
  have ha := h.le
  have h1 := h.slopes.2.1
  rw [h.apply_middle (by linarith) (by linarith)]
  linarith

private theorem norm_stretch (h : IsStretch a b) (y : V) :
    ‖stretch a b y‖ = bend (-1) 1 (-a) a (-b) b ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [stretch, smul_zero, norm_zero, bend_zero h]
  · rw [stretch, norm_smul, Real.norm_of_nonneg (div_nonneg ((bend_zero h).symm.trans_le
      (h.monotone (norm_nonneg y))) (norm_nonneg y)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]

/-- The stretch in the other direction is the inverse. -/
theorem stretch_stretch (h : IsStretch a b) (y : V) : stretch b a (stretch a b y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [stretch, stretch, smul_zero, smul_zero]
  · have h1 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have h2 : bend (-1) 1 (-a) a (-b) b ‖y‖ ≠ 0 := fun h2 =>
      h1 (h.strictMono.injective (h2.trans (bend_zero h).symm))
    rw [stretch, norm_stretch h, h.bend_bend, stretch, smul_smul, div_mul_div_cancel₀ h2,
      div_self h1, one_smul]

/-- Outside the unit ball the points rest. -/
theorem stretch_of_one_le (h : IsStretch a b) (hy : 1 ≤ ‖y‖) : stretch a b y = y := by
  rw [stretch, h.apply_of_ge hy, div_self (by linarith), one_smul]

/-- The sphere of radius `a` goes to the sphere of radius `b`. -/
theorem norm_stretch_eq_iff (h : IsStretch a b) : ‖stretch a b y‖ = b ↔ ‖y‖ = a := by
  rw [norm_stretch h, h.eq_snd_iff]

/-- Every hyperplane through the centre is preserved. -/
theorem stretch_eq_zero_iff (h : IsStretch a b) (f : V →ₗ[ℝ] ℝ) :
    f (stretch a b y) = 0 ↔ f y = 0 := by
  have key : ∀ {a b : ℝ} {y : V}, f y = 0 → f (stretch a b y) = 0 := fun h => by
    rw [stretch, map_smul, h, smul_zero]
  exact ⟨fun h1 => stretch_stretch h y ▸ key h1, key⟩

/-- **Joint continuity**, also where the two radii tend to zero. -/
theorem continuous_stretch {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {f : X → V}
    (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) (h : ∀ x, IsStretch (a x) (b x)) :
    Continuous fun x => stretch (a x) (b x) (f x) := by
  have h1 : Continuous fun x => bend (-1) 1 (-a x) (a x) (-b x) (b x) ‖f x‖ :=
    continuous_bend ha.neg ha hb.neg hb hf.norm h
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne (f x) 0 with hx | hx
  · have h2 := h1.tendsto x
    rw [hx, norm_zero, bend_zero (h x)] at h2
    rw [ContinuousAt, hx, stretch, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact h2.congr fun y => (norm_stretch (h y) _).symm
  · exact (h1.continuousAt.div hf.norm.continuousAt (norm_ne_zero_iff.2 hx)).smul hf.continuousAt

/-- **The family of stretches** of the space with a point at infinity. -/
theorem isFamily_stretch [ProperSpace V] {a b : unitInterval → ℝ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ t, IsStretch (a t) (b t)) :
    ∃ Θ : unitInterval → OnePoint V ≃ₜ OnePoint V, DiscPair.IsFamily Θ ∧
      (∀ t (y : V), Θ t y = stretch (a t) (b t) y) ∧ ∀ t, Θ t OnePoint.infty = OnePoint.infty := by
  let G : unitInterval → V ≃ₜ V := fun t =>
    { toFun := stretch (a t) (b t)
      invFun := stretch (b t) (a t)
      left_inv := stretch_stretch (h t)
      right_inv := stretch_stretch (h t).symm
      continuous_toFun := continuous_stretch continuous_const continuous_const continuous_id
        fun _ => h t
      continuous_invFun := continuous_stretch continuous_const continuous_const continuous_id
        fun _ => (h t).symm }
  have hp : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have hG := DiscPair.isFamily_onePointCongr (G := fun t => G (projIcc 0 1 zero_le_one t)) (C := 2)
    (continuous_stretch (ha.comp (hp.comp continuous_fst)) (hb.comp (hp.comp continuous_fst))
      continuous_snd fun p => h _).continuousOn fun t _ y => by
    generalize projIcc 0 1 zero_le_one t = t
    show dist (stretch (a t) (b t) y) y ≤ 2
    rcases le_total 1 ‖y‖ with hy | hy
    · rw [stretch_of_one_le (h t) hy, dist_self]
      exact zero_le_two
    · refine (dist_le_norm_add_norm _ _).trans ?_
      have := ((h t).monotone hy).trans_eq ((h t).apply_of_ge le_rfl)
      rw [norm_stretch (h t)]
      linarith
  simp only [projIcc_val] at hG
  exact ⟨fun t => (G t).onePointCongr, hG, fun _ _ => rfl, fun _ => rfl⟩

end FurtherProofs.HaydenSundberg
