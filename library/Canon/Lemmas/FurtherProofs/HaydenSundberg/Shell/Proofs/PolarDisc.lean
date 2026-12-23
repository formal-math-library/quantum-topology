/-
Discs in the four-ball which meet the concentric spheres in round circles.
-/
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Cone
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Family
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Shell.Proofs.Stretch

/-!
# Discs made of circles

A disc in the ball, beside a cone over a part of the upper half of the sphere, which meets the
concentric spheres in horizontal circles about the lower half axis is as good as the flat disc.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.polarDisc r₀ a`: the disc with the circles of radius `a s`.
* `FurtherProofs.HaydenSundberg.exists_carries_lowerDisc`: it can be made flat.
-/

open Set Metric Function Topology Knot

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair (IsFamily isFamily_const)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev B4 := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The circle of radius `a` about the lower pole, in stereographic coordinates. -/
def polarCircle (a : ℝ) : Set S3 := stereoInv '' {y | ‖y‖ = a ∧ y 2 = 0}

/-- The disc which meets the sphere of radius `s`, for `r₀ ≤ s`, in the circle of radius `a s`. -/
def polarDisc (r₀ : ℝ) (a : unitInterval → ℝ) : Set B4 :=
  rayPoint '' {p | r₀ ≤ p.2 ∧ p.1 ∈ polarCircle (a p.2)}

/-- The circles begin at the radius `r₀` with a point. -/
structure IsPolarProfile (r₀ : ℝ) (a : unitInterval → ℝ) : Prop where
  /-- The disc does not reach the centre. -/
  pos : 0 < r₀
  /-- The disc is not empty. -/
  lt_one : r₀ < 1
  /-- The circles depend continuously on the radius. -/
  continuous : Continuous a
  /-- They are in the lower half. -/
  mem_Ico : ∀ s, a s ∈ Ico (0 : ℝ) 1
  /-- At the beginning there is a point. -/
  eq_zero_iff : ∀ s, a s = 0 ↔ (s : ℝ) ≤ r₀

variable {r₀ r₁ : ℝ} {a b : unitInterval → ℝ}

theorem rayPoint_mem_polarDisc (h : 0 < r₀) {p : S3 × unitInterval} :
    rayPoint p ∈ polarDisc r₀ a ↔ r₀ ≤ p.2 ∧ p.1 ∈ polarCircle (a p.2) := by
  refine ⟨fun ⟨q, hq, he⟩ => ?_, fun h => ⟨p, h, rfl⟩⟩
  rcases rayPoint_eq_iff.1 he with rfl | ⟨h1, -⟩
  · exact hq
  · have h2 : r₀ ≤ q.2 := hq.1
    rw [h1] at h2
    exact absurd h2 (not_le.2 h)

/-- The families of stretches of the sphere. -/
private theorem exists_sphere_stretch (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t, IsStretch (a t) (b t)) :
    ∃ Θ : unitInterval → S3 ≃ₜ S3, IsFamily Θ ∧
      (∀ t (u : S3), 0 < (u : E4) 3 → Θ t u = u) ∧
      ∀ t u, u ∈ polarCircle (a t) ↔ Θ t u ∈ polarCircle (b t) := by
  obtain ⟨Θ, hΘ, hΘy, hΘi⟩ := isFamily_stretch (V := E3) ha hb h
  set e := onePointHomeomorphSphere
  have he : ∀ y : E3, e y = stereoInv y := fun _ => rfl
  refine ⟨fun t => e.symm.trans ((Θ t).trans e),
    (isFamily_const e.symm).trans (hΘ.trans (isFamily_const e)), fun t u hu => ?_, fun t u => ?_⟩
  · obtain ⟨z, rfl⟩ := e.surjective u
    show e (Θ t (e.symm (e z))) = e z
    rw [e.symm_apply_apply]
    induction z with
    | infty => rw [hΘi]
    | coe y =>
      rw [he, stereoInv_apply] at hu
      have h1 : 0 < (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := hu
      have h2 : 0 < ‖y‖ ^ 2 - 1 := (div_pos_iff_of_pos_right (by positivity)).1 h1
      rw [hΘy, stretch_of_one_le (h t) (by nlinarith [norm_nonneg y])]
  · obtain ⟨z, rfl⟩ := e.surjective u
    show _ ↔ e (Θ t (e.symm (e z))) ∈ _
    rw [e.symm_apply_apply]
    induction z with
    | infty =>
      rw [hΘi]
      have h1 : ∀ c, e OnePoint.infty ∉ polarCircle c := fun c ⟨y, _, hy⟩ =>
        OnePoint.coe_ne_infty y (e.injective hy)
      exact iff_of_false (h1 _) (h1 _)
    | coe y =>
      rw [hΘy, he, he, polarCircle, polarCircle, stereoInv_injective.mem_set_image,
        stereoInv_injective.mem_set_image]
      exact and_congr (norm_stretch_eq_iff (h t)).symm
        (stretch_eq_zero_iff (h t) (EuclideanSpace.proj (2 : Fin 3)).toLinearMap).symm

/-- Two discs made of circles, beside the same cone, differ by a homeomorphism of the ball. -/
theorem exists_carries_polarDisc (ha : IsPolarProfile r₀ a) (hb : IsPolarProfile r₁ b) {K : Set S3}
    (hK : ∀ u ∈ K, 0 < (u : E4) 3) :
    ∃ β : S3 ≃ₜ S3, (∀ u ∈ K, β u = u) ∧
      Carries β (radialCone K ∪ polarDisc r₀ a) (radialCone K ∪ polarDisc r₁ b) := by
  have hr : IsBend 0 1 r₀ r₀ r₁ r₁ := isBend_of_mem_Ioo ⟨ha.pos, ha.lt_one⟩ ⟨hb.pos, hb.lt_one⟩
  have h0 : ∀ t, hr.homeomorph t = 0 ↔ t = 0 := fun t =>
    hr.homeomorph.injective.eq_iff' hr.homeomorph_zero
  obtain ⟨Θ, hΘ, hΘK, hΘc⟩ := exists_sphere_stretch (b := fun t => b (hr.homeomorph t))
    ha.continuous (hb.continuous.comp hr.homeomorph.continuous) fun t =>
      isStretch_of_mem_Ico (ha.mem_Ico t) (hb.mem_Ico _) (by
        rw [ha.eq_zero_iff, hb.eq_zero_iff]
        exact hr.le_fst_iff.symm)
  obtain ⟨R, hR⟩ := exists_rayMap ((familyMap hΘ).trans
    ((Homeomorph.refl S3).prodCongr hr.homeomorph)) fun p => h0 p.2
  refine ⟨Θ 1, fun u hu => hΘK 1 u (hK u hu), R, fun u => ?_, fun x => ?_⟩
  · rw [← rayPoint_one, hR, ← rayPoint_one]
    exact congrArg rayPoint (Prod.ext rfl hr.homeomorph_one)
  · obtain ⟨⟨u, s⟩, rfl⟩ := surjective_rayPoint x
    rw [hR, mem_union, mem_union, rayPoint_mem_radialCone, rayPoint_mem_radialCone,
      rayPoint_mem_polarDisc ha.pos, rayPoint_mem_polarDisc hb.pos]
    refine or_congr (or_congr ⟨fun hu => ?_, fun hu => ?_⟩ (and_congr_left' (h0 s).symm))
      (and_congr hr.fst_le_iff.symm (hΘc s u))
    · show Θ s u ∈ K
      rwa [hΘK s u (hK u hu)]
    · exact (Θ s).injective (hΘK s _ (hK _ hu)) ▸ hu

/-- A surface in the shell whose levels consist of the set `K` and of circles, with the cone over `K`
as cap, is this cone and a disc made of circles. -/
theorem carries_attach_polarDisc {A : Set (S3 × ℝ)} {K : Set S3} (hr : 1 / 2 < r₀) (β : S3 ≃ₜ S3)
    (hA : ∀ (u : S3) (s : unitInterval), 1 / 2 ≤ (s : ℝ) →
      ((u, 2 - 2 * (s : ℝ)) ∈ A ↔ u ∈ K ∨ r₀ ≤ s ∧ β u ∈ polarCircle (a s))) :
    Carries β (attach A (radialCone K)) (radialCone (β '' K) ∪ polarDisc r₀ a) := by
  obtain ⟨R, hR⟩ := exists_rayMap (β.prodCongr (Homeomorph.refl _)) fun _ => Iff.rfl
  refine ⟨R, fun u => ?_, fun x => ?_⟩
  · rw [← rayPoint_one, hR, ← rayPoint_one]
    rfl
  obtain ⟨⟨u, s⟩, rfl⟩ := surjective_rayPoint x
  rw [hR, mem_union, rayPoint_mem_radialCone, rayPoint_mem_polarDisc (by linarith)]
  show _ ↔ (β u ∈ β '' K ∨ s = 0 ∧ (β '' K).Nonempty) ∨ r₀ ≤ s ∧ β u ∈ polarCircle (a s)
  rw [β.injective.mem_set_image, image_nonempty]
  have hs0 := s.2.1
  have hs1 := s.2.2
  rcases le_or_gt (1 / 2) (s : ℝ) with hs | hs
  · have h0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
    rw [show rayPoint (u, s) = shellPoint (u, ⟨2 - 2 * s, by linarith, by linarith⟩) from
      Subtype.ext (by show (s : ℝ) • (u : E4) = (1 - (2 - 2 * (s : ℝ)) / 2) • (u : E4); congr 1; ring),
      shellPoint_mem_attach, hA u s hs, ← rayPoint_one, rayPoint_mem_radialCone]
    simp only [one_ne_zero, false_and, or_false, h0]
    tauto
  · rw [show rayPoint (u, s) = halfPoint (rayPoint (u, ⟨2 * s, by linarith, by linarith⟩)) from
      Subtype.ext (by
        show (s : ℝ) • (u : E4) = (1 / 2 : ℝ) • (2 * (s : ℝ)) • (u : E4)
        rw [smul_smul]
        congr 1
        ring), halfPoint_mem_attach, rayPoint_mem_radialCone]
    refine (or_iff_right ?_).trans ((or_congr_right (and_congr_left' ⟨fun h => Subtype.ext ?_,
      fun h => Subtype.ext ?_⟩)).trans (or_iff_left fun h => ?_).symm)
    · rintro ⟨v, h, -⟩
      have h1 := congrArg (fun x : B4 => ‖(x : E4)‖) h
      simp only [← rayPoint_one, norm_rayPoint, Icc.coe_one] at h1
      linarith
    · have h1 : 2 * (s : ℝ) = 0 := congrArg Subtype.val h
      show (s : ℝ) = 0
      linarith
    · show 2 * (s : ℝ) = 0
      rw [h, Icc.coe_zero, mul_zero]
    · linarith [h.1]

/-- The profile of the flat disc. -/
private def flatProfile (s : unitInterval) : ℝ := Real.sqrt ((2 * s - 1) / (2 * s + 1))

private theorem isProfile_flatProfile : IsPolarProfile (1 / 2) flatProfile := by
  have h1 : ∀ s : unitInterval, 0 < 2 * (s : ℝ) + 1 := fun s => by linarith [s.2.1]
  refine ⟨by norm_num, by norm_num, Real.continuous_sqrt.comp
    (Continuous.div (by fun_prop) (by fun_prop) fun s => (h1 s).ne'), fun s =>
    ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 ?_⟩, fun s => ?_⟩
  · rw [div_lt_iff₀ (h1 s)]
    linarith
  · rw [flatProfile, Real.sqrt_eq_zero', div_le_iff₀ (h1 s)]
    constructor <;> intro <;> linarith

private theorem lowerDisc_eq : lowerDisc = polarDisc (1 / 2) flatProfile := by
  ext x
  obtain ⟨⟨u, s⟩, rfl⟩ := surjective_rayPoint x
  have hs := s.2.1
  rw [rayPoint_mem_polarDisc one_half_pos]
  show (s : ℝ) * (u : E4) 3 = -1 / 2 ∧ (s : ℝ) * (u : E4) 2 = 0 ↔ _
  obtain ⟨z, rfl⟩ := onePointHomeomorphSphere.surjective u
  induction z with
  | infty =>
    refine iff_of_false (fun h => ?_) fun ⟨_, y, _, hy⟩ =>
      OnePoint.coe_ne_infty y (onePointHomeomorphSphere.injective hy)
    have h1 : ((onePointHomeomorphSphere OnePoint.infty : S3) : E4) 3 = 1 := by
      rw [onePointHomeomorphSphere_infty]
      simp [spherePole]
    rw [h1] at h
    linarith [h.1]
  | coe y =>
    rw [onePointHomeomorphSphere_coe, polarCircle, stereoInv_injective.mem_set_image,
      stereoInv_apply]
    have hn : 0 < ‖y‖ ^ 2 + 1 := by positivity
    have h1 : 0 < 2 * (s : ℝ) + 1 := by linarith
    show (s : ℝ) * ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) = -1 / 2 ∧
      (s : ℝ) * (2 * y 2 / (‖y‖ ^ 2 + 1)) = 0 ↔ 1 / 2 ≤ (s : ℝ) ∧ ‖y‖ = flatProfile s ∧ y 2 = 0
    have h3 : (s : ℝ) * ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) = -1 / 2 ↔
        ‖y‖ ^ 2 = (2 * s - 1) / (2 * s + 1) := by
      rw [eq_div_iff h1.ne', ← mul_div_assoc, div_eq_iff hn.ne']
      constructor <;> intro h <;> linarith
    rw [h3]
    constructor
    · rintro ⟨h, h'⟩
      have h4 : 0 ≤ 2 * (s : ℝ) - 1 := by
        have := (le_div_iff₀ h1).1 (h ▸ sq_nonneg ‖y‖)
        linarith
      refine ⟨by linarith, ?_, ?_⟩
      · rw [flatProfile, ← h, Real.sqrt_sq (norm_nonneg y)]
      · rcases mul_eq_zero.1 h' with h5 | h5
        · linarith
        · have := (div_eq_zero_iff.1 h5).resolve_right hn.ne'
          linarith
    · rintro ⟨h, h', h2⟩
      refine ⟨?_, by rw [h2]; simp⟩
      rw [h', flatProfile, Real.sq_sqrt (div_nonneg (by linarith) h1.le)]

/-- **Flattening.**  A disc made of circles, beside a cone over a part of the upper half of the
sphere, can be made flat. -/
theorem exists_carries_lowerDisc (ha : IsPolarProfile r₀ a) {K : Set S3}
    (hK : ∀ u ∈ K, 0 < (u : E4) 3) :
    ∃ β : S3 ≃ₜ S3, (∀ u ∈ K, β u = u) ∧
      Carries β (radialCone K ∪ polarDisc r₀ a) (radialCone K ∪ lowerDisc) :=
  lowerDisc_eq ▸ exists_carries_polarDisc ha isProfile_flatProfile hK

end FurtherProofs.HaydenSundberg
