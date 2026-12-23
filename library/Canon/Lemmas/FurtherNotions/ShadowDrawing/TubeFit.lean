/-
New coordinates in a tube with three strands.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Radial
import Canon.Lemmas.Topology.DiscHomeomorph
import Canon.Lemmas.Topology.TubeSurgery

/-!
# New coordinates in a tube

A tube with strands inside a circle around them gets coordinates that are given at its ends, in
which the strands and the solid torus around the circle have the shape that the surgery on such
circles needs.

## Main results

* `FurtherNotions.ShadowDrawing.exists_tube_coordinates`.
-/

noncomputable section

open Metric Set Topology Homeomorph

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- Distances from the axis of a tube, moved inwards near a circle around it.  Here `u` is the width
left for the strands. -/
def inward (u r : ℝ) : ℝ :=
  max (9 / 10 * r) (max (r - min ((2 * u - 1) / 4) ((1 - u) / 12)) (2 * r - 1))

theorem inward_zero {u : ℝ} (h : 1 / 2 ≤ u) (h' : u ≤ 1) : inward u 0 = 0 := by
  have h1 : 0 ≤ min ((2 * u - 1) / 4) ((1 - u) / 12) := le_min (by linarith) (by linarith)
  rw [inward, mul_zero]
  exact max_eq_left (max_le (by linarith) (by norm_num))

theorem inward_one {u : ℝ} (h : 1 / 2 ≤ u) (h' : u ≤ 1) : inward u 1 = 1 := by
  have h1 : 0 ≤ min ((2 * u - 1) / 4) ((1 - u) / 12) := le_min (by linarith) (by linarith)
  refine le_antisymm (max_le (by norm_num) (max_le (by linarith) (by norm_num))) ?_
  exact le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))

theorem strictMono_inward (u : ℝ) : StrictMono (inward u) := fun r s h =>
  max_lt_max (by linarith) (max_lt_max (by linarith) (by linarith))

theorem half_le_inward {u : ℝ} (h : 1 / 2 ≤ u) : 1 / 2 ≤ inward u u := by
  refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
  have := min_le_left ((2 * u - 1) / 4) ((1 - u) / 12)
  linarith

theorem inward_le_one {u : ℝ} (h : 1 / 2 ≤ u) (h' : u ≤ 1) : inward u u ≤ 1 :=
  ((strictMono_inward u).monotone h').trans_eq (inward_one h h')

/-- At the ends of the tube nothing moves. -/
theorem inward_one_left {r : ℝ} (h : 0 ≤ r) (h' : r ≤ 1) : inward 1 r = r := by
  rw [inward, show min ((2 * 1 - 1 : ℝ) / 4) ((1 - 1) / 12) = 0 by norm_num, sub_zero,
    max_eq_left (by linarith : 2 * r - 1 ≤ r)]
  exact max_eq_right (by linarith)

/-- Near the circle all distances change by the same amount. -/
theorem inward_add {u r : ℝ} (h' : u ≤ 4 / 7) (hr : 5 / 8 ≤ r) (hr' : r ≤ 7 / 8) :
    inward u (r + (2 * u - 1) / 4) = r := by
  rw [inward, min_eq_left (by linarith), add_sub_cancel_right,
    max_eq_left (by linarith : 2 * (r + (2 * u - 1) / 4) - 1 ≤ r)]
  exact max_eq_right (by linarith)

/-- Distances from the axis, such that in addition the width `u` becomes at least `n`. -/
def profile (n u r : ℝ) : ℝ :=
  min (inward u r * max 1 (n / inward u u)) (1 - (1 - inward u r) * min 1 (2 * (1 - n)))

variable {n u r : ℝ}

theorem profile_zero (h : 1 / 2 ≤ u) (h' : u ≤ 1) : profile n u 0 = 0 := by
  rw [profile, inward_zero h h', zero_mul, sub_zero, one_mul]
  exact min_eq_left (sub_nonneg.2 (min_le_left _ _))

theorem profile_one (h : 1 / 2 ≤ u) (h' : u ≤ 1) : profile n u 1 = 1 := by
  rw [profile, inward_one h h', one_mul, sub_self, zero_mul, sub_zero]
  exact min_eq_right (le_max_left _ _)

/-- At the ends of the tube nothing moves. -/
theorem profile_one_left (hn : n ≤ 1) (h : 0 ≤ r) (h' : r ≤ 1) : profile n 1 r = r := by
  rw [profile, inward_one_left h h', inward_one_left zero_le_one le_rfl, div_one, max_eq_left hn,
    mul_one]
  refine min_eq_left ?_
  nlinarith [min_le_left 1 (2 * (1 - n))]

theorem strictMono_profile (hn : n < 1) : StrictMono (profile n u) := fun r s h => by
  have h1 := strictMono_inward u h
  have h2 : 0 < min 1 (2 * (1 - n)) := lt_min one_pos (by linarith)
  refine min_lt_min (mul_lt_mul_of_pos_right h1 (zero_lt_one.trans_le (le_max_left _ _))) ?_
  nlinarith

theorem strictMonoOn_profile (hn : n ≤ 1) (h : n < 1 ∨ u = 1) :
    StrictMonoOn (profile n u) (Icc 0 1) := by
  rcases h with h | rfl
  · exact (strictMono_profile h).strictMonoOn _
  · intro r hr s hs hrs
    rwa [profile_one_left hn hr.1 hr.2, profile_one_left hn hs.1 hs.2]

theorem continuous_profile {X : Type*} [TopologicalSpace X] {n u r : X → ℝ} (hn : Continuous n)
    (hu : Continuous u) (hr : Continuous r) (h : ∀ x, 1 / 2 ≤ u x) :
    Continuous fun x => profile (n x) (u x) (r x) := by
  have h1 : ∀ s : X → ℝ, Continuous s → Continuous fun x => inward (u x) (s x) := fun s hs => by
    unfold inward
    fun_prop
  have h2 : ∀ x, inward (u x) (u x) ≠ 0 := fun x =>
    (one_half_pos.trans_le (half_le_inward (h x))).ne'
  exact ((h1 r hr).mul (continuous_const.max (hn.div (h1 u hu) h2))).min (continuous_const.sub
    ((continuous_const.sub (h1 r hr)).mul (by fun_prop)))

theorem le_of_profile_le (hn : n < 1) (h : 1 / 2 ≤ u) (h' : u ≤ 1) (hr : profile n u r ≤ n) :
    r ≤ u := by
  by_contra hu
  refine ((strictMono_profile hn (not_le.1 hu)).trans_le hr).not_ge (le_min ?_ ?_)
  · have h1 : inward u u ≠ 0 := (one_half_pos.trans_le (half_le_inward h)).ne'
    calc n = inward u u * (n / inward u u) := (mul_div_cancel₀ n h1).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith [half_le_inward h])
  · have h1 := inward_le_one h h'
    have h2 := half_le_inward h
    have h3 := min_le_right 1 (2 * (1 - n))
    have h4 : 0 ≤ min 1 (2 * (1 - n)) := le_min zero_le_one (by linarith)
    nlinarith

/-- Near the circle all distances change by the same amount. -/
theorem profile_add (hn : n ≤ 1 / 2) (h : 1 / 2 ≤ u) (h' : u ≤ 4 / 7) (hr : 5 / 8 ≤ r)
    (hr' : r ≤ 7 / 8) : profile n u (r + (2 * u - 1) / 4) = r := by
  have h1 : n / inward u u ≤ 1 := div_le_one_of_le₀ (hn.trans (half_le_inward h))
    (by linarith [half_le_inward h])
  rw [profile, inward_add h' hr hr', max_eq_left h1,
    min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - n)), mul_one, mul_one, sub_sub_cancel, min_self]

theorem half_le_waist (t : I) : 1 / 2 ≤ TubeSurgery.waist t := by
  have h : √((t : ℝ) * (1 - t)) ≤ 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)])
  unfold TubeSurgery.waist
  linarith

/-- The radial homeomorphism that makes room for a circle and gives its solid torus the right
shape. -/
theorem exists_squeeze {n : I → ℝ} (hn : Continuous n) (hn1 : ∀ t, n t ≤ 1)
    (hlt : ∀ t, n t < 1 ∨ t = 0 ∨ t = 1)
    (hm : ∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 → n t ≤ 1 / 2) :
    ∃ R : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1),
      (∀ t, Function.Bijective fun z => R (z, t)) ∧ (∀ z t, t = 0 ∨ t = 1 → R (z, t) = z) ∧
        (∀ (w : Circle) (ζ : closedBall (0 : ℂ) 1),
          (R (TubeSurgery.around w ⟨(ζ : ℂ) / 2, TubeSurgery.half_mem ζ⟩) : ℂ) =
            (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w) ∧
        ∀ z t, ‖(R (z, t) : ℂ)‖ ≤ n t → ‖(z : ℂ)‖ ≤ TubeSurgery.waist t := by
  have huc : Continuous fun t : I => TubeSurgery.waist t := by
    unfold TubeSurgery.waist
    fun_prop
  have hρ : Continuous fun x : ℝ × I => profile (n x.2) (TubeSurgery.waist x.2) x.1 :=
    continuous_profile (n := fun x : ℝ × I => n x.2) (u := fun x => TubeSurgery.waist x.2)
      (r := fun x => x.1) (hn.comp continuous_snd) (huc.comp continuous_snd) continuous_fst
      fun x => half_le_waist x.2
  have hρ' : ∀ t : I, StrictMonoOn (fun r => profile (n t) (TubeSurgery.waist t) r) (Icc 0 1) :=
    fun t => strictMonoOn_profile (hn1 t) ((hlt t).imp_right TubeSurgery.waist_eq_one.2)
  obtain ⟨R, hR, hRn, hRr⟩ := exists_radial hρ
    (fun t => profile_zero (half_le_waist t) (TubeSurgery.waist_le t))
    (fun t => profile_one (half_le_waist t) (TubeSurgery.waist_le t)) hρ'
  refine ⟨R, hR, fun z t h => Subtype.ext ?_, fun w ζ => ?_, fun z t h => ?_⟩
  · have h1 : (z : ℂ) = ‖(z : ℂ)‖ * Jordan.dir z := by
      by_cases hz : (z : ℂ) = 0
      · rw [hz, norm_zero, Complex.ofReal_zero, zero_mul]
      · exact (Jordan.norm_mul_dir hz).symm
    rw [hRr z _ _ t (norm_nonneg _) h1, TubeSurgery.waist_eq_one.2 h,
      profile_one_left (hn1 t) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2), ← h1]
  · have hζ := mem_closedBall_zero_iff.1 (TubeSurgery.half_mem ζ)
    have him : |(ζ : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 ζ.2)
    have him' : ((ζ : ℂ) / 2).im = (ζ : ℂ).im / 2 := Complex.div_ofNat_im _ _
    have hre : ((ζ : ℂ) / 2).re = (ζ : ℂ).re / 2 := Complex.div_ofNat_re _ _
    have hr := abs_le.1 ((Complex.abs_re_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
    have hw := TubeSurgery.waist_place ((ζ : ℂ) / 2)
    have h1 : TubeSurgery.waist (TubeSurgery.place ((ζ : ℂ) / 2)) ≤ 4 / 7 := by
      have h2 : 6 / 7 ≤ √(1 - ((ζ : ℂ) / 2).im ^ 2) := Real.le_sqrt_of_sq_le (by
        rw [him']
        nlinarith [sq_abs (ζ : ℂ).im, abs_nonneg (ζ : ℂ).im])
      linarith
    refine (hRr _ (TubeSurgery.radius ((ζ : ℂ) / 2)) w _
      (by linarith [TubeSurgery.half_le_radius hζ]) rfl).trans ?_
    congr 2
    have h2 : TubeSurgery.radius ((ζ : ℂ) / 2) = 3 / 4 + (ζ : ℂ).re / 8 +
        (2 * TubeSurgery.waist (TubeSurgery.place ((ζ : ℂ) / 2)) - 1) / 4 := by
      rw [hw, TubeSurgery.radius, hre]
      ring
    have h3 : (TubeSurgery.place ((ζ : ℂ) / 2) : ℝ) = 1 / 2 + (ζ : ℂ).im / 4 := by
      rw [TubeSurgery.place, him']
      ring
    have him := abs_le.1 him
    rw [h2]
    exact profile_add (hm _ (by linarith) (by linarith)) (half_le_waist ⟨_, _⟩) h1 (by linarith)
      (by linarith)
  · rcases hlt t with h1 | h1
    · exact le_of_profile_le h1 (half_le_waist t) (TubeSurgery.waist_le t) (hRn z t ▸ h)
    · rw [TubeSurgery.waist_eq_one.2 h1]
      exact mem_closedBall_zero_iff.1 z.2

/-- A strand, seen before a homeomorphism of the tube that keeps the places along it. -/
theorem exists_strand {Ψ : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1)}
    (hΨ : ∀ t, Function.Bijective fun z => Ψ (z, t)) (s : C(I, closedBall (0 : ℂ) 1)) :
    ∃ b : C(I, closedBall (0 : ℂ) 1), ∀ t, Ψ (b t, t) = s t := by
  let f : closedBall (0 : ℂ) 1 × I → closedBall (0 : ℂ) 1 × I := fun x => (Ψ x, x.2)
  have hf : Function.Bijective f := by
    refine ⟨fun ⟨z, t⟩ ⟨z', t'⟩ h => ?_, fun ⟨z, t⟩ => ?_⟩
    · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      rw [(hΨ t).1 h1]
    · obtain ⟨y, hy⟩ := (hΨ t).2 z
      exact ⟨(y, t), Prod.ext hy rfl⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := .ofBijective f hf)
    (Ψ.continuous.prodMk continuous_snd)
  refine ⟨⟨fun t => (e.symm (s t, t)).1, by fun_prop⟩, fun t => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj (e.apply_symm_apply (s t, t))
  exact (congrArg (fun t' => Ψ ((e.symm (s t, t)).1, t')) h2.symm).trans h1

/-- **New coordinates in a tube** with three strands. -/
theorem exists_tube_coordinates {φ₀ φ₁ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (h₀ : φ₀.IsotopicB (.refl _)) (h₁ : φ₁.IsotopicB (.refl _))
    {s : Fin 3 → C(I, closedBall (0 : ℂ) 1)}
    (hs : ∀ k t, ‖(s k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|) :
    ∃ (Ψ : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1))
      (b : Fin 3 → C(I, closedBall (0 : ℂ) 1)), (∀ t, Function.Bijective fun z => Ψ (z, t)) ∧
        (∀ z, Ψ (z, 0) = φ₀ z) ∧ (∀ z, Ψ (z, 1) = φ₁ z) ∧
        (∀ (w : Circle) (ζ : closedBall (0 : ℂ) 1),
          (Ψ (TubeSurgery.around w ⟨(ζ : ℂ) / 2, TubeSurgery.half_mem ζ⟩) : ℂ) =
            (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w) ∧
        ∀ k t, Ψ (b k t, t) = s k t ∧ ‖(b k t : ℂ)‖ ≤ TubeSurgery.waist t := by
  obtain ⟨F₀, hF₀, hF₀', hF₀h⟩ := isotopic_iff.1 h₀
  obtain ⟨F₁, hF₁, hF₁', hF₁h⟩ := isotopic_iff.1 h₁
  -- isotopies near the ends of the tube
  let Φ : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1) :=
    ⟨fun x => F₀ (projIcc 0 1 zero_le_one (4 * (x.2 : ℝ)),
      F₁ (projIcc 0 1 zero_le_one (4 * (1 - (x.2 : ℝ))), x.1)), by fun_prop⟩
  have hΦ : ∀ t, IsHomeomorph fun z => Φ (z, t) := fun t =>
    (hF₀h (projIcc 0 1 zero_le_one (4 * (t : ℝ)))).comp
      (hF₁h (projIcc 0 1 zero_le_one (4 * (1 - (t : ℝ)))))
  have hΦm : ∀ z (t : I), 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 → Φ (z, t) = z := by
    intro z t h h'
    simp only [Φ, ContinuousMap.coe_mk]
    rw [projIcc_of_right_le _ (by linarith), projIcc_of_right_le _ (by linarith)]
    exact (hF₀' _).trans (hF₁' _)
  have hΦ0 : ∀ z, Φ (z, 0) = φ₀ z := fun z => by
    simp only [Φ, ContinuousMap.coe_mk]
    rw [projIcc_of_le_left _ (by norm_num), projIcc_of_right_le _ (by norm_num)]
    exact (hF₀ _).trans (congrArg φ₀ (hF₁' _))
  have hΦ1 : ∀ z, Φ (z, 1) = φ₁ z := fun z => by
    simp only [Φ, ContinuousMap.coe_mk]
    rw [projIcc_of_right_le _ (by norm_num), projIcc_of_le_left _ (by norm_num)]
    exact (hF₀' _).trans (hF₁ _)
  -- the strands before them, and the room that they need
  choose a ha using fun k => exists_strand (fun t => (hΦ t).bijective) (s k)
  let n : I → ℝ := fun t => max (1 / 2) (max ‖(a 0 t : ℂ)‖ (max ‖(a 1 t : ℂ)‖ ‖(a 2 t : ℂ)‖))
  have hn : Continuous n := by fun_prop
  have han : ∀ k t, ‖(a k t : ℂ)‖ ≤ n t := fun k t => by
    fin_cases k
    exacts [(le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)]
  have hn' : ∀ {t x}, 1 / 2 ≤ x → (∀ k, ‖(a k t : ℂ)‖ ≤ x) → n t ≤ x := fun h h' =>
    max_le h (max_le (h' 0) (max_le (h' 1) (h' 2)))
  have hn1 : ∀ t, n t ≤ 1 := fun t => hn' (by norm_num) fun k => mem_closedBall_zero_iff.1 (a k t).2
  have hlt : ∀ t, n t < 1 ∨ t = 0 ∨ t = 1 := fun t => by
    by_contra! ⟨h, h0, h1⟩
    have h0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    have h2 : max (1 / 2) |2 * (t : ℝ) - 1| < 1 :=
      max_lt (by norm_num) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h3 : ∀ k, ‖(a k t : ℂ)‖ < 1 := fun k =>
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 (a k t).2) fun h => by
        have h4 : ‖(Φ (a k t, t) : ℂ)‖ = 1 :=
          norm_apply_closedBall_eq_one ((hΦ t).homeomorph _) (a k t) h
        exact ((hs k t).trans_lt h2).ne (ha k t ▸ h4)
    exact h.not_gt (max_lt (by norm_num) (max_lt (h3 0) (max_lt (h3 1) (h3 2))))
  have hm : ∀ t : I, 1 / 4 ≤ (t : ℝ) → (t : ℝ) ≤ 3 / 4 → n t ≤ 1 / 2 := fun t h h' =>
    hn' le_rfl fun k => by
      rw [← hΦm (a k t) t h h', ha]
      exact (hs k t).trans (max_le le_rfl (abs_le.2 ⟨by linarith, by linarith⟩))
  obtain ⟨R, hR, hRe, hRc, hRn⟩ := exists_squeeze hn hn1 hlt hm
  let Ψ : C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1) :=
    Φ.comp ⟨fun x => (R x, x.2), by fun_prop⟩
  have hΨ : ∀ t, Function.Bijective fun z => Ψ (z, t) := fun t => (hΦ t).bijective.comp (hR t)
  choose b hb using fun k => exists_strand hΨ (s k)
  refine ⟨Ψ, b, hΨ, fun z => ?_, fun z => ?_, fun w ζ => ?_, fun k t => ⟨hb k t, hRn _ t ?_⟩⟩
  · exact (congrArg (fun z => Φ (z, 0)) (hRe z 0 (.inl rfl))).trans (hΦ0 z)
  · exact (congrArg (fun z => Φ (z, 1)) (hRe z 1 (.inr rfl))).trans (hΦ1 z)
  · have him := abs_le.1 ((Complex.abs_im_le_norm (ζ : ℂ)).trans (mem_closedBall_zero_iff.1 ζ.2))
    have h3 : TubeSurgery.place ((ζ : ℂ) / 2) = 1 / 2 + (ζ : ℂ).im / 4 := by
      rw [TubeSurgery.place, Complex.div_ofNat_im]
      ring
    exact (congrArg Subtype.val (hΦm _ _ (by change _ ≤ TubeSurgery.place _; linarith)
      (by change TubeSurgery.place _ ≤ _; linarith))).trans (hRc w ζ)
  · rw [(hΦ t).injective ((hb k t).trans (ha k t).symm)]
    exact han k t

end FurtherNotions.ShadowDrawing
