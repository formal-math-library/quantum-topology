/-
The taut foliation of the product of the pair of pants and the circle for an action on the line.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsSymmetry
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsTaut
import Canon.Lemmas.FurtherProofs.GraphManifold.StripFunctions
import Canon.Lemmas.FurtherProofs.GraphManifold.TorusMaps

/-!
# The foliation of the pair of pants times the circle for an action on the line

The group of the pair of pants times the circle acts on the line so that the fibre moves a point.
Two of the three boundary circles act in the same direction, up to powers of the fibre, so there are
functions for the strips to them that increase in one common direction.  They give a taut foliation
whose holonomy on the boundary tori is the given action.

## Main results

* `GraphManifold.exists_isPantsFamily`: the functions on the boundary tori.
* `GraphManifold.exists_isTautFoliation_pants`: the foliation.
-/

open Topology Set Real Manifold3

noncomputable section

namespace FurtherProofs.GraphManifold

/-! ### Angles -/

theorem re_exp (s : ℝ) : (Circle.exp s : ℂ).re = cos s := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Every point of the circle has an angle of at most half a turn. -/
theorem exists_turns_eq (u : Circle) : ∃ s : ℝ, Circle.exp (2 * π * s) = u ∧ |s| ≤ 1 / 2 := by
  refine ⟨Complex.arg u / (2 * π), ?_, ?_⟩
  · rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]
  · rw [abs_div, abs_of_pos two_pi_pos, div_le_iff₀ two_pi_pos]
    linarith [Complex.abs_arg_le_pi u]

/-- The points of the circle in the left half. -/
theorem exists_turns_eq_of_re_neg {u : Circle} (hu : (u : ℂ).re < 0) :
    ∃ s : ℝ, Circle.exp (2 * π * s) = u ∧ 1 / 4 < s ∧ s < 3 / 4 := by
  obtain ⟨s, rfl, hs⟩ := exists_turns_eq u
  rw [re_exp] at hu
  have h1 : 1 / 4 < |s| := by
    by_contra! h
    rw [abs_le] at h
    exact not_lt.2 (cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [pi_pos])
      (by nlinarith [pi_pos])) hu
  rw [abs_le] at hs
  rcases lt_abs.1 h1 with h2 | h2
  · exact ⟨s, rfl, h2, by linarith⟩
  · exact ⟨s + 1, Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩, by linarith, by linarith⟩

/-- The cosine of an angle of at most an eighth of a turn. -/
theorem half_le_cos {s : ℝ} (hs : |s| ≤ 1 / 8) :
    1 / 2 ≤ cos (2 * π * s) ∧ 1 / 2 ≤ cos (2 * π * s) ^ 2 := by
  have h1 : cos (π / 4) ≤ cos (2 * π * s) := by
    rw [← cos_abs (2 * π * s), abs_mul, abs_of_pos two_pi_pos]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
      (by nlinarith [pi_pos])
  rw [cos_pi_div_four] at h1
  have h2 : (0 : ℝ) ≤ √2 := sqrt_nonneg 2
  have h3 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

/-- The points of the circle that are not close to `-1`. -/
theorem exists_turns_eq_of_flat {u : Circle}
    (hu : 0 ≤ (u : ℂ).re ∨ |(u : ℂ).re| < |(u : ℂ).im|) :
    ∃ s : ℝ, Circle.exp (2 * π * s) = u ∧ |s| < 3 / 8 := by
  obtain ⟨s, hsu, hs⟩ := exists_turns_eq u
  refine ⟨s, hsu, ?_⟩
  by_contra! h
  obtain ⟨t, ht, hst⟩ : ∃ t : ℝ, |t| ≤ 1 / 8 ∧ cos (2 * π * s) = -cos (2 * π * t) := by
    rcases le_abs.1 h with h1 | h1
    · refine ⟨s - 1 / 2, abs_le.2 ⟨by linarith, by linarith [(abs_le.1 hs).2]⟩, ?_⟩
      rw [show 2 * π * (s - 1 / 2) = 2 * π * s - π by ring, cos_sub_pi, neg_neg]
    · refine ⟨s + 1 / 2, abs_le.2 ⟨by linarith [(abs_le.1 hs).1], by linarith⟩, ?_⟩
      rw [show 2 * π * (s + 1 / 2) = 2 * π * s + π by ring, cos_add_pi, neg_neg]
  obtain ⟨h2, h3⟩ := half_le_cos ht
  have h4 : (u : ℂ).re = -cos (2 * π * t) := by rw [← hsu, re_exp, hst]
  have h5 := circle_re_sq_add_im_sq u
  refine hu.elim (fun h6 => by linarith) fun h6 => ?_
  have h7 := sq_lt_sq.2 h6
  rw [h4] at h5 h7
  linarith [neg_sq (cos (2 * π * t))]

/-- The points of the circle that are close to neither `1` nor `-1`. -/
theorem exists_turns_eq_of_lt {u : Circle} (hu : |(u : ℂ).re| < |(u : ℂ).im|) :
    ∃ s : ℝ, Circle.exp (2 * π * s) = u ∧ 1 / 8 < |s| ∧ |s| < 3 / 8 := by
  obtain ⟨s, hsu, hs⟩ := exists_turns_eq_of_flat (Or.inr hu)
  refine ⟨s, hsu, ?_, hs⟩
  by_contra! h
  have h2 := (half_le_cos h).2
  have h4 : (u : ℂ).re = cos (2 * π * s) := by rw [← hsu, re_exp]
  have h5 := circle_re_sq_add_im_sq u
  have h7 := sq_lt_sq.2 hu
  rw [h4] at h5 h7
  linarith

/-! ### The functions -/

/-- Functions of two angles give torus functions. -/
theorem isTorusFunction_of_join {ρ : Lattice →* (ℝ ≃o ℝ)} {F : ℝ × ℝ → ℝ} {g σ : ℝ ≃o ℝ}
    {δ K : ℤ} (hF : Continuous F)
    (h1 : ∀ s t, F (s, t + 1) = g (F (s, t))) (h2 : ∀ s t, F (s + 1, t) = σ (F (s, t)))
    (h3 : ∀ s t, StrictMono fun r : ℝ => F (s + r * δ, t + r * K)) {ε μ : ℤ} (hε : ε ^ 2 = 1)
    (hμ : μ ^ 2 = 1) (h4 : ρ (.ofAdd ![1, 0]) = σ ^ μ) (h5 : ρ (.ofAdd ![0, 1]) = g ^ ε) :
    IsTorusFunction ρ ![μ * δ, ε * K] fun z => F (μ * z 0, ε * z 1) where
  continuous := by fun_prop
  map_add z n := by
    have h6 : (Multiplicative.ofAdd n : Lattice) = .ofAdd ![1, 0] ^ n 0 * .ofAdd ![0, 1] ^ n 1 := by
      rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      congr 1
      ext i
      fin_cases i <;> simp
    have h7 : ∀ t, F (μ * z 0 + (μ * n 0 : ℤ), t) = (σ ^ (μ * n 0)) (F (μ * z 0, t)) := fun t =>
      apply_add_int (φ := fun s => F (s, t)) (fun s => h2 s t) _ _
    have h8 : F (μ * z 0, ε * z 1 + (ε * n 1 : ℤ)) = (g ^ (ε * n 1)) (F (μ * z 0, ε * z 1)) :=
      apply_add_int (φ := fun t => F (μ * z 0, t)) (fun t => h1 _ t) _ _
    rw [h6, map_mul, map_zpow, map_zpow, h4, h5, ← zpow_mul, ← zpow_mul, RelIso.mul_apply, ← h8,
      ← h7]
    push_cast
    simp only [Pi.add_apply, mul_add]
  strictMono z := by
    have hε' : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
    have hμ' : (μ : ℝ) ^ 2 = 1 := by exact_mod_cast hμ
    convert h3 (μ * z 0) (ε * z 1) using 4 with r
    · simp
      linear_combination r * δ * hμ'
    · simp
      linear_combination r * K * hε'

/-- The strip without holonomy. -/
theorem isStrip_one {g : ℝ ≃o ℝ} {Λ : ℝ → ℝ} (h0 : Continuous Λ) (h1 : StrictMono Λ)
    (h2 : ∀ t, Λ (t + 1) = g (Λ t)) (δ : ℤ) {K : ℤ} (hK : 0 < K) :
    IsStrip g 1 Λ δ K fun q => Λ q.2 where
  continuous := by fun_prop
  map_add_one _ t := h2 t
  eq_left _ _ _ := rfl
  eq_right _ _ _ := rfl
  strictMono _ t := h1.comp fun a b hab => by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    nlinarith

/-- What commutes with an element or with its inverse commutes with the element. -/
theorem commute_of_zpow {G : Type*} [Group G] {a g : G} {ε : ℤ} (hε : ε ^ 2 = 1)
    (h : Commute a (g ^ ε)) : Commute a g := by
  have h1 := h.zpow_right ε
  rwa [← zpow_mul, ← sq, hε, zpow_one] at h1

/-- **The functions on the boundary tori**, where the circles `0` and `2` have functions on strips
that increase in one direction. -/
theorem exists_isPantsFamily {ρ : Fin 3 → Lattice →* (ℝ ≃o ℝ)} {g : ℝ ≃o ℝ} {ε δ K : ℤ}
    (hε : ε ^ 2 = 1) (hδ : δ = 1 ∨ δ = -1) (hK : 0 < K) (hρ : ∀ i, ρ i (.ofAdd ![0, 1]) = g ^ ε)
    (hρ' : ρ 1 (.ofAdd ![1, 0]) = (ρ 2 (.ofAdd ![1, 0]) * ρ 0 (.ofAdd ![1, 0]))⁻¹) {Λ : ℝ → ℝ}
    (hΛ : Continuous Λ) (hΛ' : StrictMono Λ) (hΛg : ∀ t, Λ (t + 1) = g (Λ t)) {G₀ G₂ : ℝ × ℝ → ℝ}
    (h₀ : IsStrip g (ρ 0 (.ofAdd ![1, 0])) Λ δ K G₀)
    (h₂ : IsStrip g (ρ 2 (.ofAdd ![1, 0])) Λ δ K G₂) :
    ∃ (f : (Fin 2 → ℝ) → ℝ) (ρ₀ : Lattice →* (ℝ ≃o ℝ)) (v₀ : Fin 2 → ℤ)
      (φ : Fin 3 → (Fin 2 → ℝ) → ℝ) (v : Fin 3 → Fin 2 → ℤ), IsTorusFunction ρ₀ v₀ f ∧
        IsPantsFamily ε f φ ∧ ∀ i, IsTorusFunction (ρ i) (v i) (φ i) ∧ Λ 0 ∈ range (φ i) := by
  have hcomm : ∀ i, Commute (ρ i (.ofAdd ![1, 0])) g := fun i =>
    commute_of_zpow hε (hρ i ▸ (Commute.all _ _).map _)
  obtain ⟨F₀, c₀, a₀, b₀, m₀, l₀, r₀⟩ :=
    (isStrip_one hΛ hΛ' hΛg δ hK).exists_join (Commute.one_left g) (hcomm 0) h₀ hδ
  obtain ⟨F₂, c₂, a₂, b₂, m₂, l₂, r₂⟩ :=
    (isStrip_one hΛ hΛ' hΛg δ hK).exists_join (Commute.one_left g) (hcomm 2) h₂ hδ
  obtain ⟨F₁, c₁, a₁, b₁, m₁, l₁, r₁⟩ := h₂.exists_join (hcomm 2) (hcomm 0) h₀ hδ
  simp only [RelIso.one_apply] at b₀ r₀ b₂ r₂
  let f : (Fin 2 → ℝ) → ℝ := fun z => F₁ (z 0, ε * z 1)
  let f₀ : (Fin 2 → ℝ) → ℝ := fun z => F₀ (z 0, ε * z 1)
  let f₂ : (Fin 2 → ℝ) → ℝ := fun z => F₂ (z 0, ε * z 1)
  let f₁ : (Fin 2 → ℝ) → ℝ := fun z => F₁ (-z 0, ε * z 1)
  have t₀ : IsTorusFunction (ρ 0) ![δ, ε * K] f₀ := by
    simpa using isTorusFunction_of_join (ρ := ρ 0) c₀ a₀ b₀ m₀ hε (one_pow 2) (zpow_one _).symm
      (hρ 0)
  have t₂ : IsTorusFunction (ρ 2) ![δ, ε * K] f₂ := by
    simpa using isTorusFunction_of_join (ρ := ρ 2) c₂ a₂ b₂ m₂ hε (one_pow 2) (zpow_one _).symm
      (hρ 2)
  have t₁ : IsTorusFunction (ρ 1) ![-δ, ε * K] f₁ := by
    simpa using isTorusFunction_of_join (ρ := ρ 1)
      (σ := ρ 2 (.ofAdd ![1, 0]) * ρ 0 (.ofAdd ![1, 0])) c₁ a₁ b₁ m₁ hε (μ := -1) (by norm_num)
      (by rw [hρ', zpow_neg_one]) (hρ 1)
  have hr : fibreGluing.hom (.ofAdd ![1, 0]) = (.ofAdd ![1, 0])⁻¹ ∧
      fibreGluing.hom (.ofAdd ![0, 1]) = .ofAdd ![0, 1] := by
    constructor <;> refine congrArg Multiplicative.ofAdd (funext fun i => ?_) <;> fin_cases i <;>
      simp [fibreGluing, Matrix.mulVec, dotProduct]
  have t : IsTorusFunction ((ρ 1).comp fibreGluing.hom) ![δ, ε * K] f := by
    simpa using isTorusFunction_of_join (ρ := (ρ 1).comp fibreGluing.hom)
      (σ := ρ 2 (.ofAdd ![1, 0]) * ρ 0 (.ofAdd ![1, 0])) c₁ a₁ b₁ m₁ hε (one_pow 2) (by
        rw [MonoidHom.comp_apply, hr.1, map_inv, hρ', inv_inv, zpow_one]) (by
        rw [MonoidHom.comp_apply, hr.2, hρ])
  have hu : ∀ (φ : (Fin 2 → ℝ) → ℝ) (u : ℝ → ℝ) (z : Fin 2 → ℝ), StrictMono u →
      (∀ᶠ w in 𝓝 z, φ w = u (ε * w 1)) → SameOrder z φ fun w => ε * w 1 := fun φ u z hu h =>
    (SameOrder.of_eventuallyEq h).trans (.of_strictMono hu z _)
  have hI : ∀ {a b : ℝ} {z : Fin 2 → ℝ}, a < z 0 → z 0 < b → ∀ᶠ w in 𝓝 z, w 0 ∈ Ioo a b :=
    fun ha hb => (continuous_apply 0).continuousAt.eventually (Ioo_mem_nhds ha hb)
  have hz : ∀ {x : Circle × Circle} {s : ℝ}, Circle.exp (2 * π * s) = x.1 →
      ∃ z : Fin 2 → ℝ, torusOfAngles z = x ∧ z 0 = s := fun {x s} hs =>
    ⟨![s, angleNear 1 x.2], Prod.ext hs (exp_angleNear 1 x.2), rfl⟩
  refine ⟨f, _, _, ![f₀, f₁, f₂], ![![δ, ε * K], ![-δ, ε * K], ![δ, ε * K]], t,
    ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun x hx => ?_, fun i hi x hx => ?_⟩,
    fun i => ?_⟩
  · obtain ⟨s, hs, hs1, hs2⟩ := exists_turns_eq_of_lt hx
    obtain ⟨z, rfl, rfl⟩ := hz hs
    refine t.sameOrder_angleNear ?_
    rw [abs_lt] at hs2
    rcases lt_abs.1 hs1 with h | h
    · refine hu _ _ z ((ρ 2 (.ofAdd ![1, 0])).strictMono.comp hΛ') ?_
      filter_upwards [hI h hs2.2] with w hw
      exact (l₁ _ ⟨by linarith [hw.1], hw.2.le⟩ _).trans (h₂.eq_right _ hw.1.le _)
    · refine hu _ _ z hΛ' ?_
      filter_upwards [hI hs2.1 (show z 0 < -1 / 8 by linarith)] with w hw
      exact (l₁ _ ⟨by linarith [hw.1], by linarith [hw.2]⟩ _).trans (h₂.eq_left _ hw.2.le _)
  · obtain ⟨s, hs, hs1, hs2⟩ := exists_turns_eq_of_re_neg hx
    obtain ⟨z, rfl, rfl⟩ := hz hs
    refine t₀.sameOrder_torusHeights t (κ := id) continuous_id (k := id) (fun _ => rfl) ?_
    refine .symm (.trans (.of_eventuallyEq ?_) (.of_strictMono (ρ 2 (.ofAdd ![1, 0])).strictMono z
      f₀))
    filter_upwards [hI hs1 hs2] with w hw
    have h1 : w 0 ∈ Icc (1 / 8 : ℝ) (7 / 8) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact (r₁ _ h1 _).trans (congrArg _ (r₀ _ h1 _).symm)
  · obtain ⟨z, rfl⟩ := surjective_torusOfAngles x
    refine t₁.sameOrder_torusHeights t (κ := fun w => ![-w 0, w 1]) (by fun_prop)
      (k := Prod.map Inv.inv id) (fun w => Prod.ext ?_ rfl) (.refl z f₁)
    simp [torusOfAngles]
  · obtain ⟨s, hs, hs1, hs2⟩ := exists_turns_eq_of_re_neg hx
    obtain ⟨z, rfl, rfl⟩ := hz hs
    refine t₂.sameOrder_torusHeights t (κ := fun w => ![w 0 - 1 / 2, w 1]) (by fun_prop)
      (k := Prod.map Neg.neg id) (fun w => Prod.ext ?_ rfl) (.of_eventuallyEq ?_)
    · change -Circle.exp (2 * π * w 0) = Circle.exp (2 * π * (w 0 - 1 / 2))
      rw [show 2 * π * (w 0 - 1 / 2) = 2 * π * w 0 - π by ring]
      refine Circle.ext ?_
      rw [Circle.coe_neg, Circle.coe_exp, Circle.coe_exp, Complex.ofReal_sub, sub_mul,
        Complex.exp_sub_pi_mul_I]
    · filter_upwards [hI hs1 hs2] with w hw
      exact (r₂ _ ⟨by linarith [hw.1], by linarith [hw.2]⟩ _).trans
        (l₁ _ ⟨by linarith [hw.1], by linarith [hw.2]⟩ _).symm
  · obtain ⟨s, hs, hs1⟩ := exists_turns_eq_of_flat hx
    obtain ⟨z, rfl, rfl⟩ := hz hs
    rw [abs_lt] at hs1
    have h1 : ∀ᶠ w in 𝓝 z, w 0 ∈ Icc (-3 / 8 : ℝ) (3 / 8) := by
      filter_upwards [hI hs1.1 hs1.2] with w hw
      exact ⟨by linarith [hw.1], hw.2.le⟩
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · refine t₀.sameOrder_angleNear (hu _ _ z hΛ' ?_)
      filter_upwards [h1] with w hw using l₀ _ hw _
    · exact absurd rfl hi
    · refine t₂.sameOrder_angleNear (hu _ _ z hΛ' ?_)
      filter_upwards [h1] with w hw using l₂ _ hw _
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact ⟨t₀, 0, by simpa [f₀] using l₀ 0 ⟨by norm_num, by norm_num⟩ 0⟩
    · refine ⟨t₁, ![1 / 4, 0], ?_⟩
      change F₁ (-(1 / 4), ε * 0) = Λ 0
      rw [mul_zero, l₁ _ ⟨by norm_num, by norm_num⟩, h₂.eq_left _ (by norm_num)]
    · exact ⟨t₂, 0, by simpa [f₂] using l₂ 0 ⟨by norm_num, by norm_num⟩ 0⟩

/-- **The pair of pants times the circle.**  If its group acts on the line so that the fibre moves
the point `x`, it has a taut foliation whose holonomy on the boundary tori is this action. -/
theorem exists_isTautFoliation_pants (p : PantsGroup →* (ℝ ≃o ℝ)) {x : ℝ}
    (hx : p (1, .ofAdd 1) x ≠ x) :
    ∃ (H : holedAnnulus 1 × Circle → holedAnnulus 1 × Circle → ℝ) (v : Fin 3 → Fin 2 → ℤ)
      (f : Fin 3 → (Fin 2 → ℝ) → ℝ), IsTautFoliation H (⋃ i, range (pantsTorus i)) ∧
        ∀ i, IsTorusFunction (p.comp (peripheral i)) (v i) (f i) ∧ x ∈ range (f i) ∧
          IsProductNear H (pantsTorus i) (torusHeights (f i))
            (⋃ k ∈ ({i} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
  obtain ⟨g, ε, hε, hg, hxg⟩ : ∃ (g : ℝ ≃o ℝ) (ε : ℤ), ε ^ 2 = 1 ∧ p (1, .ofAdd 1) = g ^ ε ∧
      x < g x := by
    rcases hx.lt_or_gt with h | h
    · refine ⟨(p (1, .ofAdd 1))⁻¹, -1, by norm_num, by simp, ?_⟩
      have := (p (1, .ofAdd 1))⁻¹.strictMono h
      rwa [RelIso.inv_apply_self] at this
    · exact ⟨p (1, .ofAdd 1), 1, by norm_num, (zpow_one _).symm, h⟩
  obtain ⟨Λ, hΛ, hΛ', rfl, hΛg, hstrip⟩ := exists_isStrip hxg
  have hρ : ∀ i, p.comp (peripheral i) (.ofAdd ![0, 1]) = g ^ ε := fun i => by
    rw [← hg]
    simp [peripheral]
  have hρ' : ∀ i, p.comp (peripheral i) (.ofAdd ![1, 0]) = p (boundaryWord i, 1) := fun i => by
    simp [peripheral]
  have hcomm : ∀ i, Commute (p.comp (peripheral i) (.ofAdd ![1, 0])) g := fun i =>
    commute_of_zpow hε (hρ i ▸ (Commute.all _ _).map _)
  choose δ hδ N hN using fun i => hstrip _ (hcomm i)
  obtain ⟨τ, hτ, hτδ⟩ : ∃ τ : Equiv.Perm (Fin 3),
      boundaryWord (τ 1) = (boundaryWord (τ 2) * boundaryWord (τ 0))⁻¹ ∧ δ (τ 0) = δ (τ 2) := by
    by_cases h1 : δ 0 = δ 2
    · exact ⟨1, by simp [boundaryWord], h1⟩
    by_cases h2 : δ 1 = δ 0
    · exact ⟨finRotate 3, by simp [boundaryWord], h2⟩
    · refine ⟨(finRotate 3)⁻¹, by simp [boundaryWord], ?_⟩
      change δ 2 = δ 1
      have h3 := hδ 0
      have h4 := hδ 1
      have h5 := hδ 2
      omega
  set n := max (max (N (τ 0)) (N (τ 2))) 1 with hn
  obtain ⟨G₀, hG₀⟩ := hN (τ 0) n (by omega)
  obtain ⟨G₂, hG₂⟩ := hN (τ 2) n (by omega)
  rw [← hτδ] at hG₂
  obtain ⟨f, ρ₀, v₀, φ, v, hf, hfam, hφ⟩ := exists_isPantsFamily
    (ρ := fun i => p.comp (peripheral (τ i))) hε (hδ (τ 0)) (by omega) (fun i => hρ _)
    (by rw [hρ', hρ', hρ', hτ, ← map_mul, ← map_inv]; simp) hΛ hΛ' hΛg hG₀ hG₂
  obtain ⟨e, he⟩ := exists_pants_perm τ
  let e' : holedAnnulus 1 × Circle ≃ₜ holedAnnulus 1 × Circle := e.prodCongr (.refl Circle)
  have he' : ∀ i, e' ∘ pantsTorus i = pantsTorus (τ i) := fun i =>
    funext fun y => Prod.ext (he i y.1) rfl
  have hε' : (ε : ℝ) ^ 2 = 1 := by exact_mod_cast hε
  have himage : ∀ S : Set (Fin 3), e' '' ⋃ i ∈ S, range (pantsTorus i) =
      ⋃ i ∈ τ '' S, range (pantsTorus i) := fun S => by
    rw [image_iUnion₂, biUnion_image]
    simp only [← range_comp, he']
  let H₀ : holedAnnulus 1 × Circle → holedAnnulus 1 × Circle → ℝ := fun x y =>
    pantsHeights ε f (x.1, x.2) (y.1, y.2)
  refine ⟨fun x y => H₀ (e'.symm x) (e'.symm y), fun i => v (τ.symm i), fun i => φ (τ.symm i), ?_,
    fun i => ?_⟩
  · have h1 := (hfam.isTautFoliation hε' hf (hφ 1).1).homeomorph e'
    rw [← biUnion_univ, himage, image_univ_of_surjective τ.surjective, biUnion_univ] at h1
    exact h1
  · obtain ⟨i, rfl⟩ := τ.surjective i
    have h2 : IsProductNear H₀ (pantsTorus i) (torusHeights (φ i))
        (⋃ k ∈ ({i} : Set (Fin 3))ᶜ, range (pantsTorus k)) := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      exacts [hfam.isProductNear_zero, hfam.isProductNear_one, hfam.isProductNear_two]
    have h3 := h2.homeomorph e'
    rw [he', himage, image_compl_eq τ.bijective, image_singleton] at h3
    simp only [Equiv.symm_apply_apply]
    exact ⟨(hφ i).1, (hφ i).2, h3⟩

end FurtherProofs.GraphManifold
