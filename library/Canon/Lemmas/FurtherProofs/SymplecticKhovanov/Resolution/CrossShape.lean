/-
The shape of a handle is simply connected.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Handle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.RayLevels
import Canon.Lemmas.Topology.ConvexPuncture
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The shape of a handle

Over a simply connected base the shape of a handle is the union of two open parts: the points whose
height is not `1`, and those whose height is not `-1`.  In stereographic coordinates each part is a
level set of a function that grows along rays, so it has the homotopy type of a bundle of spheres.
The two parts meet in a path-connected set.  So the shape of a handle is simply connected.

## Main results

* `SymplecticKhovanov.isSimplyConnected_half`: the points other than one pole.
* `SymplecticKhovanov.simplyConnectedSpace_crossSpace`: the shape of a handle.
-/

open Set Filter Topology Function Module
open scoped unitInterval InnerProductSpace ContDiff

noncomputable section

namespace SymplecticKhovanov

/-- An even function that is zero at the origin, grows where it is positive, and is unbounded. -/
structure IsEvenProfile (ρ : ℝ → ℝ) : Prop where
  continuous : Continuous ρ
  zero : ρ 0 = 0
  neg : ∀ s, ρ (-s) = ρ s
  monotoneOn : MonotoneOn ρ (Ici 0)
  lt : ∀ s s', 0 ≤ s → s < s' → 0 < ρ s → ρ s < ρ s'
  tendsto : Tendsto ρ atTop atTop

namespace IsEvenProfile

variable {ρ : ℝ → ℝ} (h : IsEvenProfile ρ)

include h

/-- An even profile depends on the absolute value. -/
theorem mul_eq (r s : ℝ) : ρ (r * s) = ρ (r * |s|) := by
  rcases abs_cases s with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
  rw [mul_neg, h.neg]

/-- An even profile grows along rays. -/
theorem mul_le {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') (s : ℝ) : ρ (r * s) ≤ ρ (r' * s) := by
  rw [h.mul_eq r, h.mul_eq r']
  exact h.monotoneOn (mul_nonneg hr (abs_nonneg s)) (mul_nonneg (hr.trans hrr') (abs_nonneg s))
    (mul_le_mul_of_nonneg_right hrr' (abs_nonneg s))

/-- An even profile is not negative. -/
theorem nonneg (s : ℝ) : 0 ≤ ρ s := by
  simpa [h.zero] using h.mul_le le_rfl zero_le_one s

/-- An even profile grows strictly where it is positive. -/
theorem mul_lt {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r < r') {s : ℝ} (hs : 0 < ρ (r * s)) :
    ρ (r * s) < ρ (r' * s) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp [h.zero] at hs
  rw [h.mul_eq r] at hs
  rw [h.mul_eq r, h.mul_eq r']
  exact h.lt _ _ (mul_nonneg hr (abs_nonneg s))
    (mul_lt_mul_of_pos_right hrr' (abs_pos.2 hs0)) hs

/-- An even profile is unbounded along rays. -/
theorem exists_le {s : ℝ} (hs : s ≠ 0) (M : ℝ) : ∃ r, 0 ≤ r ∧ M ≤ ρ (r * s) := by
  obtain ⟨r, hr, hr0⟩ := ((h.tendsto.eventually_ge_atTop M).and (eventually_ge_atTop 0)).exists
  refine ⟨r / |s|, div_nonneg hr0 (abs_nonneg s), ?_⟩
  rwa [h.mul_eq, div_mul_cancel₀ _ (abs_ne_zero.2 hs)]

end IsEvenProfile

/-- The square is an even profile. -/
theorem isEvenProfile_sq : IsEvenProfile fun t : ℝ => t ^ 2 where
  continuous := by fun_prop
  zero := by simp
  neg t := by simp
  monotoneOn s hs t _ hst := pow_le_pow_left₀ hs hst 2
  lt s t hs hst _ := pow_lt_pow_left₀ hst hs two_ne_zero
  tendsto := tendsto_pow_atTop two_ne_zero

/-- The function of the plane that describes a handle is an even profile. -/
theorem IsCross.isEvenProfile {cap rise : ℝ → ℝ} (h : IsCross cap rise) : IsEvenProfile rise := by
  have hd := h.contDiff_rise.differentiable (by simp)
  have hm : MonotoneOn rise (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hd.continuous.continuousOn hd.differentiableOn fun s hs =>
      h.deriv_rise_nonneg s (interior_subset hs)
  refine ⟨hd.continuous, h.rise_zero, h.rise_neg, hm, fun s s' hs hss' hpos => ?_, h.tendsto_rise⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc s s') hd.continuous.continuousOn (fun r hr => ?_)
    (left_mem_Icc.2 hss'.le) (right_mem_Icc.2 hss'.le) hss'
  have hr' := interior_subset hr
  have hr0 : 0 ≤ r := hs.trans hr'.1
  exact (h.deriv_rise_nonneg r hr0).lt_of_ne
    (h.deriv_rise_ne_zero r (hpos.trans_le (hm hs hr0 hr'.1)).ne').symm

section Stereographic

/-- The height of the point of the sphere whose stereographic coordinate has the square `q`. -/
def stereoHeight (q : ℝ) : ℝ :=
  (q - 1) / (q + 1)

theorem stereoHeight_zero : stereoHeight 0 = -1 := by
  norm_num [stereoHeight]

theorem one_sub_stereoHeight {q : ℝ} (hq : 0 ≤ q) : 1 - stereoHeight q = 2 / (q + 1) := by
  rw [stereoHeight]
  field_simp
  ring

theorem stereoHeight_lt_one {q : ℝ} (hq : 0 ≤ q) : stereoHeight q < 1 := by
  have h : 0 < 2 / (q + 1) := by positivity
  linarith [one_sub_stereoHeight hq]

theorem stereoHeight_lt {q q' : ℝ} (hq : 0 ≤ q) (hqq' : q < q') :
    stereoHeight q < stereoHeight q' := by
  have h : 2 / (q' + 1) < 2 / (q + 1) := by gcongr
  linarith [one_sub_stereoHeight hq, one_sub_stereoHeight (hq.trans hqq'.le)]

theorem stereoHeight_mem {q : ℝ} (hq : 0 ≤ q) : stereoHeight q ∈ Icc (-1 : ℝ) 1 := by
  refine ⟨?_, (stereoHeight_lt_one hq).le⟩
  rcases hq.eq_or_lt with rfl | h
  · exact stereoHeight_zero.ge
  · exact stereoHeight_zero ▸ (stereoHeight_lt le_rfl h).le

theorem continuousOn_stereoHeight : ContinuousOn stereoHeight (Ici 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => by
    rw [mem_Ici] at hq
    positivity

theorem tendsto_stereoHeight : Tendsto stereoHeight atTop (𝓝 1) := by
  have h1 : Tendsto (fun q : ℝ => 1 - 2 / (q + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_atTop_add_const_right _ 1 tendsto_id).const_div_atTop 2)
  rw [sub_zero] at h1
  refine h1.congr' ((eventually_ge_atTop 0).mono fun q hq => ?_)
  rw [← one_sub_stereoHeight hq, sub_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : E}

/-- The part of the vector `y` that is normal to the unit vector `n`. -/
def normalPart (n y : E) : E :=
  y - ⟪n, y⟫_ℝ • n

/-- A vector is the sum of its two parts. -/
theorem normalPart_add (n y : E) : normalPart n y + ⟪n, y⟫_ℝ • n = y :=
  sub_add_cancel _ _

theorem normalPart_smul (n y : E) (r : ℝ) : normalPart n (r • y) = r • normalPart n y := by
  rw [normalPart, normalPart, inner_smul_right, smul_sub, mul_smul]

variable (hn : ‖n‖ = 1)

include hn

theorem inner_smul_normalPart_add (y : E) (r a : ℝ) :
    ⟪n, r • normalPart n y + a • n⟫_ℝ = a := by
  simp [normalPart, inner_add_right, inner_sub_right, inner_smul_right, hn]

theorem normalPart_smul_normalPart_add (y : E) (r a : ℝ) :
    normalPart n (r • normalPart n y + a • n) = r • normalPart n y := by
  rw [normalPart, inner_smul_normalPart_add hn, add_sub_cancel_right]

/-- The square of the norm, by the two parts. -/
theorem norm_smul_normalPart_add_sq (y : E) (r a : ℝ) :
    ‖r • normalPart n y + a • n‖ ^ 2 = r ^ 2 * ‖normalPart n y‖ ^ 2 + a ^ 2 := by
  have h : ⟪r • normalPart n y, a • n⟫_ℝ = 0 := by
    have := inner_smul_normalPart_add hn y 1 0
    rw [one_smul, zero_smul, add_zero] at this
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, this, mul_zero, mul_zero]
  rw [norm_add_sq_real, h, norm_smul, norm_smul, hn]
  simp [mul_pow]

/-- A point of the sphere has the height that its stereographic coordinate says. -/
theorem stereoHeight_norm_sq {v : E} (hv : ‖v‖ = 1) (hu : ⟪n, v⟫_ℝ < 1) :
    stereoHeight (‖(1 - ⟪n, v⟫_ℝ)⁻¹ • normalPart n v‖ ^ 2) = ⟪n, v⟫_ℝ := by
  have h1 := norm_smul_normalPart_add_sq hn v 1 ⟪n, v⟫_ℝ
  rw [one_smul, normalPart_add, hv] at h1
  have h2 : ‖normalPart n v‖ ^ 2 = (1 - ⟪n, v⟫_ℝ) * (1 + ⟪n, v⟫_ℝ) := by linarith
  have h3 : 1 - ⟪n, v⟫_ℝ ≠ 0 := by linarith
  rw [stereoHeight, norm_smul, mul_pow, h2, Real.norm_eq_abs, sq_abs, inv_pow]
  have h4 : ((1 - ⟪n, v⟫_ℝ) ^ 2)⁻¹ * ((1 - ⟪n, v⟫_ℝ) * (1 + ⟪n, v⟫_ℝ)) =
      (1 + ⟪n, v⟫_ℝ) / (1 - ⟪n, v⟫_ℝ) := by
    field_simp
  rw [h4, div_eq_iff (by rw [div_add_one h3]; exact div_ne_zero (by norm_num) h3)]
  field_simp
  ring

omit hn in
theorem continuous_normalPart {X : Type*} [TopologicalSpace X] {f g : X → E} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => normalPart (f x) (g x) := by
  unfold normalPart
  fun_prop

/-- The vector `y` is the stereographic coordinate of a point of the sphere. -/
theorem norm_stereoHeight_smul_add (y : E) :
    ‖(1 - stereoHeight (‖normalPart n y‖ ^ 2)) • normalPart n y +
      stereoHeight (‖normalPart n y‖ ^ 2) • n‖ = 1 := by
  have h0 := sq_nonneg ‖normalPart n y‖
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [norm_smul_normalPart_add_sq hn, one_sub_stereoHeight h0, stereoHeight]
  field_simp
  ring

end Stereographic

section Normal

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vectors that are no multiples of a given unit vector form a path-connected set, also when
this vector depends on a point of a path-connected space. -/
theorem isPathConnected_normalPart_ne_zero [PathConnectedSpace P] (hE : 3 ≤ finrank ℝ E) {ν : P → E}
    (hν : Continuous ν) (hν1 : ∀ p, ‖ν p‖ = 1) :
    IsPathConnected {x : P × E | normalPart (ν x.1) x.2 ≠ 0} := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  set S := {x : P × E | normalPart (ν x.1) x.2 ≠ 0}
  have hSo : IsOpen S :=
    isOpen_ne_fun (continuous_normalPart (by fun_prop) (by fun_prop)) continuous_const
  -- the fibres
  have hfib : ∀ p, IsPathConnected {y | (p, y) ∈ S} := fun p => by
    have h1 : {y | (p, y) ∈ S} = (ℝ ∙ ν p : Set E)ᶜ := by
      ext y
      rw [mem_compl_iff, SetLike.mem_coe, Submodule.mem_span_singleton]
      refine not_congr ⟨fun h => ⟨_, (sub_eq_zero.1 h).symm⟩, ?_⟩
      rintro ⟨r, rfl⟩
      simp [normalPart, inner_smul_right, hν1]
    rw [h1]
    refine isPathConnected_compl_of_one_lt_codim ?_
    rw [← finrank_eq_rank]
    have h2 := Submodule.finrank_quotient_add_finrank (ℝ ∙ ν p)
    have h3 := finrank_span_singleton (K := ℝ) (v := ν p) fun h => by simpa [h] using hν1 p
    exact_mod_cast (by omega : 1 < finrank ℝ (E ⧸ ℝ ∙ ν p))
  have hjoin : ∀ p y y', (p, y) ∈ S → (p, y') ∈ S → JoinedIn S (p, y) (p, y') :=
    fun p y y' hy hy' => (((hfib p).joinedIn y hy y' hy').map (f := fun y => (p, y))
      (by fun_prop)).mono (image_subset_iff.2 fun _ h => h)
  obtain ⟨p₀⟩ := (inferInstance : PathConnectedSpace P).nonempty
  obtain ⟨y₀, hy₀⟩ := (hfib p₀).nonempty
  refine ⟨(p₀, y₀), hy₀, fun {x} hx => ?_⟩
  obtain ⟨γ, hγ, hγ0, hγ1⟩ : ∃ γ : ℝ → P, Continuous γ ∧ γ 0 = p₀ ∧ γ 1 = x.1 :=
    ⟨_, (PathConnectedSpace.somePath p₀ x.1).continuous_extend, Path.extend_zero _,
      Path.extend_one _⟩
  -- along a path of the base the fibres are joined
  have key := (isPreconnected_univ (α := ℝ)).induction₂
    (fun s t => ∀ y y', (γ s, y) ∈ S → (γ t, y') ∈ S → JoinedIn S (γ s, y) (γ t, y'))
    (fun s _ => ?_) (fun r s t _ _ _ h h' y y' hy hy' => ?_)
    (fun s t _ _ h y y' hy hy' => (h y' y hy' hy).symm) (mem_univ 0) (mem_univ 1)
  · rw [hγ0, hγ1] at key
    exact key y₀ x.2 hy₀ hx
  · obtain ⟨y₁, hy₁⟩ := (hfib (γ s)).nonempty
    obtain ⟨N, ⟨hN, hNc⟩, hNS⟩ := (path_connected_basis s).mem_iff.1
      ((hSo.preimage (by fun_prop : Continuous fun t => (γ t, y₁))).mem_nhds hy₁)
    rw [nhdsWithin_univ]
    filter_upwards [hN] with t ht y y' hy hy'
    exact ((hjoin _ _ _ hy hy₁).trans (((hNc.joinedIn s (mem_of_mem_nhds hN) t ht).map
      (by fun_prop : Continuous fun t => (γ t, y₁))).mono (image_subset_iff.2 hNS))).trans
      (hjoin _ _ _ (hNS ht) hy')
  · obtain ⟨y₁, hy₁⟩ := (hfib (γ s)).nonempty
    exact (h y y₁ hy hy₁).trans (h' y₁ y' hy₁ hy')

end Normal

section Half

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : P → E} {c ρ₁ ρ₂ : ℝ → ℝ}

/-- **Stereographic coordinates.**  The points of a bundle of spheres other than the pole `ν p`,
with two numbers that satisfy an equation, correspond to vectors with one number. -/
def halfHomeomorph (hν : Continuous ν) (hν1 : ∀ p, ‖ν p‖ = 1) (S : Set (P × E)) :
    {x : P × E × ℝ × ℝ | (‖x.2.1‖ = 1 ∧ ⟪ν x.1, x.2.1⟫_ℝ < 1 ∧
      (x.1, (1 - ⟪ν x.1, x.2.1⟫_ℝ)⁻¹ • normalPart (ν x.1) x.2.1 + x.2.2.1 • ν x.1) ∈ S) ∧
      c ⟪ν x.1, x.2.1⟫_ℝ + ρ₁ x.2.2.1 = ρ₂ x.2.2.2} ≃ₜ
    {x : P × E × ℝ | (x.1, x.2.1) ∈ S ∧
      c (stereoHeight (‖normalPart (ν x.1) x.2.1‖ ^ 2)) + ρ₁ ⟪ν x.1, x.2.1⟫_ℝ = ρ₂ x.2.2} where
  toFun x := ⟨(x.1.1, (1 - ⟪ν x.1.1, x.1.2.1⟫_ℝ)⁻¹ • normalPart (ν x.1.1) x.1.2.1 +
    x.1.2.2.1 • ν x.1.1, x.1.2.2.2), x.2.1.2.2, by
      simp only [normalPart_smul_normalPart_add (hν1 _), inner_smul_normalPart_add (hν1 _),
        stereoHeight_norm_sq (hν1 _) x.2.1.1 x.2.1.2.1]
      exact x.2.2⟩
  invFun x := ⟨(x.1.1, (1 - stereoHeight (‖normalPart (ν x.1.1) x.1.2.1‖ ^ 2)) •
    normalPart (ν x.1.1) x.1.2.1 + stereoHeight (‖normalPart (ν x.1.1) x.1.2.1‖ ^ 2) • ν x.1.1,
    ⟪ν x.1.1, x.1.2.1⟫_ℝ, x.1.2.2), by
      have h0 := sq_nonneg ‖normalPart (ν x.1.1) x.1.2.1‖
      have h1 := stereoHeight_lt_one h0
      simp only [mem_ofPred_eq, normalPart_smul_normalPart_add (hν1 _),
        inner_smul_normalPart_add (hν1 _), smul_smul]
      rw [inv_mul_cancel₀ (sub_pos.2 h1).ne', one_smul, normalPart_add]
      exact ⟨⟨norm_stereoHeight_smul_add (hν1 _) _, h1, x.2.1⟩, x.2.2⟩⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)))
    · simp only [normalPart_smul_normalPart_add (hν1 _),
        stereoHeight_norm_sq (hν1 _) x.2.1.1 x.2.1.2.1, smul_smul]
      rw [mul_inv_cancel₀ (sub_pos.2 x.2.1.2.1).ne', one_smul, normalPart_add]
    · exact inner_smul_normalPart_add (hν1 _) _ _ _
  right_inv x := by
    have h1 := stereoHeight_lt_one (sq_nonneg ‖normalPart (ν x.1.1) x.1.2.1‖)
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [normalPart_smul_normalPart_add (hν1 _), inner_smul_normalPart_add (hν1 _), smul_smul]
    rw [inv_mul_cancel₀ (sub_pos.2 h1).ne', one_smul, normalPart_add]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk (Continuous.add
      (Continuous.smul (Continuous.inv₀ ?_ ?_) (continuous_normalPart ?_ ?_)) ?_) ?_)) _
    case refine_3 => exact fun x => (sub_pos.2 x.2.1.2.1).ne'
    all_goals fun_prop
  continuous_invFun := by
    have h1 : Continuous fun x : {x : P × E × ℝ | (x.1, x.2.1) ∈ S ∧
        c (stereoHeight (‖normalPart (ν x.1) x.2.1‖ ^ 2)) + ρ₁ ⟪ν x.1, x.2.1⟫_ℝ = ρ₂ x.2.2} =>
        normalPart (ν x.1.1) x.1.2.1 := continuous_normalPart (by fun_prop) (by fun_prop)
    have h2 := continuousOn_stereoHeight.comp_continuous (h1.norm.pow 2)
      fun x => sq_nonneg ‖normalPart (ν x.1.1) x.1.2.1‖
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk (Continuous.add
      (Continuous.smul (continuous_const.sub h2) h1) (h2.smul ?_)) ?_)) _ <;> fun_prop

variable (hν : Continuous ν) (hν1 : ∀ p, ‖ν p‖ = 1)
  (hc : Continuous c) (hcm : StrictMonoOn c (Icc (-1) 1)) (hc0 : c (-1) < 0) (hc1 : 0 < c 1)
  (h₁ : IsEvenProfile ρ₁) (h₂ : IsEvenProfile ρ₂)

include hν hν1 hc hcm hc0 hc1 h₁ h₂

/-- The points over a cone of vectors have its homotopy type. -/
theorem nonempty_homotopyEquiv_half {S : Set (P × E)}
    (hS : ∀ x ∈ S, ∀ r : ℝ, 0 < r → (x.1, r • x.2) ∈ S) (hS0 : ∀ p, (p, 0) ∉ S) :
    Nonempty (ContinuousMap.HomotopyEquiv
      {x : P × E × ℝ × ℝ | (‖x.2.1‖ = 1 ∧ ⟪ν x.1, x.2.1⟫_ℝ < 1 ∧
        (x.1, (1 - ⟪ν x.1, x.2.1⟫_ℝ)⁻¹ • normalPart (ν x.1) x.2.1 + x.2.2.1 • ν x.1) ∈ S) ∧
        c ⟪ν x.1, x.2.1⟫_ℝ + ρ₁ x.2.2.1 = ρ₂ x.2.2.2} S) := by
  have hw : ∀ (x : P × E) (r : ℝ), ‖normalPart (ν x.1) (r • x.2)‖ ^ 2 =
      r ^ 2 * ‖normalPart (ν x.1) x.2‖ ^ 2 := fun x r => by
    rw [normalPart_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hcw : Continuous fun x : P × E => normalPart (ν x.1) x.2 :=
    continuous_normalPart (by fun_prop) (by fun_prop)
  have hH1 : Continuous fun x : P × E => c (stereoHeight (‖normalPart (ν x.1) x.2‖ ^ 2)) :=
    hc.comp (continuousOn_stereoHeight.comp_continuous (hcw.norm.pow 2)
      fun x => sq_nonneg ‖normalPart (ν x.1) x.2‖)
  have hH2 : Continuous fun x : P × E => ρ₁ ⟪ν x.1, x.2⟫_ℝ := h₁.continuous.comp (by fun_prop)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_level (S := S) hS
    (H := fun x => c (stereoHeight (‖normalPart (ν x.1) x.2‖ ^ 2)) + ρ₁ ⟪ν x.1, x.2⟫_ℝ)
    (hH1.add hH2)
    (fun p => by
      simp [normalPart, stereoHeight_zero, h₁.zero, hc0])
    (fun x hx => by
      simp only [fun r => hw x r, inner_smul_right]
      by_cases h : normalPart (ν x.1) x.2 = 0
      · have h3 : ⟪ν x.1, x.2⟫_ℝ ≠ 0 := fun h3 => hS0 x.1 (by
          have h4 := normalPart_add (ν x.1) x.2
          rw [h, h3, zero_smul, add_zero] at h4
          rwa [h4])
        obtain ⟨r, hr, hr'⟩ := h₁.exists_le h3 (-c (-1))
        refine ⟨r, hr, ?_⟩
        rw [h, norm_zero, zero_pow two_ne_zero, mul_zero, stereoHeight_zero]
        linarith
      · have h3 : 0 < ‖normalPart (ν x.1) x.2‖ ^ 2 := by positivity
        obtain ⟨r, hr, hr0⟩ := (((((hc.tendsto 1).comp tendsto_stereoHeight).comp
          ((tendsto_pow_atTop two_ne_zero).atTop_mul_const h3)).eventually_const_lt hc1).and
            (eventually_ge_atTop (0 : ℝ))).exists
        exact ⟨r, hr0, add_nonneg (le_of_lt hr) (h₁.nonneg _)⟩)
    (fun x r r' hr hrr' h => by
      simp only [fun r => hw x r, inner_smul_right] at h ⊢
      by_cases h0 : normalPart (ν x.1) x.2 = 0
      · rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, stereoHeight_zero] at h
        rw [h0, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero, stereoHeight_zero]
        linarith [h₁.mul_lt hr hrr' (s := ⟪ν x.1, x.2⟫_ℝ) (by linarith)]
      · have h3 : 0 < ‖normalPart (ν x.1) x.2‖ ^ 2 := by positivity
        have h4 : r ^ 2 * ‖normalPart (ν x.1) x.2‖ ^ 2 < r' ^ 2 * ‖normalPart (ν x.1) x.2‖ ^ 2 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrr' hr two_ne_zero) h3
        exact add_lt_add_of_lt_of_le (hcm (stereoHeight_mem (by positivity))
          (stereoHeight_mem (by positivity)) (stereoHeight_lt (by positivity) h4))
            (h₁.mul_le hr hrr'.le _)) h₂.continuous h₂.zero fun z t ht => ⟨h₂.nonneg _, by
        simpa using h₂.mul_le ht.1 ht.2 z⟩
  exact ⟨(halfHomeomorph hν hν1 S).toHomotopyEquiv.trans e⟩

/-- **Half of the shape.**  The points other than the pole form a simply connected set. -/
theorem isSimplyConnected_half [SimplyConnectedSpace P] (hE : 3 ≤ finrank ℝ E) :
    IsSimplyConnected {x : P × E × ℝ × ℝ | (‖x.2.1‖ = 1 ∧ ⟪ν x.1, x.2.1⟫_ℝ < 1) ∧
      c ⟪ν x.1, x.2.1⟫_ℝ + ρ₁ x.2.2.1 = ρ₂ x.2.2.2} := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have h0 : SimplyConnectedSpace ({0}ᶜ : Set E) := by
    rw [compl_eq_univ_sdiff]
    exact Convex.isSimplyConnected_diff_singleton hE convex_univ isOpen_univ (mem_univ 0)
  have : SimplyConnectedSpace (univ : Set P) :=
    (Homeomorph.Set.univ P).toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace ↥((univ : Set P) ×ˢ ({0}ᶜ : Set E)) :=
    have := SimplyConnectedSpace.prod (X := (univ : Set P)) (Y := ({0}ᶜ : Set E))
    (Homeomorph.Set.prod _ _).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨e⟩ := nonempty_homotopyEquiv_half hν hν1 hc hcm hc0 hc1 h₁ h₂
    (S := (univ : Set P) ×ˢ ({0}ᶜ : Set E))
    (fun x hx r hr => ⟨trivial, smul_ne_zero hr.ne' hx.2⟩) fun p hp => hp.2 rfl
  refine Eq.mp (congrArg IsSimplyConnected (Set.ext fun x => ?_)) e.simplyConnectedSpace
  refine ⟨fun hx => ⟨⟨hx.1.1, hx.1.2.1⟩, hx.2⟩,
    fun hx => ⟨⟨hx.1.1, hx.1.2, trivial, fun h4 => ?_⟩, hx.2⟩⟩
  -- the vector zero would belong to the lower pole
  rw [mem_singleton_iff] at h4
  dsimp only at h4
  have h5 := normalPart_smul_normalPart_add (hν1 x.1) x.2.1 (1 - ⟪ν x.1, x.2.1⟫_ℝ)⁻¹ x.2.2.1
  have h6 := inner_smul_normalPart_add (hν1 x.1) x.2.1 (1 - ⟪ν x.1, x.2.1⟫_ℝ)⁻¹ x.2.2.1
  have h7 := stereoHeight_norm_sq (hν1 x.1) hx.1.1 hx.1.2
  rw [h4, normalPart, inner_zero_right, zero_smul, sub_zero] at h5
  rw [h4, inner_zero_right] at h6
  rw [← h5, norm_zero, zero_pow two_ne_zero, stereoHeight_zero] at h7
  have h8 := hx.2
  rw [← h6, ← h7, h₁.zero] at h8
  linarith [h₂.nonneg x.2.2.2]

/-- The points other than the two poles form a path-connected set. -/
theorem isPathConnected_half [PathConnectedSpace P] (hE : 3 ≤ finrank ℝ E) :
    IsPathConnected {x : P × E × ℝ × ℝ | (‖x.2.1‖ = 1 ∧ ⟪ν x.1, x.2.1⟫_ℝ < 1 ∧
      -1 < ⟪ν x.1, x.2.1⟫_ℝ) ∧ c ⟪ν x.1, x.2.1⟫_ℝ + ρ₁ x.2.2.1 = ρ₂ x.2.2.2} := by
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_normalPart_ne_zero hE hν hν1)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_half hν hν1 hc hcm hc0 hc1 h₁ h₂
    (S := {x : P × E | normalPart (ν x.1) x.2 ≠ 0}) (fun x hx r hr => by
      rw [mem_ofPred_eq, normalPart_smul]
      exact smul_ne_zero hr.ne' hx) fun p hp => hp (by simp [normalPart])
  refine Eq.mp (congrArg IsPathConnected (Set.ext fun x => ?_))
    (isPathConnected_iff_pathConnectedSpace.2 e.pathConnectedSpace)
  refine ⟨fun hx => ⟨⟨hx.1.1, hx.1.2.1, ?_⟩, hx.2⟩,
    fun hx => ⟨⟨hx.1.1, hx.1.2.1, fun h4 => ?_⟩, hx.2⟩⟩
  · have h7 := stereoHeight_norm_sq (hν1 x.1) hx.1.1 hx.1.2.1
    have h5 := hx.1.2.2
    rw [mem_ofPred_eq, normalPart_smul_normalPart_add (hν1 x.1)] at h5
    rw [← h7, ← stereoHeight_zero]
    exact stereoHeight_lt le_rfl (by positivity)
  · have h7 := stereoHeight_norm_sq (hν1 x.1) hx.1.1 hx.1.2.1
    rw [normalPart_smul_normalPart_add (hν1 x.1)] at h4
    rw [h4, norm_zero, zero_pow two_ne_zero, stereoHeight_zero] at h7
    exact hx.1.2.2.ne h7

end Half

/-- **The shape of a handle is simply connected** over a simply connected base. -/
theorem simplyConnectedSpace_crossSpace {cap rise : ℝ → ℝ} (h : IsCross cap rise) {F : Type*}
    [TopologicalSpace F] {ν : F → EuclideanSpace ℝ (Fin 3)} {V : Set F} [SimplyConnectedSpace V]
    (hν : ContinuousOn ν V) (hν1 : ∀ p ∈ V, ‖ν p‖ = 1) :
    SimplyConnectedSpace (crossSpace cap rise ν V) := by
  have hν' : Continuous fun p : V => ν p := hν.domRestrict
  have hE : 3 ≤ finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by simp
  have hcap := h.contDiff_cap.continuous
  have hmono : StrictMonoOn cap (Icc (-1) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
    hcap.continuousOn fun u hu => h.deriv_cap_pos u (interior_subset hu)
  set X : Set (V × EuclideanSpace ℝ (Fin 3) × ℝ × ℝ) :=
    {x | ‖x.2.1‖ = 1 ∧ x.2.2.2 ^ 2 + 1 = cap ⟪ν x.1, x.2.1⟫_ℝ + rise x.2.2.1}
  -- the two halves and their intersection
  have hU : IsSimplyConnected (X ∩ {x | ⟪ν x.1, x.2.1⟫_ℝ < 1}) := by
    refine Eq.mp (congrArg IsSimplyConnected (Set.ext fun x => ?_)) (isSimplyConnected_half
      (ν := fun p : V => ν p) (c := fun u => cap u - 1) hν' (fun p => hν1 p p.2) (by fun_prop)
      (fun u hu v hv huv => sub_lt_sub_right (hmono hu hv huv) 1) (by simp [h.cap_neg_one])
      (by linarith [h.two_le_cap_one]) h.isEvenProfile isEvenProfile_sq hE)
    refine ⟨fun hx => ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, ?_⟩⟩
    · linarith [hx.2]
    · linarith [hx.1.2]
  have hUW : IsPathConnected (X ∩ ({x | ⟪ν x.1, x.2.1⟫_ℝ < 1} ∩ {x | -1 < ⟪ν x.1, x.2.1⟫_ℝ})) := by
    refine Eq.mp (congrArg IsPathConnected (Set.ext fun x => ?_)) (isPathConnected_half
      (ν := fun p : V => ν p) (c := fun u => cap u - 1) hν' (fun p => hν1 p p.2) (by fun_prop)
      (fun u hu v hv huv => sub_lt_sub_right (hmono hu hv huv) 1) (by simp [h.cap_neg_one])
      (by linarith [h.two_le_cap_one]) h.isEvenProfile isEvenProfile_sq hE)
    refine ⟨fun hx => ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, ?_⟩⟩
    · linarith [hx.2]
    · linarith [hx.1.2]
  have hW : IsSimplyConnected (X ∩ {x | -1 < ⟪ν x.1, x.2.1⟫_ℝ}) := by
    have h1 := isSimplyConnected_half (ν := fun p : V => -ν p) (c := fun u => 1 - cap (-u)) hν'.neg
      (fun p => by rw [norm_neg, hν1 p p.2]) (by fun_prop)
      (fun u hu v hv huv => sub_lt_sub_left (hmono ⟨neg_le_neg hv.2, neg_le.1 hv.1⟩
        ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩ (neg_lt_neg huv)) 1) (by
          rw [neg_neg]
          linarith [h.two_le_cap_one]) (by simp [h.cap_neg_one]) isEvenProfile_sq h.isEvenProfile hE
    refine Eq.mp (congrArg IsSimplyConnected (Set.ext fun x => ?_)) (((Homeomorph.refl V).prodCongr
      ((Homeomorph.refl _).prodCongr (.prodComm ℝ ℝ))).isSimplyConnected_preimage.2 h1)
    change ((‖x.2.1‖ = 1 ∧ ⟪-ν x.1, x.2.1⟫_ℝ < 1) ∧
      1 - cap (-⟪-ν x.1, x.2.1⟫_ℝ) + x.2.2.2 ^ 2 = rise x.2.2.1) ↔ _
    rw [inner_neg_left, neg_neg]
    refine ⟨fun hx => ⟨⟨hx.1.1, ?_⟩, neg_lt.1 hx.1.2⟩, fun hx => ⟨⟨hx.1.1, neg_lt.1 hx.2⟩, ?_⟩⟩
    · linarith [hx.2]
    · linarith [hx.1.2]
  have hX : IsSimplyConnected X := by
    have hcu : Continuous fun x : X => ⟪ν x.1.1, x.1.2.1⟫_ℝ :=
      (hν'.comp (by fun_prop : Continuous fun x : X => x.1.1)).inner (by fun_prop)
    refine SimplyConnectedSpace.of_isOpen_union
      (U := (Subtype.val : X → _) ⁻¹' {x | ⟪ν x.1, x.2.1⟫_ℝ < 1})
      (V := (Subtype.val : X → _) ⁻¹' {x | -1 < ⟪ν x.1, x.2.1⟫_ℝ}) (isOpen_lt hcu continuous_const)
      (isOpen_lt continuous_const hcu) (eq_univ_of_forall fun x => (lt_or_ge ⟪ν x.1.1, x.1.2.1⟫_ℝ
        1).imp_right fun h1 => (by norm_num : (-1 : ℝ) < 1).trans_le h1) ?_ ?_ ?_
    · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe]
      exact hU
    · rw [← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe]
      exact hW
    · rw [← preimage_inter, IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
      exact hUW
  refine Eq.mp (congrArg IsSimplyConnected (Set.ext fun x => ?_))
    ((IsEmbedding.subtypeVal.prodMap .id).isSimplyConnected_image.2 hX)
  refine ⟨?_, fun hx => ⟨(⟨x.1, hx.1⟩, x.2), hx.2, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y.1.2, hy⟩

end SymplecticKhovanov
