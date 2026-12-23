/-
The Heisenberg cocycle of the first two components of the link of Borromean type, and its value
along the third component.
-/
import Canon.Lemmas.FundamentalGroup.CocyclePatch
import Canon.Lemmas.FundamentalGroup.GreatCircleLoops
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.Knot.CommutatorLink
import Canon.Lemmas.Topology.CircleDegree

/-!
# The walls of the two circles and the commutator

Off the first two components of `Knot.CommutatorLink.link` the two walls `x₃ = 0, x₂ ≥ 0` and
`x₃ = 0, x₂ ≤ -3/5` carry two letters of the integral Heisenberg group.  The first two coordinates
of the value on a closed curve are its winding numbers around the two circles, and the value on
the third component is the commutator `(0, 0, 1)` of the letters.

## Main results

* `Knot.CommutatorLink.exists_isCocycleOn_offCircles`: the cocycle.
* `Knot.CommutatorLink.segOn_fst_eq_degree`, `Knot.CommutatorLink.segOn_snd_eq_degree`: the
  first two coordinates as degrees.
* `Knot.CommutatorLink.segOn_link_two`: the value on a period of the third component.
* `VanKampen.IsCocycleOn.segOn_eq_of_family`: a central value is invariant under free homotopy.
-/

open Set Filter Topology
open scoped Real

noncomputable section

namespace HeisenbergInt

/-- The first coordinate as a homomorphism. -/
def fstHom : HeisenbergInt →* Multiplicative ℤ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd g.a) fun _ _ => rfl

/-- The second coordinate as a homomorphism. -/
def sndHom : HeisenbergInt →* Multiplicative ℤ :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd g.b) fun _ _ => rfl

/-- An element `(0, 0, c)` is central. -/
theorem commute_center (c : ℤ) (g : HeisenbergInt) : Commute (⟨0, 0, c⟩ : HeisenbergInt) g := by
  show _ * _ = _ * _
  ext <;> simp only [mul_a, mul_b, mul_c] <;> ring

/-- Conjugation changes neither of the first two coordinates. -/
theorem inv_mul_mul_a_b (u v : HeisenbergInt) :
    (u⁻¹ * v * u).a = v.a ∧ (u⁻¹ * v * u).b = v.b := by
  simp only [mul_a, mul_b, inv_a, inv_b]
  constructor <;> ring

end HeisenbergInt

/-- Near every number that is no multiple of `2π` the ceiling of `θ / 2π` is constant, and near a
multiple it jumps by one where the sine becomes positive. -/
theorem Real.eventually_ceil_div_two_pi (θ : ℝ) :
    (¬(Real.sin θ = 0 ∧ 0 < Real.cos θ) → ∀ᶠ u in 𝓝 θ, ⌈u / (2 * π)⌉ = ⌈θ / (2 * π)⌉) ∧
      (Real.sin θ = 0 → 0 < Real.cos θ → ∀ᶠ u in 𝓝 θ,
        ⌈u / (2 * π)⌉ = ⌈θ / (2 * π)⌉ + if 0 < Real.sin u then 1 else 0) := by
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < 2 * π := by positivity
  constructor
  · intro h
    set m := ⌈θ / (2 * π)⌉ with hm
    have h1 : θ / (2 * π) < m := by
      refine lt_of_le_of_ne (Int.le_ceil _) fun he => h ?_
      rw [div_eq_iff h2.ne'] at he
      rw [he]
      refine ⟨Real.sin_eq_zero_iff.2 ⟨2 * m, by push_cast; ring⟩, ?_⟩
      rw [Real.cos_int_mul_two_pi]
      exact one_pos
    have h3 : (m : ℝ) - 1 < θ / (2 * π) := by
      linarith [Int.ceil_lt_add_one (θ / (2 * π))]
    filter_upwards [(continuous_id.div_const (2 * π)).continuousAt.eventually
      (Ioo_mem_nhds h3 h1)] with u hu
    exact Int.ceil_eq_iff.2 ⟨hu.1, hu.2.le⟩
  · intro hs hc
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hs
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · have hθ : θ = m * (2 * π) := by rw [← hk]; push_cast; ring
      have hm : ⌈θ / (2 * π)⌉ = m := by
        rw [hθ, mul_div_assoc, div_self h2.ne', mul_one, Int.ceil_intCast]
      filter_upwards [Ioo_mem_nhds (show θ - π < θ by linarith) (show θ < θ + π by linarith)]
        with u hu
      have e : Real.sin u = Real.sin (u - θ) := by rw [hθ, Real.sin_sub_int_mul_two_pi]
      rw [hm]
      rcases le_or_gt u θ with hle | hgt
      · rw [if_neg (not_lt.2 (e ▸ Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
          (by linarith [hu.1]))), add_zero, Int.ceil_eq_iff, div_le_iff₀ h2, lt_div_iff₀ h2]
        constructor <;> nlinarith [hu.1]
      · rw [if_pos (e ▸ Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2])),
          Int.ceil_eq_iff, lt_div_iff₀ h2, div_le_iff₀ h2]
        push_cast
        constructor <;> nlinarith [hu.2]
    · exfalso
      rw [← hk] at hc
      push_cast at hc
      rw [show (2 * (m : ℝ) + 1) * π = π + m * (2 * π) by ring, Real.cos_add_int_mul_two_pi,
        Real.cos_pi] at hc
      linarith

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H A : Type*} [Group H] [Group A] {U : Set X}
  {Ψ : ∀ a b : X, Path a b → H}

/-- A homomorphism carries a cocycle to a cocycle. -/
theorem IsCocycleOn.map_hom (hΨ : IsCocycleOn U Ψ) (κ : H →* A) :
    IsCocycleOn U fun a b p => κ (Ψ a b p) :=
  ⟨fun p q hp hq => by simp only [hΨ.1 p q hp hq, _root_.map_mul],
    fun p q hp hq h => congrArg κ (hΨ.2 p q hp hq h)⟩

/-- A homomorphism commutes with the values on segments. -/
theorem segOn_map_hom (Ψ : ∀ a b : X, Path a b → H) (κ : H →* A) (F : ℝ → X) (a b : ℝ) :
    segOn (fun a b p => κ (Ψ a b p)) F a b = κ (segOn Ψ F a b) := by
  unfold segOn
  split
  · rfl
  · rw [_root_.map_one]

/-- The value of a cocycle on the reverse of a path is the inverse of the value. -/
theorem IsCocycleOn.apply_symm (hΨ : IsCocycleOn U Ψ) {a b : X} (p : Path a b)
    (hp : ∀ t, p t ∈ U) : Ψ _ _ p.symm = (Ψ _ _ p)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hΨ.1 p p.symm hp (Path.symm_mem hp)]
  have ha : a ∈ U := by simpa using hp 0
  let p' : Path (⟨a, ha⟩ : U) ⟨b, by simpa using hp 1⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  refine (hΨ.2 _ (Path.refl a) (Path.trans_mem hp (Path.symm_mem hp)) (fun _ => ha)
    (Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => rfl)
      ⟨(Path.Homotopy.reflTransSymm p').symm⟩)).trans (hΨ.of_forall_eq_const ha _ fun _ => rfl)
  refine Subtype.ext ?_
  show (p.trans p.symm) t = ((p'.trans p'.symm) t : X)
  simp only [Path.trans_apply]
  split_ifs <;> rfl

/-- **A central value is invariant under free homotopy.**  If a family of closed curves of period
`P`, continuous in both variables, stays in `U` and the value on a period of the curve at `u = 0`
commutes with everything, then the curve at `u = 1` has the same value. -/
theorem IsCocycleOn.segOn_eq_of_family (hΨ : IsCocycleOn U Ψ) {G : ℝ × ℝ → X} (hG : Continuous G)
    {P : ℝ} (hper : ∀ u t, G (u, t + P) = G (u, t)) (hU : ∀ p, G p ∈ U) {c : H}
    (hc : ∀ g, Commute c g) (h0 : segOn Ψ (fun t => G (0, t)) 0 P = c) :
    segOn Ψ (fun t => G (1, t)) 0 P = c := by
  have hK : Convex ℝ (univ : Set (ℝ × ℝ)) := convex_univ
  have hGU : MapsTo G univ U := fun p _ => hU p
  have cA : ∀ y : ℝ, ContinuousOn (fun u => ((u, y) : ℝ × ℝ)) (uIcc 0 1) := fun y =>
    (continuous_id.prodMk continuous_const).continuousOn
  have cV : ∀ x : ℝ, ContinuousOn (fun t => ((x, t) : ℝ × ℝ)) (uIcc 0 P) := fun x =>
    (continuous_const.prodMk continuous_id).continuousOn
  have cD : ContinuousOn (fun t => ((t, t * P) : ℝ × ℝ)) (uIcc 0 1) :=
    (continuous_id.prodMk (continuous_id.mul continuous_const)).continuousOn
  -- both ways around the rectangle give the value on the diagonal
  have e1 : segOn Ψ (fun u => G (u, 0)) 0 1 * segOn Ψ (fun t => G (1, t)) 0 P =
      segOn Ψ (fun t => G (t, t * P)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp hK hG.continuousOn hGU (cA 0) (cV 1) cD (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) rfl (by simp) (by simp)
  have e2 : segOn Ψ (fun t => G (0, t)) 0 P * segOn Ψ (fun u => G (u, P)) 0 1 =
      segOn Ψ (fun t => G (t, t * P)) 0 1 :=
    hΨ.segOn_comp_mul_segOn_comp hK hG.continuousOn hGU (cV 0) (cA P) cD (fun _ _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) rfl (by simp) (by simp)
  have e3 : (fun u => G (u, P)) = fun u => G (u, 0) := by
    funext u
    rw [← hper u 0, zero_add]
  rw [e3, h0, (hc _).eq] at e2
  exact mul_left_cancel (e1.trans e2.symm)

end VanKampen

namespace Knot.CommutatorLink

open Metric VanKampen

/-- The three regions: about the gap between the walls, about the first wall, about the second. -/
def wallRegion : Fin 3 → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ![{p | p.1 3 ≠ 0 ∨ (-3 / 5 < p.1 2 ∧ p.1 2 < 0)}, {p | p.1 3 ≠ 0 ∨ 0 < p.1 2},
    {p | p.1 3 ≠ 0 ∨ p.1 2 < -3 / 5}]

/-- The functions of the three regions: the letter on one side of the wall, the unit on the
other. -/
def wallValue : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → HeisenbergInt :=
  ![fun _ => 1, fun p => if 0 < p.1 3 then ⟨1, 0, 0⟩ else 1,
    fun p => if p.1 3 < 0 then ⟨0, 1, 0⟩ else 1]

/-- The coordinates of a point are continuous. -/
theorem continuous_coord (j : Fin 4) :
    Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 j :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val

/-- The three regions are open. -/
theorem isOpen_wallRegion (i : Fin 3) : IsOpen (wallRegion i) := by
  have h3 : IsOpen {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | p.1 3 ≠ 0} :=
    isOpen_ne_fun (continuous_coord 3) continuous_const
  fin_cases i
  exacts [h3.union ((isOpen_lt continuous_const (continuous_coord 2)).inter
      (isOpen_lt (continuous_coord 2) continuous_const)),
    h3.union (isOpen_lt continuous_const (continuous_coord 2)),
    h3.union (isOpen_lt (continuous_coord 2) continuous_const)]

/-- A function of the regions is locally constant off `x₃ = 0`. -/
theorem eventually_wallValue_eq {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p.1 3 ≠ 0)
    (i : Fin 3) : ∀ᶠ q in 𝓝 p, wallValue i q = wallValue i p := by
  rcases lt_or_gt_of_ne hp with h | h
  · filter_upwards [(isOpen_lt (continuous_coord 3) continuous_const).mem_nhds h] with q hq
    fin_cases i <;> simp [wallValue, h, hq, h.le.not_gt, (le_of_lt hq).not_gt]
  · filter_upwards [(isOpen_lt continuous_const (continuous_coord 3)).mem_nhds h] with q hq
    fin_cases i <;> simp [wallValue, h, hq, h.le.not_gt, (le_of_lt hq).not_gt]

/-- **The cocycle of the first two components**: inside a region it is the increment of the
function of the region. -/
theorem exists_isCocycleOn_offCircles :
    ∃ Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → HeisenbergInt,
      IsCocycleOn offCircles Ψ ∧ ∀ i {a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
        (γ : Path a b), (∀ t, γ t ∈ wallRegion i) →
          Ψ _ _ γ = (wallValue i a)⁻¹ * wallValue i b := by
  obtain ⟨Ψ, h1, h2⟩ := exists_isCocycleOn_iUnion isOpen_wallRegion wallValue fun i j p hp => by
    rcases eq_or_ne i j with rfl | hij
    · exact Eventually.of_forall fun q => by simp
    · have h3 : p.1 3 ≠ 0 := by
        intro h0
        obtain ⟨hi, hj⟩ := hp
        fin_cases i <;> fin_cases j <;> simp [wallRegion, h0] at hij hi hj <;> linarith
      filter_upwards [eventually_wallValue_eq h3 i, eventually_wallValue_eq h3 j] with q h h'
      rw [h, h']
  refine ⟨Ψ, h1.mono fun p hp => ?_, h2⟩
  rw [mem_iUnion]
  rcases hp with h | ⟨h0, h35⟩
  · exact ⟨0, Or.inl h⟩
  rcases lt_or_gt_of_ne h0 with h | h
  · rcases lt_or_gt_of_ne h35 with h' | h'
    · exact ⟨2, Or.inr h'⟩
    · exact ⟨0, Or.inr ⟨h', h⟩⟩
  · exact ⟨1, Or.inr h⟩

variable {Ψ : ∀ a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Path a b → HeisenbergInt}
  (hΨ : IsCocycleOn offCircles Ψ)
  (hΨi : ∀ i {a b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (γ : Path a b),
    (∀ t, γ t ∈ wallRegion i) → Ψ _ _ γ = (wallValue i a)⁻¹ * wallValue i b)
  {F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

include hΨ hΨi

/-- A coordinate that marks the side of one wall is, along a curve, the count of the turns of a
plane coordinate around the origin: the wall is where that is positive and real. -/
theorem toAdd_segOn_eq_ceil (κ : HeisenbergInt →* Multiplicative ℤ) (j : Fin 3)
    (W : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ)
    (hκ : ∀ i p, Multiplicative.toAdd (κ (wallValue i p)) =
      if i = j ∧ 0 < (W p).im then 1 else 0)
    (hsign : ∀ i, ∀ p ∈ wallRegion i, (W p).im = 0 →
      if i = j then 0 < (W p).re else (W p).re < 0)
    (hF : Continuous F) (hFU : ∀ t, F t ∈ offCircles) {Θ : ℝ → ℝ} (hΘ : Continuous Θ)
    (hW : ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ W (F t) = ρ * Complex.exp (Θ t * Complex.I)) (a b : ℝ) :
    Multiplicative.toAdd (κ (segOn Ψ F a b)) = ⌈Θ b / (2 * π)⌉ - ⌈Θ a / (2 * π)⌉ := by
  have hsin : ∀ t, ((0 < (W (F t)).im ↔ 0 < Real.sin (Θ t)) ∧
      ((W (F t)).im = 0 ↔ Real.sin (Θ t) = 0)) ∧
      ((0 < (W (F t)).re ↔ 0 < Real.cos (Θ t)) ∧
      ((W (F t)).re < 0 ↔ Real.cos (Θ t) < 0)) := by
    intro t
    obtain ⟨ρ, hρ, e⟩ := hW t
    rw [e]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨⟨mul_pos_iff_of_pos_left hρ, mul_eq_zero_iff_left hρ.ne'⟩,
      mul_pos_iff_of_pos_left hρ, ⟨fun h => neg_of_mul_neg_right h hρ.le, fun h => mul_neg_of_pos_of_neg hρ h⟩⟩
  have hcover : ∀ p ∈ offCircles, ∃ i, p ∈ wallRegion i := by
    intro p hp
    rcases hp with h | ⟨h0, h35⟩
    · exact ⟨0, Or.inl h⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · rcases lt_or_gt_of_ne h35 with h' | h'
      · exact ⟨2, Or.inr h'⟩
      · exact ⟨0, Or.inr ⟨h', h⟩⟩
    · exact ⟨1, Or.inr h⟩
  have key := (hΨ.map_hom κ).segOn_eq_of_locally hF hFU
    (fun t => Multiplicative.ofAdd ⌈Θ t / (2 * π)⌉) (fun t => ?_) a b
  · rw [← segOn_map_hom, key, toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd]
    ring
  obtain ⟨i, hi⟩ := hcover _ (hFU t)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhds_iff.1 (((isOpen_wallRegion i).preimage hF).mem_nhds hi)
  have hceil : ∀ᶠ u in 𝓝 t, ⌈Θ u / (2 * π)⌉ - ⌈Θ t / (2 * π)⌉ =
      (if i = j ∧ 0 < (W (F u)).im then 1 else 0) -
        (if i = j ∧ 0 < (W (F t)).im then 1 else 0) := by
    obtain ⟨⟨ht1, ht2⟩, ht3, ht4⟩ := hsin t
    obtain ⟨hc1, hc2⟩ := Real.eventually_ceil_div_two_pi (Θ t)
    by_cases hwall : Real.sin (Θ t) = 0 ∧ 0 < Real.cos (Θ t)
    · have hij : i = j := by
        by_contra hij
        have := hsign i _ hi (ht2.2 hwall.1)
        rw [if_neg hij] at this
        linarith [ht4.1 this, hwall.2]
      filter_upwards [hΘ.continuousAt.eventually (hc2 hwall.1 hwall.2)] with u hu
      rw [hu]
      simp [hij, (hsin u).1.1, ht1, hwall.1]
    · by_cases hij : i = j
      · subst hij
        have hne : Real.sin (Θ t) ≠ 0 := fun h0 => hwall ⟨h0, ht3.1 (by
          simpa using hsign i _ hi (ht2.2 h0))⟩
        have hsame : ∀ᶠ u in 𝓝 t, (0 < Real.sin (Θ u) ↔ 0 < Real.sin (Θ t)) := by
          rcases lt_or_gt_of_ne hne with h | h
          · filter_upwards [(Real.continuous_sin.comp hΘ).continuousAt.eventually
              (eventually_lt_nhds h)] with u hu
            exact iff_of_false (not_lt.2 hu.le) (not_lt.2 h.le)
          · filter_upwards [(Real.continuous_sin.comp hΘ).continuousAt.eventually
              (eventually_gt_nhds h)] with u hu
            exact iff_of_true hu h
        filter_upwards [hΘ.continuousAt.eventually (hc1 hwall), hsame] with u hu hu'
        simp [hu, (hsin u).1.1, ht1, hu']
      · filter_upwards [hΘ.continuousAt.eventually (hc1 hwall)] with u hu
        simp [hu, hij]
  filter_upwards [Metric.ball_mem_nhds t hε, hceil] with u hu hu'
  rw [segOn_map_hom, segOn_eq_increment (fun γ h => hΨi i γ h) hF.continuousOn fun x hx =>
    hball ((convex_ball t ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu hx)]
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, _root_.map_mul, _root_.map_inv, toAdd_mul,
    toAdd_inv, hκ, hκ]
  linarith

/-- On a closed curve a coordinate that marks the side of one wall is the degree of the angle of a
plane coordinate. -/
theorem toAdd_segOn_eq_degree (κ : HeisenbergInt →* Multiplicative ℤ) (j : Fin 3)
    (W : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ)
    (hκ : ∀ i p, Multiplicative.toAdd (κ (wallValue i p)) =
      if i = j ∧ 0 < (W p).im then 1 else 0)
    (hsign : ∀ i, ∀ p ∈ wallRegion i, (W p).im = 0 →
      if i = j then 0 < (W p).re else (W p).re < 0)
    (hF : Continuous F) (hFU : ∀ t, F t ∈ offCircles) (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (c : ℝ) (hW : ∀ t, ∃ ρ : ℝ, 0 < ρ ∧ W (F t) = ρ * Complex.exp (c * Complex.I) *
      ⟨(G (Circle.exp t)).1.1 2, (G (Circle.exp t)).1.1 3⟩) :
    Multiplicative.toAdd (κ (segOn Ψ F 0 (2 * π))) = Circle.degree (Sphere3.toCircle.comp G) := by
  obtain ⟨L, hL⟩ := Circle.exists_lift (Sphere3.toCircle.comp G)
  rw [toAdd_segOn_eq_ceil hΨ hΨi κ j W hκ hsign hF hFU (Θ := fun t => c + L t) (by fun_prop)
    (fun t => ?_) 0 (2 * π)]
  · have h := Circle.lift_add_two_pi L.continuous hL 0
    rw [zero_add] at h
    rw [h, ← add_assoc, add_div, mul_div_assoc, div_self (by positivity), mul_one,
      Int.ceil_add_intCast, add_sub_cancel_left]
  obtain ⟨ρ, hρ, e⟩ := hW t
  refine ⟨ρ * Sphere3.radius (G (Circle.exp t)), mul_pos hρ (Sphere3.radius_pos _), ?_⟩
  rw [e, Sphere3.coord_eq_radius_mul_toCircle, show Sphere3.toCircle (G (Circle.exp t)) =
    Circle.exp (L t) from (hL t).symm, Circle.coe_exp]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- The first coordinate of the value on a closed curve is the winding number around the first
component. -/
theorem segOn_fst_eq_degree (hF : Continuous F) (hFU : ∀ t, F t ∈ offCircles)
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ))) (hG : ∀ t, ∃ ρ : ℝ, 0 < ρ ∧
      (F t).1 2 = ρ * (G (Circle.exp t)).1.1 2 ∧ (F t).1 3 = ρ * (G (Circle.exp t)).1.1 3) :
    (segOn Ψ F 0 (2 * π)).a = Circle.degree (Sphere3.toCircle.comp G) := by
  refine toAdd_segOn_eq_degree hΨ hΨi HeisenbergInt.fstHom 1 (fun p => ⟨p.1 2, p.1 3⟩)
    (fun i p => ?_) (fun i p hp him => ?_) hF hFU G 0 fun t => ?_
  · fin_cases i <;> simp [wallValue, HeisenbergInt.fstHom] <;> (try split_ifs) <;>
      simp [HeisenbergInt.one_a]
  · simp only at him ⊢
    fin_cases i <;> simp [wallRegion, him] at hp ⊢ <;> linarith
  · obtain ⟨ρ, hρ, e2, e3⟩ := hG t
    refine ⟨ρ, hρ, ?_⟩
    apply Complex.ext <;> simp [e2, e3]

/-- The second coordinate of the value on a closed curve is the winding number around the second
component, seen by a map that carries it to the great circle. -/
theorem segOn_snd_eq_degree (hF : Continuous F) (hFU : ∀ t, F t ∈ offCircles)
    (G : C(Circle, ↥(Sphere3.greatCircleᶜ))) (hG : ∀ t, ∃ ρ : ℝ, 0 < ρ ∧
      3 / 4 + 5 / 4 * (F t).1 2 = ρ * (G (Circle.exp t)).1.1 2 ∧
      (F t).1 3 = ρ * (G (Circle.exp t)).1.1 3) :
    (segOn Ψ F 0 (2 * π)).b = Circle.degree (Sphere3.toCircle.comp G) := by
  refine toAdd_segOn_eq_degree hΨ hΨi HeisenbergInt.sndHom 2
    (fun p => -⟨3 / 4 + 5 / 4 * p.1 2, p.1 3⟩) (fun i p => ?_) (fun i p hp him => ?_) hF hFU G π
    fun t => ?_
  · fin_cases i <;> simp [wallValue, HeisenbergInt.sndHom] <;> (try split_ifs) <;>
      simp [HeisenbergInt.one_b]
  · simp only [Complex.neg_im, neg_eq_zero] at him
    simp only [Complex.neg_re]
    fin_cases i <;> simp [wallRegion, him] at hp ⊢ <;> linarith
  · obtain ⟨ρ, hρ, e2, e3⟩ := hG t
    refine ⟨ρ, hρ, ?_⟩
    rw [Complex.exp_pi_mul_I]
    apply Complex.ext <;> simp [e2, e3]

/-- **The value on a period of the third component** is the commutator of the two letters. -/
theorem segOn_link_two : segOn Ψ (link 2) 0 (2 * π) = ⟨0, 0, 1⟩ := by
  have hp := Real.pi_pos
  have hc : Continuous (link 2) :=
    ((contDiff_curve 2).continuous.subtype_mk (curve_mem_sphere 2) :)
  have hch : ∀ x y z, segOn Ψ (link 2) x y * segOn Ψ (link 2) y z = segOn Ψ (link 2) x z :=
    fun x y z => hΨ.segOn_mul_segOn ordConnected_univ hc.continuousOn
      (fun t _ => link_two_mem_offCircles t) trivial trivial trivial
  -- a segment about one crossing lies in the region of that crossing
  have hseg : ∀ (r : Fin 3) (k : ℤ) {a b : ℝ}, (k - 1) * π / 3 < a → a ≤ b →
      b < (k + 1) * π / 3 → (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 3 = 0 →
        x.1 2 = height 2 (k * π / 3) → x ∈ wallRegion r) →
      segOn Ψ (link 2) a b = (wallValue r (link 2 a))⁻¹ * wallValue r (link 2 b) := by
    intro r k a b ha hab hb hr
    refine segOn_eq_increment (fun γ h => hΨi r γ h) hc.continuousOn fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    by_cases h3 : (link 2 t).1 3 = 0
    · refine hr _ h3 ?_
      have h' : Real.sin (3 * t) = 0 := by
        have h'' : Real.sin (3 * t) / 10 = 0 := h3
        linarith
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h'
      have hn1 : ((n : ℝ) < k + 1) ∧ ((k : ℝ) - 1 < n) := by
        constructor <;> by_contra hcon <;> nlinarith [ht.1, ht.2]
      obtain rfl : n = k := by
        have h1 : n < k + 1 := by exact_mod_cast hn1.1
        have h2 : k - 1 < n := by exact_mod_cast hn1.2
        omega
      rw [show t = (n : ℝ) * π / 3 by linarith]
      rfl
    · fin_cases r <;> exact Or.inl h3
  obtain ⟨b1, b2⟩ := sqrt_three_bounds
  have hgap : ∀ k : ℤ, k % 3 = 2 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 3 = 0 →
      x.1 2 = height 2 (k * π / 3) → x ∈ wallRegion 0 := by
    intro k hk x _ h2
    rw [height_crossing] at h2
    simp [hk] at h2
    exact Or.inr ⟨by rw [h2]; norm_num, by rw [h2]; norm_num⟩
  have hfirst : ∀ k : ℤ, k % 3 = 0 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 3 = 0 →
      x.1 2 = height 2 (k * π / 3) → x ∈ wallRegion 1 := by
    intro k hk x _ h2
    rw [height_crossing] at h2
    simp [hk] at h2
    exact Or.inr (by rw [h2]; simp; linarith)
  have hsecond : ∀ k : ℤ, k % 3 = 1 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x.1 3 = 0 →
      x.1 2 = height 2 (k * π / 3) → x ∈ wallRegion 2 := by
    intro k hk x _ h2
    rw [height_crossing] at h2
    simp [hk] at h2
    exact Or.inr (by rw [h2]; simp; linarith)
  -- the side of the third component between the crossings
  have hside : ∀ n : ℤ, (link 2 ((2 * n + 1) * π / 6)).1 3 = (-1) ^ n / 10 := by
    intro n
    show Real.sin (3 * ((2 * n + 1) * π / 6)) / 10 = _
    rw [show 3 * ((2 * (n : ℝ) + 1) * π / 6) = π / 2 + n * π by ring, Real.sin_add_int_mul_pi,
      Real.sin_pi_div_two, mul_one]
  have h0 : (link 2 0).1 3 = 0 := by
    show Real.sin (3 * 0) / 10 = 0
    simp
  have h7 : (link 2 (2 * π)).1 3 = 0 := by
    show Real.sin (3 * (2 * π)) / 10 = 0
    rw [show 3 * (2 * π) = ((6 : ℤ) : ℝ) * π by push_cast; ring, Real.sin_int_mul_pi, zero_div]
  rw [← hch 0 ((2 * (0 : ℤ) + 1) * π / 6), ← hch _ ((2 * (1 : ℤ) + 1) * π / 6) (2 * π),
    ← hch _ ((2 * (2 : ℤ) + 1) * π / 6) (2 * π), ← hch _ ((2 * (3 : ℤ) + 1) * π / 6) (2 * π),
    ← hch _ ((2 * (4 : ℤ) + 1) * π / 6) (2 * π), ← hch _ ((2 * (5 : ℤ) + 1) * π / 6) (2 * π),
    hseg 1 0 ?_ ?_ ?_ (hfirst 0 rfl), hseg 2 1 ?_ ?_ ?_ (hsecond 1 rfl),
    hseg 0 2 ?_ ?_ ?_ (hgap 2 rfl), hseg 1 3 ?_ ?_ ?_ (hfirst 3 rfl),
    hseg 2 4 ?_ ?_ ?_ (hsecond 4 rfl), hseg 0 5 ?_ ?_ ?_ (hgap 5 rfl),
    hseg 1 6 ?_ ?_ ?_ (hfirst 6 rfl)]
  · simp only [wallValue, Matrix.cons_val, hside, h0, h7]
    norm_num [zpow_ofNat]
    rfl
  all_goals (push_cast; linarith)

end Knot.CommutatorLink
