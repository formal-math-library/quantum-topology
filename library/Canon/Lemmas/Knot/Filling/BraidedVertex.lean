/-
Vertices of counterclockwise polygons with fillings, continued by rays.
-/
import Canon.Lemmas.Braid.PointFamily.Quasipositive
import Canon.Lemmas.Knot.Filling.BraidedHalfTurn

/-!
# Vertices

At a vertex between two counterclockwise segments a filling together with the rays has at most
two points over small circles.  One of two points is the ray on the part of the circle outside
the polygon and both are points of the filling inside, where they lie above and below the vertex;
so their difference makes a half turn.

* `Knot.Filling.IsFilling.halfTurnAt_vertex`: the half turn at a vertex.
-/

open Topology PolyLink Filter Set Braid Function
open scoped Real

noncomputable section

namespace Knot.Filling

variable {m : ℕ} {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {r z : Fin (m + 1) → ℝ → ℝ}

/-- A vector that turns counterclockwise from `w` has its direction within half a turn after that
of `w`. -/
theorem exists_direction {w u : ℂ} (h : 0 < w.re * u.im - w.im * u.re) :
    ∃ φ ∈ Ioo w.arg (w.arg + π), u.re = ‖u‖ * Real.cos φ ∧ u.im = ‖u‖ * Real.sin φ := by
  have hw : w ≠ 0 := fun e => by simp [e] at h
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set q := u * Complex.exp (-(w.arg * Complex.I)) with hq
  have him : 0 < q.im := by
    have e : q.im * ‖w‖ = w.re * u.im - w.im * u.re := by
      rw [hq, ← neg_mul, ← Complex.ofReal_neg, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      linear_combination u.im * Complex.norm_mul_cos_arg w - u.re * Complex.norm_mul_sin_arg w
    exact pos_of_mul_pos_left (e ▸ h) hn.le
  refine ⟨angleNear w.arg u, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 : 0 < q.arg := (Complex.arg_nonneg_iff.2 him.le).lt_of_ne' fun e => him.ne'
      (Complex.arg_eq_zero_iff.1 e).2
    simp only [angleNear, ← hq]
    linarith
  · have h0 : q.arg < π := Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
    simp only [angleNear, ← hq]
    linarith
  · conv_lhs => rw [polar_angleNear w.arg u]
    simp [Complex.exp_ofReal_mul_I_re]
  · conv_lhs => rw [polar_angleNear w.arg u]
    simp [Complex.exp_ofReal_mul_I_im]

/-- Where a function does not vanish it keeps its sign. -/
theorem pos_of_ne_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hne : ∀ x ∈ Icc a b, f x ≠ 0) (ha : 0 < f a) {x : ℝ} (hx : x ∈ Icc a b) : 0 < f x := by
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := isPreconnected_Icc.intermediate_value hx ⟨le_rfl, hx.1.trans hx.2⟩ hf
    ⟨not_lt.1 hle, ha.le⟩
  exact hne y hy hy0

/-- The ray at a vertex on the two sides. -/
theorem eventually_back_mem (h : IsStrands (carrier E) r z) (hoff : ∀ X ∈ carrier E, proj X ≠ 0)
    {A v B : R3} (hv : v ∈ carrier E) (hA : 0 < cross2 A v)
    (hloc : ∀ᶠ Y in 𝓝 v, Y ∈ carrier E → Y ∈ segment ℝ A v ∪ segment ℝ v B)
    {a : Fin (m + 1)} (ha : rayPoint r z a (proj v).arg (proj v) = (lift v).2)
    (hB : 0 < cross2 v B) :
    ∀ᶠ w in 𝓝 (proj v),
      (0 ≤ (proj v).re * w.im - (proj v).im * w.re →
        back (w, rayPoint r z a (proj v).arg w) ∈ segment ℝ v B) ∧
      ((proj v).re * w.im - (proj v).im * w.re ≤ 0 →
        back (w, rayPoint r z a (proj v).arg w) ∈ segment ℝ A v) := by
  set F := rayPoint r z a (proj v).arg with hF
  have hw₀ : proj v ≠ 0 := hoff v hv
  have hslit : proj v * Complex.exp (-((proj v).arg * Complex.I)) ∈ Complex.slitPlane := by
    conv => enter [2, 1]; rw [← Complex.norm_mul_exp_arg_mul_I (proj v)]
    exact mul_exp_mem_slitPlane (norm_pos_iff.2 hw₀)
  have hc : ContinuousAt (fun w => back (w, F w)) (proj v) :=
    continuous_back.continuousAt.comp (f := fun w => (w, F w))
      (continuousAt_id.prodMk (continuousAt_rayPoint h a hslit))
  have h0 : back (proj v, F (proj v)) = v := by
    rw [ha]
    exact (back_of_im_eq_zero (x := lift v) (lift_snd_im v)).trans (drop_lift v)
  filter_upwards [hc.eventually (show ∀ᶠ Y in 𝓝 (back (proj v, F (proj v))),
      Y ∈ carrier E → Y ∈ segment ℝ A v ∪ segment ℝ v B by rw [h0]; exact hloc),
    isOpen_ne.mem_nhds hw₀] with w hw hwne
  have hmem := hw (back_rayPoint_mem h a _ hwne)
  -- the side of the foot of the ray
  have hcross : cross2 v (back (w, F w)) =
      Real.exp (F w).im * ((proj v).re * w.im - (proj v).im * w.re) := by
    simp [cross2, back, proj, Complex.exp_ofReal_re]
    ring
  have hexp := Real.exp_pos (F w).im
  constructor
  · intro hside
    rcases hmem with hm | hm
    · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff.1 hm
      have h1 : cross2 v (back (w, F w)) = -(1 - t) * cross2 A v := by
        rw [ht]
        simp [cross2]
        ring
      have h2 : t = 1 := by nlinarith [mul_nonneg hexp.le hside]
      subst h2
      rw [ht, one_smul, add_sub_cancel]
      exact left_mem_segment ℝ v B
    · exact hm
  · intro hside
    rcases hmem with hm | hm
    · exact hm
    · obtain ⟨t, ht0, ht1, ht⟩ := mem_segment_iff.1 hm
      have h1 : cross2 v (back (w, F w)) = t * cross2 v B := by
        rw [ht]
        simp [cross2]
        ring
      have h2 : t = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hexp.le hside]
      subst h2
      rw [ht, zero_smul, add_zero]
      exact right_mem_segment ℝ A v

/-- The sign of the fourth coordinate from the side. -/
theorem side_iff {g c s : ℝ} (hc : 0 < c) (h : s = (1 - Real.exp (-g)) * c) :
    (0 ≤ s ↔ 0 ≤ g) ∧ (s ≤ 0 ↔ g ≤ 0) := by
  subst h
  refine ⟨⟨fun hs => ?_, fun hg => ?_⟩, ⟨fun hs => ?_, fun hg => ?_⟩⟩
  · have := nonneg_of_mul_nonneg_left hs hc
    rw [sub_nonneg, Real.exp_le_one_iff] at this
    linarith
  · exact mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hg))) hc.le
  · have := nonpos_of_mul_nonpos_left hs hc
    rw [sub_nonpos, Real.one_le_exp_iff] at this
    linarith
  · exact mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (Real.one_le_exp (neg_nonneg.2 hg))) hc.le

/-- Two points near a vertex of a ray and a filling, the first of them the ray over the outgoing
segment, make a half turn. -/
theorem exists_log_of_vertex {φo φi v₂ : ℝ} (hφ : φo ≤ φi) (hφ' : φi ≤ φo + 2 * π)
    {a b F : ℝ → ℂ} (hac : Continuous a) (hbc : Continuous b) (hne : ∀ θ, a θ ≠ b θ)
    (hper : ∀ θ, a (θ + 2 * π) = a θ ∧ b (θ + 2 * π) = b θ ∨
      a (θ + 2 * π) = b θ ∧ b (θ + 2 * π) = a θ)
    (hupper : ∀ θ ∈ Icc φo φi, ((a θ).re - v₂) * ((b θ).re - v₂) < 0)
    (hlower : ∀ θ ∈ Icc φi (φo + 2 * π), (F θ).im ≤ 0 ∧
      (a θ = F θ ∧ (F θ).im < (b θ).im ∨ b θ = F θ ∧ (F θ).im < (a θ).im))
    (hstart : b φo = F φo) (hFo : v₂ < (F φo).re) (hFi : (F φi).re < v₂)
    (him : (b φo).im < (a φo).im) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ θ, Complex.exp (L θ) = b θ - a θ) ∧
      ∀ θ, L (θ + 2 * π) = L θ + π * Complex.I := by
  have hre : ∀ θ ∈ Icc φo φi, 0 < (b θ - a θ).re := fun θ hθ => by
    refine pos_of_ne_zero_on_Icc (f := fun θ => (b θ - a θ).re)
      (Complex.continuous_re.comp (hbc.sub hac)).continuousOn (fun x hx h0 => ?_) ?_ hθ
    · simp only [Complex.sub_re, sub_eq_zero] at h0
      have := hupper x hx
      rw [h0] at this
      exact this.not_ge (mul_self_nonneg _)
    · have h1 := hupper φo ⟨le_rfl, hφ⟩
      rw [hstart] at h1
      simp only [Complex.sub_re, hstart]
      nlinarith
  have himag : ∀ θ ∈ Icc φi (φo + 2 * π), 0 < (b θ - a θ).im := fun θ hθ => by
    refine pos_of_ne_zero_on_Icc (f := fun θ => (b θ - a θ).im)
      (Complex.continuous_im.comp (hbc.sub hac)).continuousOn (fun x hx h0 => ?_) ?_ hθ
    · simp only [Complex.sub_im, sub_eq_zero] at h0
      rcases (hlower x hx).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1] at e2
        linarith
      · rw [← e1] at e2
        linarith
    · have h1 := hre φi ⟨hφ, le_rfl⟩
      simp only [Complex.sub_re] at h1
      simp only [Complex.sub_im]
      rcases (hlower φi ⟨le_rfl, hφ'⟩).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1] at e2
        linarith
      · have h2 := hupper φi ⟨hφ, le_rfl⟩
        rw [← e1] at hFi
        nlinarith
  have hswap : ∀ θ, a (θ + 2 * π) = b θ ∧ b (θ + 2 * π) = a θ := by
    -- otherwise the ray would be the higher point on the outgoing segment
    have h1 : a (φo + 2 * π) = b φo ∧ b (φo + 2 * π) = a φo := by
      refine (hper φo).resolve_left fun h => ?_
      have h2 := himag (φo + 2 * π) ⟨hφ', le_rfl⟩
      rw [h.1, h.2, Complex.sub_im] at h2
      linarith
    have hW : ∀ θ, b (θ + 2 * π) - a (θ + 2 * π) = b θ - a θ ∨
        b (θ + 2 * π) - a (θ + 2 * π) = -(b θ - a θ) := fun θ => by
      rcases hper θ with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Or.inl (by rw [e1, e2])
      · exact Or.inr (by rw [e1, e2, neg_sub])
    set f : ℝ → ℂ := fun θ => (b (θ + 2 * π) - a (θ + 2 * π)) / (b θ - a θ) with hf
    have hd : ∀ θ, b θ - a θ ≠ 0 := fun θ => sub_ne_zero.2 (hne θ).symm
    have hfc : Continuous f := ((hbc.comp (continuous_add_const _)).sub
      (hac.comp (continuous_add_const _))).div₀ (hbc.sub hac) hd
    have hfval : ∀ θ, f θ ∈ ({1, -1} : Set ℂ) := fun θ => by
      rcases hW θ with e | e
      · exact Or.inl (by simp [hf, e, hd θ])
      · exact Or.inr (by rw [mem_singleton_iff]; simp only [hf, e, neg_div, div_self (hd θ)])
    have hconst : ∀ θ, f θ = f φo := fun θ =>
      isPreconnected_univ.constant_of_mapsTo (T := ({1, -1} : Set ℂ))
        (Set.toFinite ({1, -1} : Set ℂ)).isDiscrete hfc.continuousOn (fun x _ => hfval x)
        (mem_univ θ) (mem_univ φo)
    intro θ
    refine (hper θ).resolve_left fun h => ?_
    have e1 : f θ = 1 := by simp [hf, h.1, h.2, hd θ]
    have e2 : f φo = -1 := by
      simp only [hf, h1.1, h1.2]
      rw [← neg_sub (b φo) (a φo), neg_div, div_self (hd φo)]
    rw [hconst θ, e2] at e1
    norm_num at e1
  refine exists_log_add_pi_I (W := fun θ => b θ - a θ) (hbc.sub hac)
    (fun θ => sub_ne_zero.2 (hne θ).symm) (fun θ => by rw [(hswap θ).1, (hswap θ).2, neg_sub])
    (φ := φo) (fun θ hθ => ?_) (by rw [Complex.sub_im]; linarith)
  rw [Complex.mem_slitPlane_iff]
  rcases le_total θ φi with h | h
  · exact Or.inl (hre θ ⟨hθ.1, h⟩)
  · exact Or.inr (himag θ ⟨h, hθ.2⟩).ne'

/-- **Vertices.**  At a vertex between counterclockwise segments the filling with the rays makes
at most a half turn. -/
theorem IsFilling.halfTurnAt_vertex (hS : IsFilling E S) (h : IsStrands (carrier E) r z)
    (hoff : ∀ X ∈ carrier E, proj X ≠ 0) {A v B : R3} (hin : (A, v) ∈ E) (hout : (v, B) ∈ E)
    (hA : 0 < cross2 A v) (hB : 0 < cross2 v B)
    (hloc : ∀ᶠ Y in 𝓝 v, Y ∈ carrier E → Y ∈ segment ℝ A v ∪ segment ℝ v B) :
    HalfTurnAt (S ∪ rays (carrier E)) (lift v) := by
  have hv : v ∈ carrier E := mem_carrier.2 ⟨_, hout, left_mem_segment ℝ v B⟩
  set w₀ := proj v with hw₀def
  set φ₀ := w₀.arg with hφ₀
  have hw₀ : w₀ ≠ 0 := hoff v hv
  have hn₀ : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hpolar : (‖w₀‖ : ℂ) * Complex.exp (φ₀ * Complex.I) = w₀ := Complex.norm_mul_exp_arg_mul_I w₀
  -- the strand through the vertex
  obtain ⟨a₀, hra, hza⟩ := (h.mem_iff φ₀ ‖w₀‖ (v 2) hn₀).1 (by
    rw [cyl_eq_drop, hpolar]
    exact (drop_lift v).symm ▸ hv)
  set F := rayPoint r z a₀ φ₀ with hF
  have hang : angleNear φ₀ w₀ = φ₀ := by
    rw [← hpolar, angleNear_of_polar φ₀ hn₀ (by simp [Real.pi_pos, Real.pi_pos.le])]
  have hF0 : F w₀ = (lift v).2 := by
    refine Complex.ext ?_ ?_
    · rw [hF, rayPoint_re, hang, hza, lift_snd_re]
    · rw [hF, rayPoint_im, hang, hra, sub_self, lift_snd_im]
  have hslit : w₀ * Complex.exp (-(φ₀ * Complex.I)) ∈ Complex.slitPlane := by
    conv => enter [2, 1]; rw [← hpolar]
    exact mul_exp_mem_slitPlane hn₀
  have hFc : ContinuousAt F w₀ := continuousAt_rayPoint h a₀ hslit
  -- a neighbourhood in which there is only this ray
  obtain ⟨NG, hNG, hgerm⟩ := hS.germ (v, B) hout v (Or.inl rfl)
  have hrayonly : ∀ᶠ y in 𝓝 (lift v), y.1 ≠ 0 ∧ ∀ b, b ≠ a₀ → rayPoint r z b φ₀ y.1 ≠ y.2 := by
    refine ((continuous_fst.continuousAt (x := lift v)).eventually
      (isOpen_ne.mem_nhds hw₀)).and (eventually_all.2 fun b => ?_)
    by_cases hb : b = a₀
    · exact Eventually.of_forall fun y h' => absurd hb h'
    have h1 : ContinuousAt (fun y : ℂ × ℂ => rayPoint r z b φ₀ y.1 - y.2) (lift v) :=
      ((continuousAt_rayPoint h b hslit).comp (f := Prod.fst) (x := lift v)
        continuousAt_fst).sub continuousAt_snd
    filter_upwards [h1.eventually_ne (show rayPoint r z b φ₀ w₀ - (lift v).2 ≠ 0 from
      sub_ne_zero.2 fun e => hb (rayPoint_injective h φ₀ w₀ (e.trans hF0.symm)))] with y hy _
    exact sub_ne_zero.1 hy
  refine ⟨NG ∩ {y | y.1 ≠ 0 ∧ ∀ b, b ≠ a₀ → rayPoint r z b φ₀ y.1 ≠ y.2},
    inter_mem hNG hrayonly, fun p hp hpN => ?_, fun M hM hMN ε hε => ?_⟩
  · rcases hp with hpS | hpR
    · by_contra hne
      have h1 := (hgerm w₀ p (lift v).2 hpS hpN.1 (hS.lift_mem hv) (mem_of_mem_nhds hNG) hne).1
      simp at h1
    · obtain ⟨b, hb⟩ := ((mem_rays_iff h φ₀ hw₀ p).1 hpR).2
      obtain rfl : b = a₀ := by_contra fun hne => hpN.2.2 b hne hb.symm
      exact hb.trans hF0
  -- the small circle
  have hFM : ∀ᶠ w in 𝓝 w₀, (w, F w) ∈ M :=
    (continuousAt_id.prodMk hFc).preimage_mem_nhds (by rw [id, hF0]; exact hM)
  obtain ⟨R, hR, hball⟩ := exists_circle_subset
    ((eventually_back_mem h hoff hv hA hloc hF0 hB).and (hFM.and (isOpen_ne.mem_nhds hw₀))) hε
  set ρ := R / 2 with hρdef
  have hρ : 0 < ρ := half_pos hR.1
  refine ⟨ρ, ⟨hρ, (half_lt_self hR.1).trans_le hR.2⟩, fun k e hec hei her => ?_⟩
  set γ : ℝ → ℂ := circleMap w₀ ρ with hγ
  have hγall := fun θ => hball ρ ⟨hρ, half_lt_self hR.1⟩ θ
  have hγne : ∀ θ, γ θ ≠ w₀ := fun θ => circleMap_ne_center hρ.ne'
  set g : ℝ → ℂ := fun θ => F (γ θ) with hg
  -- directions of the two segments
  obtain ⟨φo, hφo, huo_re, huo_im⟩ := exists_direction (w := w₀) (u := proj B - w₀) (by
    simp [hw₀def, proj, cross2] at hB ⊢; linarith)
  obtain ⟨φa, hφa, hua_re, hua_im⟩ := exists_direction (w := w₀) (u := w₀ - proj A) (by
    simp [hw₀def, proj, cross2] at hA ⊢; linarith)
  have hcirc : ∀ θ, (γ θ).re = w₀.re + ρ * Real.cos θ ∧ (γ θ).im = w₀.im + ρ * Real.sin θ :=
    fun θ => ⟨circleMap_re_eq _ _ _, circleMap_im_eq _ _ _⟩
  have hside : ∀ θ, w₀.re * (γ θ).im - w₀.im * (γ θ).re = ρ * ‖w₀‖ * Real.sin (θ - φ₀) :=
    fun θ => by
      rw [(hcirc θ).1, (hcirc θ).2, Real.sin_sub]
      linear_combination (-(ρ * Real.sin θ)) * Complex.norm_mul_cos_arg w₀ +
        ρ * Real.cos θ * Complex.norm_mul_sin_arg w₀
  have hareaB : ∀ θ, area2 v B (drop (γ θ, 0)) = ρ * ‖proj B - w₀‖ * Real.sin (θ - φo) :=
    fun θ => by
      have e1 : B 0 - v 0 = ‖proj B - w₀‖ * Real.cos φo := by rw [← huo_re]; rfl
      have e2 : B 1 - v 1 = ‖proj B - w₀‖ * Real.sin φo := by rw [← huo_im]; rfl
      simp only [area2, drop_zero, drop_one, (hcirc θ).1, (hcirc θ).2, e1, e2, Real.sin_sub]
      simp [hw₀def, proj]
      ring
  have hareaA : ∀ θ, area2 A v (drop (γ θ, 0)) = ρ * ‖w₀ - proj A‖ * Real.sin (θ - φa) :=
    fun θ => by
      have e1 : v 0 - A 0 = ‖w₀ - proj A‖ * Real.cos φa := by rw [← hua_re]; rfl
      have e2 : v 1 - A 1 = ‖w₀ - proj A‖ * Real.sin φa := by rw [← hua_im]; rfl
      simp only [area2, drop_zero, drop_one, (hcirc θ).1, (hcirc θ).2, Real.sin_sub]
      simp only [hw₀def, proj] at e1 e2 ⊢
      linear_combination ρ * Real.sin θ * e1 - ρ * Real.cos θ * e2
  have hnB : 0 < ρ * ‖proj B - w₀‖ := mul_pos hρ (norm_pos_iff.2 fun e => by
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hw₀def, proj, sub_eq_zero] at e1 e2
    simp [cross2, e1, e2] at hB
    nlinarith)
  have hnA : 0 < ρ * ‖w₀ - proj A‖ := mul_pos hρ (norm_pos_iff.2 fun e => by
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hw₀def, proj, sub_eq_zero] at e1 e2
    simp [cross2, e1, e2] at hA
    nlinarith)
  -- the two sides of the circle
  have hout' : ∀ θ, 0 ≤ Real.sin (θ - φ₀) →
      back (γ θ, g θ) ∈ segment ℝ v B ∧ (0 ≤ Real.sin (θ - φo) ↔ 0 ≤ (g θ).im) ∧
        (Real.sin (θ - φo) ≤ 0 ↔ (g θ).im ≤ 0) := fun θ hs => by
    have h1 := (hγall θ).1.1 (by rw [hside]; positivity)
    have h2 := side_iff hB (area2_drop_of_back_mem h1)
    rw [hareaB] at h2
    exact ⟨h1, (mul_nonneg_iff_of_pos_left hnB).symm.trans h2.1,
      (mul_nonpos_iff_pos_imp_nonpos.trans ⟨fun h => h.1 hnB, fun h => ⟨fun _ => h,
        fun _ => hnB.le⟩⟩).symm.trans h2.2⟩
  have hin' : ∀ θ, Real.sin (θ - φ₀) ≤ 0 →
      back (γ θ, g θ) ∈ segment ℝ A v ∧ (0 ≤ Real.sin (θ - φa) ↔ 0 ≤ (g θ).im) ∧
        (Real.sin (θ - φa) ≤ 0 ↔ (g θ).im ≤ 0) := fun θ hs => by
    have h1 := (hγall θ).1.2 (by
      rw [hside]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
    have h2 := side_iff hA (area2_drop_of_back_mem h1)
    rw [hareaA] at h2
    exact ⟨h1, (mul_nonneg_iff_of_pos_left hnA).symm.trans h2.1,
      (mul_nonpos_iff_pos_imp_nonpos.trans ⟨fun h => h.1 hnA, fun h => ⟨fun _ => h,
        fun _ => hnA.le⟩⟩).symm.trans h2.2⟩
  set φi := φa + π with hφi
  have hπ := Real.pi_pos
  have hφoi : φo ≤ φi := by linarith [hφo.2, hφa.1]
  have hnonneg : ∀ θ ∈ Icc φo φi, 0 ≤ (g θ).im := fun θ hθ => by
    rcases le_total θ (φ₀ + π) with hle | hle
    · exact (hout' θ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, hφo.1])
        (by linarith))).2.1.1 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hφo.1]))
    · refine (hin' θ ?_).2.1.1 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφa.2])
        (by linarith [hθ.2]))
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2, hφa.2])
        (by linarith)
  have hnonpos : ∀ θ ∈ Icc φi (φo + 2 * π), (g θ).im ≤ 0 := fun θ hθ => by
    rcases le_total θ (φ₀ + 2 * π) with hle | hle
    · refine (hin' θ ?_).2.2.1 ?_ <;> rw [← Real.sin_sub_two_pi] <;>
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hφa.1])
          (by linarith [hθ.1, hφa.1])
    · refine (hout' θ ?_).2.2.1 ?_
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2, hφo.2])
      · rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2])
          (by linarith [hφo.2])
  -- the points over the circle
  have hmem : ∀ θ c, (γ θ, e c θ) ∈ S ∪ rays (carrier E) ∧ (γ θ, e c θ) ∈ M := fun θ c =>
    (her θ).le (mem_range_self c)
  have hback : ∀ θ, back (γ θ, g θ) ∈ carrier E := fun θ =>
    back_rayPoint_mem h a₀ φ₀ (hγall θ).2.2
  have hray : ∀ θ c, (γ θ, e c θ) ∈ rays (carrier E) → e c θ = g θ := fun θ c hc => by
    obtain ⟨b, hb⟩ := ((mem_rays_iff h φ₀ (hγall θ).2.2 _).1 hc).2
    obtain rfl : b = a₀ := by_contra fun hne => (hMN (hmem θ c).2).2.2 b hne hb.symm
    exact hb
  have hzero : ∀ θ c, (γ θ, e c θ) ∈ S → (e c θ).im = 0 → e c θ = g θ := fun θ c hc h0 =>
    hray θ c ⟨h0.le, by rw [back_of_im_eq_zero (x := (γ θ, e c θ)) h0]; exact hS.drop_mem hc h0⟩
  have hinS : ∀ θ, 0 ≤ (g θ).im → ∀ c, (γ θ, e c θ) ∈ S := fun θ hθ c => by
    rcases (hmem θ c).1 with hc | hc
    · exact hc
    have e1 := hray θ c hc
    have e0 : (g θ).im = 0 := le_antisymm (e1 ▸ hc.1) hθ
    have h1 := hback θ
    rw [back_of_im_eq_zero (x := (γ θ, g θ)) e0] at h1
    have h2 := hS.lift_mem h1
    rw [lift_drop (x := (γ θ, g θ)) e0] at h2
    exact e1 ▸ h2
  have hprod : ∀ θ ∈ Icc φo φi, ∀ c d, c ≠ d →
      ((e c θ).re - v 2) * ((e d θ).re - v 2) < 0 ∧ Rises E v := fun θ hθ c d hcd =>
    hgerm (γ θ) _ _ (hinS θ (hnonneg θ hθ) c) (hMN (hmem θ c).2).1 (hinS θ (hnonneg θ hθ) d)
      (hMN (hmem θ d).2).1 fun he => hcd (hei θ he)
  have hk : k ≤ 2 := by
    by_contra hk
    have key := fun i j (hij : i ≠ j) => (hprod φo ⟨le_rfl, hφoi⟩ i j hij).1
    have h1 := key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have h2 := key ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
    have h3 := key ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
    nlinarith [mul_pos (mul_pos (neg_pos.2 h1) (neg_pos.2 h2)) (neg_pos.2 h3),
      mul_self_nonneg ((e ⟨0, by omega⟩ φo).re - v 2), mul_self_nonneg
        (((e ⟨0, by omega⟩ φo).re - v 2) * ((e ⟨1, by omega⟩ φo).re - v 2) *
          ((e ⟨2, by omega⟩ φo).re - v 2))]
  refine ⟨hk, ?_⟩
  -- two points
  have hlog : ∀ a b, a ≠ b → e b φo = g φo → ∃ L : ℝ → ℂ, Continuous L ∧
      (∀ θ, Complex.exp (L θ) = e b θ - e a θ) ∧
      ∀ θ, L (θ + 2 * π) = L θ + π * Complex.I := by
    intro a b hab hb
    have hrise := (hprod φo ⟨le_rfl, hφoi⟩ a b hab).2
    have hcases : ∀ c, c = a ∨ c = b := fun c => by
      by_contra hc
      simp only [not_or, Fin.ext_iff] at hc hab
      have := a.2
      have := b.2
      have := c.2
      omega
    have htop : (g φo).im = 0 := by
      refine le_antisymm ?_ (hnonneg φo ⟨le_rfl, hφoi⟩)
      exact (hout' φo (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφo.1])
        (by linarith [hφo.2]))).2.2.1 (by simp)
    have hbot : (g φi).im = 0 := le_antisymm (hnonpos φi ⟨le_rfl, by linarith [hφo.1, hφa.2]⟩)
      (hnonneg φi ⟨hφoi, le_rfl⟩)
    refine exists_log_of_vertex (F := g) (v₂ := v 2) hφoi (by linarith [hφo.1, hφa.2]) (hec a)
      (hec b) (fun θ he => hab (hei θ he)) (fun θ => ?_)
      (fun θ hθ => (hprod θ hθ a b hab).1)
      (fun θ hθ => ?_) hb ?_ ?_ ?_
    · have hr' : ∀ c, e c (θ + 2 * π) = e a θ ∨ e c (θ + 2 * π) = e b θ := fun c => by
        have h1 : e c (θ + 2 * π) ∈ range (e · θ) := by
          rw [her θ]
          show e c (θ + 2 * π) ∈
            {p | (circleMap w₀ ρ θ, p) ∈ S ∪ rays (carrier E) ∧ (circleMap w₀ ρ θ, p) ∈ M}
          rw [← periodic_circleMap w₀ ρ θ]
          exact (her (θ + 2 * π)).le (mem_range_self c)
        obtain ⟨d, hd⟩ := h1
        rcases hcases d with rfl | rfl
        · exact Or.inl hd.symm
        · exact Or.inr hd.symm
      rcases hr' a with ha' | ha' <;> rcases hr' b with hb' | hb'
      · exact absurd (hei _ (ha'.trans hb'.symm)) hab
      · exact Or.inl ⟨ha', hb'⟩
      · exact Or.inr ⟨ha', hb'⟩
      · exact absurd (hei _ (ha'.trans hb'.symm)) hab
    · have hle := hnonpos θ hθ
      refine ⟨hle, ?_⟩
      have hgM : g θ ∈ range (e · θ) := by
        rw [her θ]
        exact ⟨Or.inr ⟨hle, hback θ⟩, (hγall θ).2.1⟩
      have hhigh : ∀ c, e c θ ≠ g θ → (g θ).im < (e c θ).im := fun c hc => by
        have hcS : (γ θ, e c θ) ∈ S := (hmem θ c).1.resolve_right fun hR => hc (hray θ c hR)
        exact hle.trans_lt (lt_of_le_of_ne (hS.im_nonneg _ hcS) fun h0 =>
          hc (hzero θ c hcS h0.symm))
      obtain ⟨d, hd⟩ := hgM
      rcases hcases d with rfl | rfl
      · exact Or.inl ⟨hd, hhigh b fun he => hab (hei θ (hd.trans he.symm))⟩
      · exact Or.inr ⟨hd, hhigh a fun he => hab (hei θ (he.trans hd.symm))⟩
    · -- on the outgoing segment
      obtain ⟨h1, -, -⟩ := hout' φo (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφo.1])
        (by linarith [hφo.2]))
      rw [back_of_im_eq_zero (x := (γ φo, g φo)) htop] at h1
      obtain ⟨t, ht0, -, ht⟩ := mem_segment_iff.1 h1
      have ht0' : 0 < t := ht0.lt_of_ne fun e => by
        rw [← e, zero_smul, add_zero] at ht
        refine hγne φo ?_
        rw [hw₀def, ← ht]
        simp [proj]
      have e2 := congrArg (fun X : R3 => X 2) ht
      simp at e2
      nlinarith [hrise (v, B) hout (Or.inl rfl)]
    · -- on the incoming segment
      obtain ⟨h1, -, -⟩ := hin' φi (by
        rw [← Real.sin_sub_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hφa.2]) (by linarith [hφa.1]))
      rw [back_of_im_eq_zero (x := (γ φi, g φi)) hbot] at h1
      obtain ⟨t, -, ht1, ht⟩ := mem_segment_iff.1 h1
      have ht1' : t < 1 := ht1.lt_of_ne fun e => by
        rw [e, one_smul, add_sub_cancel] at ht
        refine hγne φi ?_
        rw [hw₀def, ← ht]
        simp [proj]
      have e2 := congrArg (fun X : R3 => X 2) ht
      simp at e2
      nlinarith [hrise (A, v) hin (Or.inr rfl)]
    · have haS := hinS φo (hnonneg φo ⟨le_rfl, hφoi⟩) a
      rw [hb, htop]
      exact lt_of_le_of_ne (hS.im_nonneg _ haS) fun h0 =>
        hab (hei φo ((hzero φo a haS h0.symm).trans hb.symm))
  intro a b hab
  have hgφ : g φo ∈ range (e · φo) := by
    rw [her φo]
    have h0 : (g φo).im ≤ 0 := (hout' φo (Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hφo.1]) (by linarith [hφo.2]))).2.2.1 (by simp)
    exact ⟨Or.inr ⟨h0, hback φo⟩, (hγall φo).2.1⟩
  obtain ⟨d, hd⟩ := hgφ
  have hd' : d = a ∨ d = b := by
    by_contra hc
    simp only [not_or, Fin.ext_iff] at hc hab
    have := a.2
    have := b.2
    have := d.2
    omega
  rcases hd' with rfl | rfl
  · obtain ⟨L, hLc, hL, hLper⟩ := hlog b d hab.symm hd
    refine ⟨fun θ => L θ + π * Complex.I, hLc.add continuous_const, fun θ => ?_,
      fun θ => congrArg (· + π * Complex.I) (hLper θ)⟩
    rw [Complex.exp_add, hL, Complex.exp_pi_mul_I, mul_neg_one, neg_sub]
  · exact hlog a d hab hd

end Knot.Filling
