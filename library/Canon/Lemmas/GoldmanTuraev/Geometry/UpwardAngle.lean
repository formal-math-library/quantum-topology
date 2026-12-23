/-
Angles measured with a cut along the upward direction.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.ZeroCount

/-!
# Angles with an upward cut

A vector has an angle in `[-3π/2, π/2]`, the upward vertical one having the two values `π/2` from
the right and `-3π/2` from the left.  Where the differences of two curves avoid the vertical
directions this gives the four angles along the boundary of a rectangle of parameters, so that the
signed number of zeros of the difference is read off at the corners.

## Main definitions and results

* `GoldmanTuraev.sideAngle`: the angle with an upward cut, seen from one side.
* `GoldmanTuraev.endsAngle`: the difference of the two angles at a corner.
* `GoldmanTuraev.sum_sign_eq_endsAngle`: the zeros in a rectangle read at its corners.
-/

open Set Filter Topology
open scoped Real ComplexConjugate
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

/-- A vector of the plane turned by a quarter turn, as a complex number. -/
def quarterTurn (w : EuclideanSpace ℝ (Fin 2)) : ℂ := ⟨-w 1, w 0⟩

theorem continuous_quarterTurn : Continuous quarterTurn := by
  have h : quarterTurn = fun w : EuclideanSpace ℝ (Fin 2) =>
      ((-w 1 : ℝ) : ℂ) + ((w 0 : ℝ) : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [quarterTurn]
  rw [h]
  fun_prop

theorem norm_quarterTurn (w : EuclideanSpace ℝ (Fin 2)) : ‖quarterTurn w‖ = ‖w‖ := by
  rw [Complex.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  congr 1
  simp [quarterTurn, Complex.normSq_apply]
  ring

/-- A vector points straight up. -/
def IsUp (w : EuclideanSpace ℝ (Fin 2)) : Prop := w 0 = 0 ∧ 0 < w 1

/-- The real number lies on the side: to the right for `true`, to the left for `false`. -/
def OnSide (right : Bool) (x : ℝ) : Prop := if right then 0 ≤ x else x ≤ 0

/-- The angle of a vector with a cut along the upward direction, seen from the right or from the
left. -/
def sideAngle (right : Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (if right then Complex.arg (quarterTurn w) else -Complex.arg (conj (quarterTurn w))) - π / 2

theorem sideAngle_eq_of_not_isUp {w : EuclideanSpace ℝ (Fin 2)} (h : ¬IsUp w) (b b' : Bool) :
    sideAngle b w = sideAngle b' w := by
  have hne : Complex.arg (quarterTurn w) ≠ π := fun e => h (by
    obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 e
    exact ⟨h2, by simpa [quarterTurn] using h1⟩)
  cases b <;> cases b' <;> simp [sideAngle, Complex.arg_conj, hne]

theorem eq_norm_smul_sideAngle (b : Bool) (w : EuclideanSpace ℝ (Fin 2)) :
    w = ‖w‖ • !₂[Real.cos (sideAngle b w), Real.sin (sideAngle b w)] := by
  set z := quarterTurn w with hz
  have key : ∀ a : ℝ, Real.cos a * ‖z‖ = z.re → Real.sin a * ‖z‖ = z.im →
      w = ‖w‖ • !₂[Real.cos (a - π / 2), Real.sin (a - π / 2)] := by
    intro a h1 h2
    rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, ← norm_quarterTurn w, ← hz]
    ext i
    fin_cases i
    · show w 0 = ‖z‖ * Real.sin a
      rw [mul_comm, h2]
      rfl
    · show w 1 = ‖z‖ * -Real.cos a
      rw [mul_neg, mul_comm, h1, hz]
      simp [quarterTurn]
  cases b
  · refine key (-Complex.arg (conj z)) ?_ ?_
    · rw [Real.cos_neg, mul_comm, ← Complex.norm_conj z, Complex.norm_mul_cos_arg,
        Complex.conj_re]
    · rw [Real.sin_neg, neg_mul, mul_comm, ← Complex.norm_conj z, Complex.norm_mul_sin_arg,
        Complex.conj_im, neg_neg]
  · exact key (Complex.arg z) (by rw [mul_comm, Complex.norm_mul_cos_arg])
      (by rw [mul_comm, Complex.norm_mul_sin_arg])

theorem sideAngle_smul (b : Bool) {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin 2)) :
    sideAngle b (c • w) = sideAngle b w := by
  have h : quarterTurn (c • w) = (c : ℂ) * quarterTurn w := by
    apply Complex.ext <;> simp [quarterTurn]
  cases b <;> simp [sideAngle, h, map_mul, Complex.arg_real_mul _ hc]

theorem continuousWithinAt_sideAngle (b : Bool) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ContinuousWithinAt (sideAngle b) {v | IsUp w → OnSide b (v 0)} w := by
  by_cases h : IsUp w
  · have hre : (quarterTurn w).re < 0 := by simpa [quarterTurn] using h.2
    have him : (quarterTurn w).im = 0 := h.1
    cases b
    · refine ((ContinuousWithinAt.comp (g := Complex.arg) (f := fun v => conj (quarterTurn v))
        (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using hre)
          (by simpa using him))
        (Complex.continuous_conj.comp continuous_quarterTurn).continuousWithinAt
          fun v hv => ?_).neg).sub continuousWithinAt_const
      simpa [quarterTurn, OnSide, h] using hv
    · refine ((Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre him).comp
        continuous_quarterTurn.continuousWithinAt fun v hv => ?_).sub continuousWithinAt_const
      simpa [quarterTurn, OnSide, h] using hv
  · have hz : quarterTurn w ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff_arg.2 ⟨fun e => h ?_, fun e => hw (norm_eq_zero.1 ?_)⟩
      · obtain ⟨h1, h2⟩ := Complex.arg_eq_pi_iff.1 e
        exact ⟨h2, by simpa [quarterTurn] using h1⟩
      · rw [← norm_quarterTurn, e, norm_zero]
    have hev : sideAngle b =ᶠ[𝓝 w] fun v => Complex.arg (quarterTurn v) - π / 2 := by
      filter_upwards [continuous_quarterTurn.continuousAt.preimage_mem_nhds
        (Complex.isOpen_slitPlane.mem_nhds hz)] with v hv
      rw [sideAngle_eq_of_not_isUp (fun hu => ?_) b true]
      · rfl
      · rcases hv with hv | hv
        · simp [quarterTurn] at hv; linarith [hu.2]
        · exact hv hu.1
    exact ((((Complex.continuousAt_arg hz).comp continuous_quarterTurn.continuousAt).sub
      continuousAt_const).congr_of_eventuallyEq hev).continuousWithinAt

/-- The difference of the angles of a vector and of its opposite, seen from two sides. -/
def endsAngle (sa sb : Bool) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sideAngle sa w - sideAngle sb (-w)

theorem endsAngle_smul (sa sb : Bool) {c : ℝ} (hc : 0 < c) (w : EuclideanSpace ℝ (Fin 2)) :
    endsAngle sa sb (c • w) = endsAngle sa sb w := by
  rw [endsAngle, ← smul_neg, sideAngle_smul _ hc, sideAngle_smul _ hc, endsAngle]

/-- The angles of opposite vectors differ by a half turn, in the direction of the abscissa. -/
theorem endsAngle_of_ne (sa sb : Bool) {w : EuclideanSpace ℝ (Fin 2)} (h : w 0 ≠ 0) :
    endsAngle sa sb w = π * ((SignType.sign (w 0) : ℤ) : ℝ) := by
  have hn : quarterTurn (-w) = -quarterTurn w := by apply Complex.ext <;> simp [quarterTurn]
  have e : sideAngle true w - sideAngle true (-w) = π * ((SignType.sign (w 0) : ℤ) : ℝ) := by
    rcases h.lt_or_gt with h' | h'
    · simp [sideAngle, hn, Complex.arg_neg_eq_arg_add_pi_iff.2 (Or.inl (show
        (quarterTurn w).im < 0 from h')), sign_neg h']
    · simp [sideAngle, hn, Complex.arg_neg_eq_arg_sub_pi_iff.2 (Or.inl (show
        0 < (quarterTurn w).im from h')), sign_pos h']
  rw [endsAngle, sideAngle_eq_of_not_isUp (fun hu => h hu.1) sa true,
    sideAngle_eq_of_not_isUp (fun hu => h (by simpa using hu.1)) sb true, e]

/-- For a vertical vector the half turn is in the direction given by the side of the upper
end. -/
theorem endsAngle_of_eq (sa sb : Bool) {w : EuclideanSpace ℝ (Fin 2)} (h : w 0 = 0)
    (h1 : w 1 ≠ 0) :
    endsAngle sa sb w = π * if 0 < w 1 then (if sa then 1 else -1) else (if sb then -1 else 1) := by
  have hn : ∀ v : EuclideanSpace ℝ (Fin 2), v 0 = 0 → quarterTurn v = ((-v 1 : ℝ) : ℂ) :=
    fun v hv => by apply Complex.ext <;> simp [quarterTurn, hv]
  have hw := hn w h
  have hw' := hn (-w) (by simpa using h)
  simp only [PiLp.neg_apply, neg_neg] at hw'
  rcases h1.lt_or_gt with h' | h'
  · rw [if_neg h'.not_gt]
    cases sa <;> cases sb <;>
      simp only [endsAngle, sideAngle, hw, hw', Complex.conj_ofReal, Bool.false_eq_true, if_false,
        if_true, Complex.arg_ofReal_of_nonneg (neg_nonneg.2 h'.le), Complex.arg_ofReal_of_neg h'] <;>
      ring
  · rw [if_pos h']
    cases sa <;> cases sb <;>
      simp only [endsAngle, sideAngle, hw, hw', Complex.conj_ofReal, Bool.false_eq_true, if_false,
        if_true, Complex.arg_ofReal_of_nonneg h'.le, Complex.arg_ofReal_of_neg (neg_neg_of_pos h')] <;>
      ring

/-- An angle of a curve whose inner values are not straight up. -/
theorem exists_isAngleOn_sideAngle {f : ℝ → EuclideanSpace ℝ (Fin 2)} {p q : ℝ} (hpq : p < q)
    (hf : ContinuousOn f (Icc p q)) (h0 : ∀ s ∈ Icc p q, f s ≠ 0)
    (hup : ∀ s ∈ Ioo p q, ¬IsUp (f s)) (bp bq : Bool)
    (hp : IsUp (f p) → ∀ᶠ s in 𝓝[>] p, OnSide bp (f s 0))
    (hq : IsUp (f q) → ∀ᶠ s in 𝓝[<] q, OnSide bq (f s 0)) :
    ∃ θ, IsAngleOn θ f (Icc p q) ∧ θ p = sideAngle bp (f p) ∧ θ q = sideAngle bq (f q) := by
  classical
  let θ : ℝ → ℝ := fun s =>
    if s = p then sideAngle bp (f p) else if s = q then sideAngle bq (f q) else sideAngle true (f s)
  refine ⟨θ, ⟨fun s hs => ?_, fun s _ => ?_⟩, if_pos rfl, by simp [θ, hpq.ne']⟩
  · -- near an end the angle is that seen from its side
    have key : ∀ (b : Bool) (e : ℝ), e ∈ Icc p q → (IsUp (f e) → ∀ᶠ s in 𝓝[Icc p q \ {e}] e,
        OnSide b (f s 0)) → θ e = sideAngle b (f e) →
        (∀ᶠ s in 𝓝[Icc p q \ {e}] e, s ∈ Ioo p q) → ContinuousWithinAt θ (Icc p q) e := by
      intro b e he hside hθ hin
      rw [← continuousWithinAt_sdiff_self]
      refine (((continuousWithinAt_sideAngle b (h0 e he)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨(hf e he).tendsto.mono_left (nhdsWithin_mono _ sdiff_subset),
          eventually_imp_distrib_left.2 hside⟩)).congr' ?_).trans_eq (by rw [hθ])
      filter_upwards [hin] with s hs'
      simp only [Function.comp_apply, θ, if_neg hs'.1.ne', if_neg hs'.2.ne]
      exact sideAngle_eq_of_not_isUp (hup s hs') b true
    rcases eq_or_ne s p with rfl | hsp
    · refine key bp s hs (fun h => (hp h).filter_mono (nhdsWithin_mono _ fun x hx =>
        hx.1.1.lt_of_ne fun e => hx.2 e.symm)) (if_pos rfl) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpq)]
        with x hx hxq using ⟨hx.1.1.lt_of_ne fun e => hx.2 e.symm, hxq⟩
    rcases eq_or_ne s q with rfl | hsq
    · refine key bq s hs (fun h => (hq h).filter_mono (nhdsWithin_mono _ fun x hx =>
        hx.1.2.lt_of_ne hx.2)) (by simp [θ, hsp]) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpq)]
        with x hx hxp using ⟨hxp, hx.1.2.lt_of_ne hx.2⟩
    have hs' : s ∈ Ioo p q := ⟨hs.1.lt_of_ne hsp.symm, hs.2.lt_of_ne hsq⟩
    refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x => sideAngle true (f x)) ?_ ?_
      (by simp [θ, hsp, hsq])
    · exact (continuousWithinAt_sideAngle true (h0 s hs)).comp (hf s hs)
        fun x _ h => absurd h (hup s hs')
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs'.1 hs'.2)] with x hx
      simp [θ, hx.1.ne', hx.2.ne]
  · simp only [θ]
    split_ifs with h1 h2
    · exact h1 ▸ eq_norm_smul_sideAngle bp (f p)
    · exact h2 ▸ eq_norm_smul_sideAngle bq (f q)
    · exact eq_norm_smul_sideAngle true (f s)

/-- The angle of the opposite curve. -/
theorem IsAngleOn.add_pi {θ : ℝ → ℝ} {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (h : IsAngleOn θ (fun t => -f t) s) : IsAngleOn (fun t => θ t + π) f s := by
  refine ⟨h.1.add continuousOn_const, fun t ht => ?_⟩
  have e := neg_eq_iff_eq_neg.1 (h.2 t ht)
  rw [norm_neg] at e
  conv_lhs => rw [e]
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- **Zeros read at the corners.**  A map of a rectangle whose opposite on the horizontal sides
and whose values on the vertical sides are not straight up inside: the signs of its zeros count
the half turns at the corners, each end seen from its side. -/
theorem sum_sign_eq_endsAngle {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {p₀ p₁ q₀ q₁ : ℝ}
    (hp : p₀ < p₁) (hq : q₀ < q₁) (hG : ContinuousOn G (Icc p₀ p₁ ×ˢ Icc q₀ q₁))
    (Z : Finset (ℝ × ℝ)) {G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hZ : ∀ z ∈ Z, z ∈ Ioo p₀ p₁ ×ˢ Ioo q₀ q₁)
    (hzero : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁, G v = 0 ↔ v ∈ Z)
    (hder : ∀ z ∈ Z, HasFDerivAt G (G' z) z)
    (hdet : ∀ z ∈ Z, planeDet (G' z (1, 0)) (G' z (0, 1)) ≠ 0) (a₀ a₁ b₀ b₁ : Bool)
    (hh : ∀ t ∈ ({q₀, q₁} : Set ℝ), (∀ s ∈ Ioo p₀ p₁, ¬IsUp (-G (s, t))) ∧
      (IsUp (-G (p₀, t)) → ∀ᶠ s in 𝓝[>] p₀, OnSide a₀ (-G (s, t) 0)) ∧
      (IsUp (-G (p₁, t)) → ∀ᶠ s in 𝓝[<] p₁, OnSide a₁ (-G (s, t) 0)))
    (hv : ∀ s ∈ ({p₀, p₁} : Set ℝ), (∀ t ∈ Ioo q₀ q₁, ¬IsUp (G (s, t))) ∧
      (IsUp (G (s, q₀)) → ∀ᶠ t in 𝓝[>] q₀, OnSide b₀ (G (s, t) 0)) ∧
      (IsUp (G (s, q₁)) → ∀ᶠ t in 𝓝[<] q₁, OnSide b₁ (G (s, t) 0))) :
    2 * π * ((∑ z ∈ Z, (SignType.sign (planeDet (G' z (1, 0)) (G' z (0, 1))) : ℤ) : ℤ) : ℝ) =
      endsAngle a₁ b₀ (-G (p₁, q₀)) - endsAngle a₀ b₀ (-G (p₀, q₀)) -
        endsAngle a₁ b₁ (-G (p₁, q₁)) + endsAngle a₀ b₁ (-G (p₀, q₁)) := by
  have h0 : ∀ v ∈ Icc p₀ p₁ ×ˢ Icc q₀ q₁,
      (v.1 ∈ ({p₀, p₁} : Set ℝ) ∨ v.2 ∈ ({q₀, q₁} : Set ℝ)) → G v ≠ 0 := by
    intro v hv hb h
    obtain ⟨h1, h2⟩ := hZ v ((hzero v hv).1 h)
    rcases hb with (hb | hb) | (hb | hb)
    exacts [h1.1.ne' hb, h1.2.ne hb, h2.1.ne' hb, h2.2.ne hb]
  have mp := left_mem_Icc.2 hp.le
  have mp' := right_mem_Icc.2 hp.le
  have mq := left_mem_Icc.2 hq.le
  have mq' := right_mem_Icc.2 hq.le
  have hor : ∀ t ∈ ({q₀, q₁} : Set ℝ), ∃ θ, IsAngleOn θ (fun s => -G (s, t)) (Icc p₀ p₁) ∧
      θ p₀ = sideAngle a₀ (-G (p₀, t)) ∧ θ p₁ = sideAngle a₁ (-G (p₁, t)) := by
    intro t ht
    have ht' : t ∈ Icc q₀ q₁ := by rcases ht with rfl | rfl <;> assumption
    exact exists_isAngleOn_sideAngle hp
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => mk_mem_prod hs ht').neg
      (fun s hs => neg_ne_zero.2 (h0 _ (mk_mem_prod hs ht') (Or.inr ht))) (hh t ht).1 a₀ a₁
      (hh t ht).2.1 (hh t ht).2.2
  have ver : ∀ s ∈ ({p₀, p₁} : Set ℝ), ∃ θ, IsAngleOn θ (fun t => G (s, t)) (Icc q₀ q₁) ∧
      θ q₀ = sideAngle b₀ (G (s, q₀)) ∧ θ q₁ = sideAngle b₁ (G (s, q₁)) := by
    intro s hs
    have hs' : s ∈ Icc p₀ p₁ := by rcases hs with rfl | rfl <;> assumption
    exact exists_isAngleOn_sideAngle hq
      (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => mk_mem_prod hs' ht)
      (fun t ht => h0 _ (mk_mem_prod hs' ht) (Or.inl hs)) (hv s hs).1 b₀ b₁
      (hv s hs).2.1 (hv s hs).2.2
  obtain ⟨θb, hb, hb0, hb1⟩ := hor q₀ (Or.inl rfl)
  obtain ⟨θt, ht, ht0, ht1⟩ := hor q₁ (Or.inr rfl)
  obtain ⟨θl, hl, hl0, hl1⟩ := ver p₀ (Or.inl rfl)
  obtain ⟨θr, hr, hr0, hr1⟩ := ver p₁ (Or.inr rfl)
  rw [← boundary_angle_eq_sum_sign hp.le hq.le hG Z hZ hzero hder hdet hb.add_pi ht.add_pi hl hr,
    hb0, hb1, ht0, ht1, hl0, hl1, hr0, hr1]
  simp only [endsAngle, neg_neg]
  ring

end GoldmanTuraev

end
