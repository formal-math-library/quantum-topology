/-
Annuli in the thickened annulus, slabs between them, and a half turn.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.TwistedBundle
import Canon.Lemmas.FurtherTheory.Manifold3.VerticalAnnulus

/-!
# The thickened annulus

Over the lower end of the thickened annulus `(S¹ × [0, 1]) × [0, 1]` stands an arch: a two-sided
`π₁`-injective annulus with both ends on that end, and parallel into it.  A half turn of the square
`[0, 1] × [0, 1]` exchanges the two ends by an isotopy.

## Main results

* `FurtherTheory.exists_neighbourhood_lowArch`, `isPi1Injective_lowArch`.
* `FurtherTheory.exists_parallel_lowArch`.
* `FurtherTheory.exists_halfTurn`.
* `FurtherTheory.exists_neighbourhood_circle`.
* `FurtherTheory.exists_slab_product`.
-/

open Set Topology TopManifold Manifold3
open CharacteristicPairExamples (ThickAnnulus ends)
open ParallelAnnuli (HalfPlane floor arch)

namespace FurtherTheory

/-- The arch over the lower end of the thickened annulus. -/
def lowArch : Set ThickAnnulus := {p | ((p.1.2 : ℝ) - 1 / 2) ^ 2 + (p.2 : ℝ) ^ 2 = 1 / 16}

/-- The half space, pressed into the thickened annulus. -/
theorem exists_press : ∃ φ : Circle × HalfPlane → ThickAnnulus, IsOpenEmbedding φ ∧
    φ '' arch = lowArch ∧ ∀ p ∈ floor, (φ p).2 = 0 ∧ ((φ p).1.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  let n : Circle × HalfPlane → ℝ := fun p => Real.sqrt (1 + 3 * (p.2.1.1 ^ 2 + p.2.1.2 ^ 2))
  have hn2 : ∀ p, n p ^ 2 = 1 + 3 * (p.2.1.1 ^ 2 + p.2.1.2 ^ 2) := fun p =>
    Real.sq_sqrt (by positivity)
  have hn : ∀ p, 0 < n p := fun p => Real.sqrt_pos.2 (by positivity)
  have hx : ∀ p : Circle × HalfPlane, |p.2.1.1| < n p := fun p =>
    abs_lt_of_sq_lt_sq (by rw [hn2]; nlinarith [sq_nonneg p.2.1.1, sq_nonneg p.2.1.2]) (hn p).le
  have hy : ∀ p : Circle × HalfPlane, p.2.1.2 < n p := fun p =>
    lt_of_pow_lt_pow_left₀ 2 (hn p).le (by
      rw [hn2]; nlinarith [sq_nonneg p.2.1.1, sq_nonneg p.2.1.2])
  have hx' : ∀ p : Circle × HalfPlane, 1 / 2 + p.2.1.1 / (2 * n p) ∈ Ioo (0 : ℝ) 1 := fun p => by
    have h1 := abs_lt.1 (hx p)
    have h2 : -(1 / 2) < p.2.1.1 / (2 * n p) := by
      rw [lt_div_iff₀ (by linarith [hn p])]
      linarith
    have h3 : p.2.1.1 / (2 * n p) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith [hn p])]
      linarith
    constructor <;> linarith
  have hy' : ∀ p : Circle × HalfPlane, p.2.1.2 / (2 * n p) ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨div_nonneg p.2.2 (by linarith [hn p]), by
      rw [div_le_one (by linarith [hn p])]
      linarith [hy p, hn p]⟩
  let ρ : ThickAnnulus → ℝ := fun p => ((p.1.2 : ℝ) - 1 / 2) ^ 2 + (p.2 : ℝ) ^ 2
  have hρ : Continuous ρ := by fun_prop
  let O : Set ThickAnnulus := {p | ρ p < 1 / 12}
  have hO : IsOpen O := isOpen_lt hρ continuous_const
  let k : ThickAnnulus → ℝ := fun p => 2 / Real.sqrt (1 - 12 * ρ p)
  have hk0 : ∀ p ∈ O, 0 < 1 - 12 * ρ p := fun p hp => by
    have : ρ p < 1 / 12 := hp
    linarith
  have hk : ∀ p ∈ O, 0 < k p := fun p hp => div_pos two_pos (Real.sqrt_pos.2 (hk0 p hp))
  have hk2 : ∀ p ∈ O, k p ^ 2 * (1 - 12 * ρ p) = 4 := fun p hp => by
    rw [div_pow, Real.sq_sqrt (hk0 p hp).le, div_mul_cancel₀ _ (hk0 p hp).ne']
    norm_num
  let F : Circle × HalfPlane → ThickAnnulus := fun p =>
    ((p.1, ⟨_, Ioo_subset_Icc_self (hx' p)⟩), ⟨_, hy' p⟩)
  have hF : ∀ p, ρ (F p) * (4 * n p ^ 2) = p.2.1.1 ^ 2 + p.2.1.2 ^ 2 := fun p => by
    have h0 := (hn p).ne'
    show ((1 / 2 + p.2.1.1 / (2 * n p) - 1 / 2) ^ 2 + (p.2.1.2 / (2 * n p)) ^ 2) * (4 * n p ^ 2) = _
    field_simp
    ring
  have hFn : ∀ p, (1 - 12 * ρ (F p)) * n p ^ 2 = 1 := fun p => by
    linear_combination hn2 p - 3 * hF p
  have hFO : ∀ p, F p ∈ O := fun p => by
    have h1 := hFn p
    have h2 : 0 < n p ^ 2 := pow_pos (hn p) 2
    have h3 : 0 < 1 - 12 * ρ (F p) := by
      by_contra h
      nlinarith
    show ρ (F p) < 1 / 12
    linarith
  have hkF : ∀ p, k (F p) = 2 * n p := fun p => by
    have h1 := hk2 _ (hFO p)
    have h2 := hFn p
    have h3 : k (F p) ^ 2 = (2 * n p) ^ 2 := by
      linear_combination n p ^ 2 * h1 - k (F p) ^ 2 * h2
    exact (pow_left_inj₀ (hk _ (hFO p)).le (by linarith [hn p]) two_ne_zero).1 h3
  let G : O → Circle × HalfPlane := fun p =>
    (p.1.1.1, ⟨(((p.1.1.2 : ℝ) - 1 / 2) * k p.1, (p.1.2 : ℝ) * k p.1),
      mul_nonneg p.1.2.2.1 (hk p.1 p.2).le⟩)
  have hnG : ∀ p : O, 2 * n (G p) = k p.1 := fun p => by
    have h1 := hk2 _ p.2
    have h2 : (2 * n (G p)) ^ 2 = k p.1 ^ 2 := by
      rw [mul_pow, hn2]
      show 2 ^ 2 * (1 + 3 * ((((p.1.1.2 : ℝ) - 1 / 2) * k p.1) ^ 2 + ((p.1.2 : ℝ) * k p.1) ^ 2)) = _
      simp only [ρ] at h1
      linear_combination -h1
    exact (pow_left_inj₀ (by linarith [hn (G p)]) (hk _ p.2).le two_ne_zero).1 h2
  let e : Circle × HalfPlane ≃ₜ O :=
    { toFun := fun p => ⟨F p, hFO p⟩
      invFun := G
      left_inv := fun p => by
        have h0 := (hn p).ne'
        refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ ?_))
        · show (1 / 2 + p.2.1.1 / (2 * n p) - 1 / 2) * k (F p) = p.2.1.1
          rw [hkF]
          field_simp
          ring
        · show p.2.1.2 / (2 * n p) * k (F p) = p.2.1.2
          rw [hkF]
          field_simp
      right_inv := fun p => by
        have h0 := (hk p.1 p.2).ne'
        refine Subtype.ext (Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_))
        · show 1 / 2 + ((p.1.1.2 : ℝ) - 1 / 2) * k p.1 / (2 * n (G p)) = p.1.1.2
          rw [hnG]
          field_simp
          ring
        · show (p.1.2 : ℝ) * k p.1 / (2 * n (G p)) = p.1.2
          rw [hnG]
          field_simp
      continuous_toFun := by
        have hnc : Continuous n := by fun_prop
        refine Continuous.subtype_mk ((continuous_fst.prodMk (Continuous.subtype_mk ?_ _)).prodMk
          (Continuous.subtype_mk ?_ _)) _
        · exact continuous_const.add (Continuous.div₀ (by fun_prop) (by fun_prop) fun p => by
            linarith [hn p])
        · exact Continuous.div₀ (by fun_prop) (by fun_prop) fun p => by linarith [hn p]
      continuous_invFun := by
        have hkc : Continuous fun p : O => k p.1 := Continuous.div₀ continuous_const
          (by fun_prop) fun p => (Real.sqrt_pos.2 (hk0 p.1 p.2)).ne'
        exact (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (Continuous.subtype_mk ((Continuous.mul (by fun_prop) hkc).prodMk
            (Continuous.mul (by fun_prop) hkc)) _) }
  refine ⟨F, hO.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, fun p hp => ⟨?_, hx' p⟩⟩
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : p.2.1.1 ^ 2 + p.2.1.2 ^ 2 = 1 := hp
      have h2 := hF p
      rw [hn2, h1] at h2
      show ρ (F p) = 1 / 16
      linarith
    · intro hq
      have hq' : ρ q = 1 / 16 := hq
      have hqO : q ∈ O := by
        show ρ q < 1 / 12
        rw [hq']
        norm_num
      refine ⟨G ⟨q, hqO⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨q, hqO⟩)⟩
      have h1 := hk2 q hqO
      show (((q.1.2 : ℝ) - 1 / 2) * k q) ^ 2 + ((q.2 : ℝ) * k q) ^ 2 = 1
      rw [hq'] at h1
      simp only [ρ] at hq'
      linear_combination k q ^ 2 * hq' + h1 / 4
  · refine Subtype.ext ?_
    show p.2.1.2 / (2 * n p) = 0
    rw [show p.2.1.2 = 0 from hp, zero_div]

/-- The arch has a two-sided neighbourhood, and its ends lie inside the lower end. -/
theorem exists_neighbourhood_lowArch :
    ∃ c : (Circle × unitInterval) × ℝ → ThickAnnulus, IsOpenEmbedding c ∧
      range (fun p => c (p, 0)) = lowArch ∧
      ∀ z : Circle, c ((z, 0), 0) ∈ ends _ \ closure (boundary 3 ThickAnnulus \ ends _) ∧
        c ((z, 1), 0) ∈ ends _ \ closure (boundary 3 ThickAnnulus \ ends _) := by
  obtain ⟨c, hc, hr, hends⟩ := ParallelAnnuli.exists_arch_neighbourhood
  obtain ⟨φ, hφ, hφr, hφ0⟩ := exists_press
  have key : ∀ p ∈ floor, φ p ∈ ends _ \ closure (boundary 3 ThickAnnulus \ ends _) := by
    refine fun p hp => ⟨Or.inl (hφ0 p hp).1, fun h => ?_⟩
    have hsub : boundary 3 ThickAnnulus \ ends (Circle × unitInterval) ⊆
        {p : ThickAnnulus | p.1.2 = 0 ∨ p.1.2 = 1} := by
      rw [boundary_annulus_prod_unitInterval]
      rintro p ⟨h | h | h | h, hne⟩
      exacts [Or.inl h, Or.inr h, absurd (Or.inl h) hne, absurd (Or.inr h) hne]
    rcases closure_minimal hsub ((isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const)) h with h | h
    · exact (hφ0 p hp).2.1.ne' (congrArg Subtype.val h)
    · exact (hφ0 p hp).2.2.ne (congrArg Subtype.val h)
  refine ⟨φ ∘ c, hφ.comp hc, ?_, fun z => ⟨key _ (hends z).1.1, key _ (hends z).2.1⟩⟩
  rw [← hφr, ← hr, ← range_comp]
  rfl

/-- The arch is a retract of the thickened annulus. -/
theorem isPi1Injective_lowArch : IsPi1Injective lowArch := by
  let cl : ℝ → ℝ := fun x => max (1 / 4) (min x (3 / 4))
  have h1 : ∀ x, 1 / 4 ≤ cl x := fun x => le_max_left _ _
  have h2 : ∀ x, cl x ≤ 3 / 4 := fun x => max_le (by norm_num) (min_le_right _ _)
  have hcl : ∀ x, 0 ≤ 1 / 16 - (cl x - 1 / 2) ^ 2 := fun x => by nlinarith [h1 x, h2 x]
  have hle : ∀ x, Real.sqrt (1 / 16 - (cl x - 1 / 2) ^ 2) ≤ 1 := fun x =>
    Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (cl x - 1 / 2)])
  refine isPi1Injective_of_retraction
    (fun p => ((p.1.1, ⟨cl p.1.2, by linarith [h1 p.1.2], by linarith [h2 p.1.2]⟩),
      ⟨Real.sqrt (1 / 16 - (cl p.1.2 - 1 / 2) ^ 2), Real.sqrt_nonneg _, hle _⟩))
    (by fun_prop) (fun p => ?_) fun p hp => ?_
  · show (cl p.1.2 - 1 / 2) ^ 2 + Real.sqrt _ ^ 2 = 1 / 16
    rw [Real.sq_sqrt (hcl _)]
    ring
  · have he : ((p.1.2 : ℝ) - 1 / 2) ^ 2 + (p.2 : ℝ) ^ 2 = 1 / 16 := hp
    have h0 := p.2.2.1
    have hcx : cl p.1.2 = p.1.2 := by
      have h3 : 1 / 4 ≤ (p.1.2 : ℝ) := by nlinarith
      have h4 : (p.1.2 : ℝ) ≤ 3 / 4 := by nlinarith
      show max (1 / 4) (min (p.1.2 : ℝ) (3 / 4)) = p.1.2
      rw [min_eq_left h4, max_eq_right h3]
    refine Prod.ext (Prod.ext rfl (Subtype.ext hcx)) (Subtype.ext ?_)
    show Real.sqrt (1 / 16 - (cl p.1.2 - 1 / 2) ^ 2) = p.2
    rw [hcx, show 1 / 16 - ((p.1.2 : ℝ) - 1 / 2) ^ 2 = (p.2 : ℝ) ^ 2 by linarith, Real.sqrt_sq h0]

/-- The arch is parallel into the lower end. -/
theorem exists_parallel_lowArch {c : Circle × unitInterval → ThickAnnulus} (hc : Continuous c)
    (hinj : Function.Injective c) (hr : ∀ p, c p ∈ lowArch)
    (hend : ∀ p : Circle × unitInterval, p.2 = 0 ∨ p.2 = 1 → c p ∈ ends _) :
    ∃ g : (Circle × unitInterval) × unitInterval → ThickAnnulus, IsEmbedding g ∧
      (∀ p, g (p, 0) = c p) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ ends _) ∧
      ∀ p, g (p, 1) ∈ ends _ := by
  have hmem : ∀ (s u : unitInterval), 1 / 2 + ((s : ℝ) - 1 / 2) * (1 - u / 2) ∈ Icc (0 : ℝ) 1 :=
    fun s u => by
      have := s.2.1; have := s.2.2; have := u.2.1; have := u.2.2
      constructor <;> nlinarith
  have hmem' : ∀ (t u : unitInterval), (t : ℝ) * (1 - u) ∈ Icc (0 : ℝ) 1 := fun t u =>
    ⟨mul_nonneg t.2.1 (by linarith [u.2.2]), by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]⟩
  let g : (Circle × unitInterval) × unitInterval → ThickAnnulus := fun q =>
    (((c q.1).1.1, ⟨_, hmem (c q.1).1.2 q.2⟩), ⟨_, hmem' (c q.1).2 q.2⟩)
  have hg : Continuous g := by fun_prop
  have hinj' : Function.Injective g := by
    rintro ⟨p, u⟩ ⟨p', u'⟩ e
    have e₀ : (c p).1.1 = (c p').1.1 :=
      show (g (p, u)).1.1 = (g (p', u')).1.1 from congrArg (fun z : ThickAnnulus => z.1.1) e
    have ex : ((c p).1.2 - 1 / 2 : ℝ) * (1 - u / 2) = ((c p').1.2 - 1 / 2 : ℝ) * (1 - u' / 2) := by
      have : 1 / 2 + ((c p).1.2 - 1 / 2 : ℝ) * (1 - u / 2) =
          1 / 2 + ((c p').1.2 - 1 / 2 : ℝ) * (1 - u' / 2) :=
        congrArg (fun z : ThickAnnulus => (z.1.2 : ℝ)) e
      linarith
    have ey : ((c p).2 : ℝ) * (1 - u) = (c p').2 * (1 - u') :=
      congrArg (fun z : ThickAnnulus => (z.2 : ℝ)) e
    have aux : ∀ x y x' y' a b a' b' : ℝ, x ^ 2 + y ^ 2 = 1 / 16 → x' ^ 2 + y' ^ 2 = 1 / 16 →
        0 ≤ a' → 0 ≤ b' → a' < a → b' < b → x * a = x' * a' → y * b = y' * b' → False := by
      intro x y x' y' a b a' b' h h' ha' hb' ha hb hx hy
      have hx2 : x ^ 2 * a ^ 2 = x' ^ 2 * a' ^ 2 := by
        linear_combination (x * a + x' * a') * hx
      have hy2 : y ^ 2 * b ^ 2 = y' ^ 2 * b' ^ 2 := by
        linear_combination (y * b + y' * b') * hy
      have hx3 : x ^ 2 ≤ x' ^ 2 := by
        by_contra hcon
        nlinarith [mul_pos (sub_pos.2 (not_le.1 hcon)) (pow_pos (lt_of_le_of_lt ha' ha) 2),
          mul_nonneg (sq_nonneg x') (sub_nonneg.2 (pow_le_pow_left₀ ha' ha.le 2))]
      have hy3 : y ^ 2 ≤ y' ^ 2 := by
        by_contra hcon
        nlinarith [mul_pos (sub_pos.2 (not_le.1 hcon)) (pow_pos (lt_of_le_of_lt hb' hb) 2),
          mul_nonneg (sq_nonneg y') (sub_nonneg.2 (pow_le_pow_left₀ hb' hb.le 2))]
      have hxe : x ^ 2 = x' ^ 2 := by linarith
      have hye : y ^ 2 = y' ^ 2 := by linarith
      have h0 : x' ^ 2 = 0 := by
        by_contra hne
        rw [hxe] at hx2
        nlinarith [mul_left_cancel₀ hne hx2, pow_lt_pow_left₀ ha ha' (two_ne_zero)]
      have h0' : y' ^ 2 = 0 := by
        by_contra hne
        rw [hye] at hy2
        nlinarith [mul_left_cancel₀ hne hy2, pow_lt_pow_left₀ hb hb' (two_ne_zero)]
      linarith
    have := u.2.1; have := u.2.2; have := u'.2.1; have := u'.2.2
    have huu : (u : ℝ) = u' := by
      rcases lt_trichotomy (u : ℝ) u' with h | h | h
      · exact (aux _ _ _ _ _ _ _ _ (hr p) (hr p') (by linarith) (by linarith) (by linarith)
          (by linarith) ex ey).elim
      · exact h
      · exact (aux _ _ _ _ _ _ _ _ (hr p') (hr p) (by linarith) (by linarith) (by linarith)
          (by linarith) ex.symm ey.symm).elim
    rw [← huu] at ex ey
    have hx : ((c p).1.2 : ℝ) = (c p').1.2 := by
      have := mul_right_cancel₀ (by linarith : 1 - (u : ℝ) / 2 ≠ 0) ex
      linarith
    have hy : ((c p).2 : ℝ) = (c p').2 :=
      (pow_left_inj₀ (c p).2.2.1 (c p').2.2.1 two_ne_zero).1 (by
        have h₁ : ((c p).1.2 - 1 / 2 : ℝ) ^ 2 + ((c p).2 : ℝ) ^ 2 = 1 / 16 := hr p
        have h₂ : ((c p').1.2 - 1 / 2 : ℝ) ^ 2 + ((c p').2 : ℝ) ^ 2 = 1 / 16 := hr p'
        rw [hx] at h₁
        linarith)
    exact Prod.ext (hinj (Prod.ext (Prod.ext e₀ (Subtype.ext hx)) (Subtype.ext hy)))
      (Subtype.ext huu)
  refine ⟨g, (hg.isClosedEmbedding hinj').isEmbedding, fun p => ?_, fun p s hp => ?_, fun p => ?_⟩
  · exact Prod.ext (Prod.ext rfl (Subtype.ext (by simp [g]))) (Subtype.ext (by simp [g]))
  · have h0 : ((c p).2 : ℝ) = 0 := by
      rcases hend p hp with h | h
      · exact congrArg Subtype.val h
      · have h1 : ((c p).1.2 - 1 / 2 : ℝ) ^ 2 + ((c p).2 : ℝ) ^ 2 = 1 / 16 := hr p
        rw [h] at h1
        simp only [Icc.coe_one] at h1
        nlinarith [sq_nonneg ((c p).1.2 - 1 / 2 : ℝ)]
    exact Or.inl (Subtype.ext (show ((c p).2 : ℝ) * (1 - s) = 0 by rw [h0, zero_mul]))
  · exact Or.inl (Subtype.ext (show ((c p).2 : ℝ) * (1 - ((1 : unitInterval) : ℝ)) = 0 by simp))

/-- An isotopy turns the thickened annulus upside down. -/
theorem exists_halfTurn : ∃ f : unitInterval → ThickAnnulus ≃ₜ ThickAnnulus,
    Continuous (fun p : unitInterval × ThickAnnulus => f p.1 p.2) ∧ f 0 = Homeomorph.refl _ ∧
      ∀ p, (f 1 p).2 = unitInterval.symm p.2 := by
  obtain ⟨e, hneg, hle, -⟩ := exists_square_homeomorph_disc
  let q : ThickAnnulus → ℂ := fun p => ⟨2 * p.1.2 - 1, 2 * p.2 - 1⟩
  have hq : Continuous q := by
    have : q = fun p : ThickAnnulus =>
        ((2 * (p.1.2 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (p.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [q]
    rw [this]
    fun_prop
  have hn : ∀ (a : Circle) p, |(e.symm (a * e (q p))).re| ≤ 1 ∧ |(e.symm (a * e (q p))).im| ≤ 1 :=
    fun a p => by
      rw [← hle, e.apply_symm_apply, norm_mul, Circle.norm_coe, one_mul, hle]
      exact ⟨abs_le.2 ⟨by linarith [p.1.2.2.1], by linarith [p.1.2.2.2]⟩,
        abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩
  let T : Circle → ThickAnnulus → ThickAnnulus := fun a p =>
    ((p.1.1, ⟨((e.symm (a * e (q p))).re + 1) / 2, by
        constructor <;> linarith [(abs_le.1 (hn a p).1).1, (abs_le.1 (hn a p).1).2]⟩),
      ⟨((e.symm (a * e (q p))).im + 1) / 2, by
        constructor <;> linarith [(abs_le.1 (hn a p).2).1, (abs_le.1 (hn a p).2).2]⟩)
  have hqT : ∀ a p, q (T a p) = e.symm (a * e (q p)) := fun a p => by
    apply Complex.ext
    · show 2 * (((e.symm (a * e (q p))).re + 1) / 2) - 1 = _
      ring
    · show 2 * (((e.symm (a * e (q p))).im + 1) / 2) - 1 = _
      ring
  have hqi : ∀ p p' : ThickAnnulus, p.1.1 = p'.1.1 → q p = q p' → p = p' := fun p p' h h' => by
    have h1 : 2 * (p.1.2 : ℝ) - 1 = 2 * p'.1.2 - 1 := congrArg Complex.re h'
    have h2 : 2 * (p.2 : ℝ) - 1 = 2 * p'.2 - 1 := congrArg Complex.im h'
    exact Prod.ext (Prod.ext h (Subtype.ext (by linarith))) (Subtype.ext (by linarith))
  have hTT : ∀ a b p, T a (T b p) = T (a * b) p := fun a b p => hqi _ _ rfl <| by
    rw [hqT, hqT, hqT, e.apply_symm_apply, Circle.coe_mul, mul_assoc]
  have hT1 : ∀ p, T 1 p = p := fun p => hqi _ _ rfl <| by
    rw [hqT, Circle.coe_one, one_mul, e.symm_apply_apply]
  have hTc : Continuous fun p : Circle × ThickAnnulus => T p.1 p.2 := by
    have h1 : Continuous fun p : Circle × ThickAnnulus => e.symm (p.1 * e (q p.2)) := by fun_prop
    exact ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
      (Continuous.subtype_mk (((Complex.continuous_re.comp h1).add continuous_const).div_const _)
        _)).prodMk
      (Continuous.subtype_mk (((Complex.continuous_im.comp h1).add continuous_const).div_const _) _)
  let f : Circle → ThickAnnulus ≃ₜ ThickAnnulus := fun a =>
    { toFun := T a
      invFun := T a⁻¹
      left_inv := fun p => by rw [hTT, inv_mul_cancel, hT1]
      right_inv := fun p => by rw [hTT, mul_inv_cancel, hT1]
      continuous_toFun := hTc.comp (Continuous.prodMk_right a)
      continuous_invFun := hTc.comp (Continuous.prodMk_right a⁻¹) }
  refine ⟨fun t => f (Circle.exp (Real.pi * t)), ?_, Homeomorph.ext fun p => ?_, fun p => ?_⟩
  · exact hTc.comp (f := fun p : unitInterval × ThickAnnulus => (Circle.exp (Real.pi * p.1), p.2))
      (by fun_prop)
  · show T (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ))) p = p
    rw [Icc.coe_zero, mul_zero, Circle.exp_zero, hT1]
  · refine Subtype.ext ?_
    show ((e.symm (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) * e (q p))).im + 1) / 2 = 1 - p.2
    have h1 : (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) : ℂ) = -1 := by simp
    rw [h1, neg_one_mul, ← hneg, e.symm_apply_apply]
    show (-(2 * (p.2 : ℝ) - 1) + 1) / 2 = 1 - p.2
    ring

/-- The vertical annulus over a circle of the annulus has a product neighbourhood, is incompressible
and is not parallel into the two ends. -/
theorem exists_neighbourhood_circle {a : unitInterval} (h0 : a ≠ 0) (h1 : a ≠ 1) :
    ∃ c : (Circle × unitInterval) × ℝ → ThickAnnulus, IsOpenEmbedding c ∧
      range (fun p => c (p, 0)) = {p : ThickAnnulus | p.1.2 = a} ∧
      (∀ z : Circle, c ((z, 0), 0) ∈ ends _ \ closure (boundary 3 ThickAnnulus \ ends _) ∧
        c ((z, 1), 0) ∈ ends _ \ closure (boundary 3 ThickAnnulus \ ends _)) ∧
      IsPi1Injective {p : ThickAnnulus | p.1.2 = a} ∧
      ¬ ∃ g : (Circle × unitInterval) × unitInterval → ThickAnnulus, IsEmbedding g ∧
        (∀ p, g (p, 0) = c (p, 0)) ∧ (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ ends _) ∧
        ∀ p, g (p, 1) ∈ ends _ := by
  have ha0 : (0 : ℝ) < a := unitInterval.pos_iff_ne_zero.2 h0
  have ha1 : (a : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
  obtain ⟨δ, hδ, hδ0, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ δ ≤ 1 - a :=
    ⟨min a (1 - a), lt_min ha0 (by linarith), min_le_left _ _, min_le_right _ _⟩
  have hr : ∀ r, |Real.arctan r / 2| ≤ 1 := fun r => by
    have h2 := Real.pi_lt_four
    exact abs_le.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan r],
      by linarith [Real.arctan_lt_pi_div_two r]⟩
  let ρ : ℝ → unitInterval := fun r => ⟨a + δ * (Real.arctan r / 2), by
    have h3 := (abs_le.1 (hr r))
    constructor <;> nlinarith⟩
  have hρ : Continuous ρ := by fun_prop
  have hρ0 : ρ 0 = a := Subtype.ext (by simp [ρ])
  have e : {p : ThickAnnulus | p.1.2 = a} =
      range fun p : Circle × unitInterval => ((p.1, ρ 0), p.2) := by
    ext p
    refine ⟨fun hp => ⟨(p.1.1, p.2), Prod.ext (Prod.ext rfl (hρ0.trans hp.symm)) rfl⟩, ?_⟩
    rintro ⟨q, rfl⟩
    exact hρ0
  rw [e]
  refine exists_neighbourhood_vertical
    CharacteristicPairExamples.isTopologicalManifold_circle_prod_unitInterval
    subset_rfl (κ := fun p => (p.1, ρ p.2)) (by fun_prop) (fun p q h => ?_) isOpen_univ
    (fun _ => mem_univ _) (fun x _ t ht => ht) fun d ζ hd hζ hb =>
      ⟨fun x => (d x).1, by fun_prop, fun z => congrArg Prod.fst (hb z)⟩
  have h3 := congrArg (fun x : Circle × unitInterval => (x.2 : ℝ)) h
  simp only [ρ, add_right_inj, mul_eq_mul_left_iff, hδ.ne', or_false] at h3
  exact Prod.ext (congrArg (fun x : Circle × unitInterval => x.1) h)
    (Real.arctan_injective (by linarith))

/-- The slab of the thickened annulus between two of its vertical annuli is a product. -/
theorem exists_slab_product {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ g : (Circle × unitInterval) × unitInterval → ThickAnnulus, IsEmbedding g ∧
      range g = {p : ThickAnnulus | (p.1.2 : ℝ) ∈ Icc a b} ∧
      (∀ p s, ((g (p, s)).1.2 : ℝ) = a + (b - a) * s) ∧ ∀ p s, (g (p, s)).2 = p.2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hm : ∀ u : unitInterval, a + (b - a) * u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let g : (Circle × unitInterval) × unitInterval → ThickAnnulus := fun p =>
    ((p.1.1, ⟨_, hm p.2⟩), p.1.2)
  have hs : ∀ p s, ((g (p, s)).1.2 : ℝ) = a + (b - a) * s := fun _ _ => rfl
  have hinj : Function.Injective g := fun p q h => by
    have h2 : ((g (p.1, p.2)).1.2 : ℝ) = (g (q.1, q.2)).1.2 :=
      congrArg (fun x : ThickAnnulus => (x.1.2 : ℝ)) h
    rw [hs, hs, add_right_inj, mul_right_inj' hba.ne'] at h2
    have h3 : (g p).1.1 = (g q).1.1 := by rw [h]
    have h4 : (g p).2 = (g q).2 := by rw [h]
    exact Prod.ext (Prod.ext h3 h4) (Subtype.ext h2)
  refine ⟨g, (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding, ?_, hs, fun _ _ => rfl⟩
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have h1 := q.2.2.1
    have h2 := q.2.2.2
    exact ⟨by rw [hs q.1 q.2]; nlinarith, by rw [hs q.1 q.2]; nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((p.1.1, p.2), ⟨(p.1.2 - a) / (b - a), div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩), Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl⟩
    show a + (b - a) * ((p.1.2 - a) / (b - a)) = p.1.2
    rw [mul_div_cancel₀ _ hba.ne']
    ring

end FurtherTheory
