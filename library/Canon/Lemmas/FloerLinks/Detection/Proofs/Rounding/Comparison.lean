/-
A rounding that is crossed with a cut is carried to it with the suture function of the cut.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Cuts

/-!
# Comparison of a rounding with a rounded cut

Let `u` be a side inside the piece and off the sheet whose edge, between it and a rounded cut, is
crossed upwards by directions that do not lower `u` and raise the cut.  At zeros of the suture
function let there be either one direction along the height and one along the gauge, both keeping
the suture function of the piece and not lowering `u`, or one that keeps `u` and raises the suture
function, with a second one making the pair of the cut and its suture function positive.  Then the
mixtures of `u` and the height of the cut form a family of sides with the
suture function of the cut transversal to them, so `u` is carried to the cut with this sign.

## Main results

* `FloerLinks.Detection.exists_carriesSide_of_comparison`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The differentials of two functions that agree near a point agree there. -/
private theorem eq_of_hasMFDerivAt_of_eventuallyEq {f g : N → ℝ} {x : N}
    {A B : TangentSpace (𝓡 3) x →L[ℝ] ℝ} (hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x A)
    (hg : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g x B) (h : f =ᶠ[𝓝 x] g) : A = B :=
  hasMFDerivAt_unique hf (hg.congr_of_eventuallyEq h)

/-- Two linear forms with non-zero determinant on two vectors are jointly surjective. -/
theorem exists_eq_of_det_ne_zero {E : Type*} [AddCommGroup E] [Module ℝ E] {p q : E →ₗ[ℝ] ℝ}
    {X Z : E} (h : p X * q Z - p Z * q X ≠ 0) (a b : ℝ) : ∃ v, p v = a ∧ q v = b := by
  refine ⟨((a * q Z - b * p Z) / (p X * q Z - p Z * q X)) • X +
    ((b * p X - a * q X) / (p X * q Z - p Z * q X)) • Z, ?_, ?_⟩ <;>
  · simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- Where the map to the plane has values on the circle, the gauge is `2 - 2 re`, and the form
`im * dG - G * d im` is `(1 - re) / im * dG`: multiplied by `im` it has the sign of `dG`. -/
theorem im_mul_sub_pos {c y g a b d : ℝ} (hc : c ^ 2 + y ^ 2 = 1) (hg : g = 2 - 2 * c)
    (hcy : c * a + y * b = 0) (hd : d = -2 * a) (hpos : 0 < d) (hy : y ≠ 0) :
    0 < y * (y * d - g * b) := by
  have hc1 : c < 1 := by nlinarith [sq_nonneg (c - 1), mul_self_pos.2 hy]
  have : y * (y * d - g * b) = (1 - c) * d := by
    subst hg hd
    linear_combination (-2 * (1 - c)) * hcy + (-2 * a) * hc
  rw [this]
  exact mul_pos (by linarith) hpos

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Where the piece is positive the map is on the circle, with the identities that follow. -/
theorem circle_identities {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) {x : N}
    (hH : 0 < P.height x) :
    (∀ v, (φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).re) x v +
          (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).im) x v = 0 ∧
        mvfderiv (𝓡 3) (Piece.cutGauge φ) x v = -2 * mvfderiv (𝓡 3) (fun z => (φ z).re) x v) ∧
      (φ x).re ^ 2 + (φ x).im ^ 2 = 1 ∧ Piece.cutGauge φ x = 2 - 2 * (φ x).re := by
  set G := Piece.cutGauge φ
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf x =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).re :=
    Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hφ.contMDiff
  have hone : ∀ᶠ z in 𝓝 x, (φ z).re ^ 2 + (φ z).im ^ 2 = 1 := by
    filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds hH] with z hz
    have := hφ.norm_eq_one z (le_of_lt hz)
    rw [← one_pow (n := 2) (M := ℝ), ← this, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have hgeq : G =ᶠ[𝓝 x] fun z => 2 - 2 * (φ z).re := by
    filter_upwards [hone] with z hz
    simp only [G, Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero]
    linarith [show (φ z).re ^ 2 = (φ z).re * (φ z).re from sq _,
      show (φ z).im ^ 2 = (φ z).im * (φ z).im from sq _]
  have hdG : ∀ v, mvfderiv (𝓡 3) G x v = -2 * mvfderiv (𝓡 3) (fun z => (φ z).re) x v :=
    fun v => by
    have := eq_of_hasMFDerivAt_of_eventuallyEq (hd hGs x)
      ((hasMFDerivAt_const (2 : ℝ) x).sub ((hd hC x).const_smul (2 : ℝ))) hgeq
    have h2 := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) this
    change mvfderiv (𝓡 3) G x v =
      (0 : ℝ) - 2 * mvfderiv (𝓡 3) (fun z => (φ z).re) x v at h2
    linarith
  have hcy : ∀ v, (φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).re) x v +
      (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).im) x v = 0 := fun v => by
    have := eq_of_hasMFDerivAt_of_eventuallyEq
      (((hd hC x).mul (hd hC x)).add ((hd hY x).mul (hd hY x)))
      (hasMFDerivAt_const (1 : ℝ) x) (hone.mono fun z hz => by simpa [sq] using hz)
    have h2 := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) this
    change ((φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).re) x v +
        (φ x).re * mvfderiv (𝓡 3) (fun z => (φ z).re) x v) +
      ((φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).im) x v +
        (φ x).im * mvfderiv (𝓡 3) (fun z => (φ z).im) x v) = (0 : ℝ) at h2
    linarith
  exact ⟨fun v => ⟨hcy v, hdG v⟩, hone.self_of_nhds, hgeq.eq_of_nhds⟩

/-- A side crossed with a rounded cut is carried to it with the suture function of the cut, and
each of its inner points stays in its component of the open piece off the sheet. -/
theorem exists_carriesSide_of_comparison {P : Piece N} {φ : N → ℂ} {δ : ℝ} {u : N → ℝ}
    (hφ : P.IsSheet φ) (hδ : P.IsAdmissibleWidth φ δ) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hpos : ∀ x, 0 < u x → 0 < P.height x ∧ 0 < Piece.cutGauge φ x)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hut : ∀ x, u x = 0 → P.cutSign φ x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, P.cutSign φ z)) x))
    (hraise : ∀ x, 0 < P.height x → 0 < Piece.cutGauge φ x →
      u x * P.cutHeight φ δ x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x v)
    (hsuture : ∀ x, 0 < P.height x → 0 < Piece.cutGauge φ x →
      u x * P.cutHeight φ δ x ≤ 0 → P.cutSign φ x = 0 →
      ((φ x).im ≠ 0 ∧
        (∃ X, 0 ≤ mvfderiv (𝓡 3) u x X ∧ 0 < mvfderiv (𝓡 3) P.height x X ∧
          mvfderiv (𝓡 3) (Piece.cutGauge φ) x X = 0 ∧ mvfderiv (𝓡 3) P.sign x X = 0) ∧
        ∃ Z, 0 ≤ mvfderiv (𝓡 3) u x Z ∧ 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z ∧
          mvfderiv (𝓡 3) P.height x Z = 0 ∧ mvfderiv (𝓡 3) P.sign x Z = 0) ∨
      ∃ v W, 0 ≤ mvfderiv (𝓡 3) u x v ∧ mvfderiv (𝓡 3) u x W = 0 ∧
        0 < mvfderiv (𝓡 3) (P.cutSign φ) x W ∧
        0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x v * mvfderiv (𝓡 3) (P.cutSign φ) x W -
          mvfderiv (𝓡 3) (P.cutHeight φ δ) x W * mvfderiv (𝓡 3) (P.cutSign φ) x v) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      CarriesSide E u (P.cutSign φ) (P.cutHeight φ δ) (P.cutSign φ) ∧
        ∀ x, 0 < u x →
          E x ∈ connectedComponentIn {y | 0 < P.height y ∧ 0 < Piece.cutGauge φ y} x := by
  set w := P.cutHeight φ δ
  set G := Piece.cutGauge φ
  set S := P.cutSign φ
  have hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w := Piece.contMDiff_cutHeight hφ.contMDiff δ
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S := Piece.contMDiff_cutSign hφ.contMDiff
  let K : ℝ → N → ℝ := fun t x => (1 - t) * u x + t * w x
  have hK : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => K p.1 p.2 :=
    ((contMDiff_const.sub contMDiff_fst).mul (hu.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hw.comp contMDiff_snd))
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf x =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hKd : ∀ t x, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (K t) x
      ((1 - t) • mvfderiv (𝓡 3) u x + t • mvfderiv (𝓡 3) w x) := fun t x =>
    ((hd hu x).const_smul (1 - t)).add ((hd hw x).const_smul t)
  have hKv : ∀ t x v, mvfderiv (𝓡 3) (K t) x v =
      (1 - t) * mvfderiv (𝓡 3) u x v + t * mvfderiv (𝓡 3) w x v := fun t x v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) (hKd t x).mfderiv
  -- inside, a zero lies in the open piece off the sheet and between the two edges
  have hbetween : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, K t x = 0 →
      0 < P.height x ∧ 0 < G x ∧ u x * w x ≤ 0 := fun t ht x hx => by
    have hmul : u x * w x ≤ 0 := by
      by_contra! h
      simp only [K] at hx
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · nlinarith [mul_pos (sub_pos.2 ht.2) ha, mul_pos ht.1 hb]
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 ht.2) ha, mul_neg_of_pos_of_neg ht.1 hb]
    rcases le_or_gt (u x) 0 with hux | hux
    · have hwx : 0 ≤ w x := by
        simp only [K] at hx
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 ht.2).le hux, ht.1]
      have h1 := P.cutHeight_nonneg_subset hδ.1 (show 0 ≤ P.cutHeight φ δ x from hwx)
      refine ⟨h1.1, Complex.normSq_pos.2 (sub_ne_zero.2 fun h => h1.2 ⟨?_, h⟩), hmul⟩
      exact le_of_lt (show 0 < P.height x from h1.1)
    · exact ⟨(hpos x hux).1, (hpos x hux).2, hmul⟩
  have hK0 : K 0 = u := funext fun x => by simp [K]
  have hK1 : K 1 = w := funext fun x => by simp [K]
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, K t x = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (K t) x ≠ 0 := fun t ht x hx => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hK0] at hx ⊢; exact hu0 x hx
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [hK1] at hx ⊢; exact (hδ.2 δ ⟨hδ.1, le_rfl⟩).1.regular x hx
    obtain ⟨hH, hG, hm⟩ := hbetween t ⟨h0, h1⟩ x hx
    obtain ⟨v, hv, hv'⟩ := hraise x hH hG hm
    intro h
    have := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) h
    change mvfderiv (𝓡 3) (K t) x v = 0 at this
    rw [hKv] at this
    nlinarith [mul_nonneg (sub_pos.2 h1).le hv, mul_pos h0 hv']
  obtain ⟨e, hec, he0, -, he⟩ := exists_isotopy_of_family (H := K) (S := fun _ => S) hK
    (hS.comp contMDiff_snd) isCompact_univ isOpen_univ (subset_univ _)
    (fun _ _ _ _ => mem_univ _) hreg fun t ht x hx hs => by
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [show (fun y => (K 0 y, S y)) = fun y => (u y, S y) by simp only [hK0]]
      exact hut x (by rwa [hK0] at hx) hs
    rcases ht.2.eq_or_lt with rfl | h1
    · rw [show (fun y => (K 1 y, S y)) = fun y => (w y, S y) by simp only [hK1]]
      exact (hδ.2 δ ⟨hδ.1, le_rfl⟩).2 x (by rwa [hK1] at hx) hs
    obtain ⟨hH, hG, hm⟩ := hbetween t ⟨h0, h1⟩ x hx
    refine (Canon.surjective_mfderiv_pair_iff (hKd t x).mdifferentiableAt
      ((hS x).mdifferentiableAt (by simp))).2 ?_
    let p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (mvfderiv (𝓡 3) (K t) x).toLinearMap
    let q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (mvfderiv (𝓡 3) S x).toLinearMap
    rcases hsuture x hH hG hm hs with ⟨hy, ⟨X, hXu, hXH, hXG, hXT⟩, Z, hZu, hZG, hZH, hZT⟩ |
      ⟨v₀, W, hv₀, hWu, hWS, hWdet⟩
    · have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
        Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
      have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).re :=
        Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
      have hGs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hφ.contMDiff
      have hHs := P.isCompactSide.contMDiff
      obtain ⟨hcd, hone, hg2⟩ := circle_identities hφ hH
      have hcy := fun v => (hcd v).1
      have hdG := fun v => (hcd v).2
      have hdw : ∀ v, mvfderiv (𝓡 3) w x v =
          G x * mvfderiv (𝓡 3) P.height x v + P.height x * mvfderiv (𝓡 3) G x v := fun v => by
        have := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
          (((hd hGs x).mul (hd hHs x)).sub (hasMFDerivAt_const δ x)).mfderiv
        refine this.trans ?_
        show (G x * mvfderiv (𝓡 3) P.height x v + P.height x * mvfderiv (𝓡 3) G x v) -
          (0 : ℝ) = _
        rw [sub_zero]
      have hdS : ∀ v, mvfderiv (𝓡 3) S x v =
          (G x * mvfderiv (𝓡 3) P.sign x v + P.sign x * mvfderiv (𝓡 3) G x v) -
            (P.height x * mvfderiv (𝓡 3) (fun z => (φ z).im) x v +
              (φ x).im * mvfderiv (𝓡 3) P.height x v) := fun v =>
        congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
          (((hd hGs x).mul (hd P.contMDiff_sign x)).sub ((hd hHs x).mul (hd hY x))).mfderiv
      have hs' : G x * P.sign x = P.height x * (φ x).im := sub_eq_zero.1 hs
      have hyX : mvfderiv (𝓡 3) (fun z => (φ z).im) x X = 0 := by
        have h1 := hcy X
        have h2 := hdG X
        rw [hXG] at h2
        rw [show mvfderiv (𝓡 3) (fun z => (φ z).re) x X = 0 by linarith, mul_zero, zero_add] at h1
        exact (mul_eq_zero.1 h1).resolve_left hy
      have hkey := im_mul_sub_pos hone hg2 (hcy Z) (hdG Z) hZG hy
      refine exists_eq_of_det_ne_zero (p := p) (q := q) (X := X) (Z := Z) (fun hdet => ?_)
      change mvfderiv (𝓡 3) (K t) x X * mvfderiv (𝓡 3) S x Z -
        mvfderiv (𝓡 3) (K t) x Z * mvfderiv (𝓡 3) S x X = 0 at hdet
      rw [hKv, hKv, hdw, hdw, hdS, hdS, hXG, hXT, hyX, hZH, hZT] at hdet
      set uX := mvfderiv (𝓡 3) u x X
      set uZ := mvfderiv (𝓡 3) u x Z
      set hX := mvfderiv (𝓡 3) P.height x X
      set gZ := mvfderiv (𝓡 3) G x Z
      set yZ := mvfderiv (𝓡 3) (fun z => (φ z).im) x Z
      have hR : G x * (P.sign x * gZ - P.height x * yZ) =
          P.height x * ((φ x).im * gZ - G x * yZ) := by linear_combination gZ * hs'
      have h3 : 0 < ((1 - t) * uX + t * (G x * hX)) *
          (P.height x * ((φ x).im * ((φ x).im * gZ - G x * yZ))) := mul_pos
        (add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.2 h1).le hXu)
          (mul_pos h0 (mul_pos hG hXH))) (mul_pos hH hkey)
      have h4 : 0 ≤ G x * ((φ x).im * (φ x).im) * hX *
          ((1 - t) * uZ + t * (P.height x * gZ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg hG.le (mul_self_nonneg _)) hXH.le)
          (add_nonneg (mul_nonneg (sub_pos.2 h1).le hZu)
            (mul_nonneg h0.le (mul_nonneg hH.le hZG.le)))
      refine absurd ?_ (add_pos_of_pos_of_nonneg h3 h4).ne'
      linear_combination (G x * (φ x).im) * hdet -
        (((1 - t) * uX + t * (G x * hX)) * (φ x).im) * hR
    · intro a b
      refine exists_eq_of_det_ne_zero (p := p) (q := q) (X := v₀) (Z := W) (fun hdet => ?_) a b
      change mvfderiv (𝓡 3) (K t) x v₀ * mvfderiv (𝓡 3) S x W -
        mvfderiv (𝓡 3) (K t) x W * mvfderiv (𝓡 3) S x v₀ = 0 at hdet
      rw [hKv, hKv, hWu] at hdet
      nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 h1).le hv₀) hWS.le, mul_pos h0 hWdet]
  have hE : CarriesSide (e 1) (K 0) S (K 1) S := he 1 (right_mem_Icc.2 zero_le_one)
  rw [hK0, hK1] at hE
  refine ⟨e 1, hE, fun x hx => ?_⟩
  have hpath : IsPreconnected ((fun r => e r x) '' Icc 0 1) := isPreconnected_Icc.image _
    (hec.comp (continuous_id.prodMk continuous_const)).continuousOn
  refine hpath.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, he0 x⟩ ?_
    ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
  -- a point of positive mixture lies in the side or in the cut
  rintro _ ⟨r, hr, rfl⟩
  have h : 0 < K r (e r x) := (he r hr x).1.2 (by rwa [hK0])
  rcases lt_or_ge 0 (u (e r x)) with hu' | hu'
  · exact hpos _ hu'
  have hw' : 0 ≤ w (e r x) := by
    by_contra! hlt
    simp only [K] at h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hr.2) hu',
      mul_nonpos_of_nonneg_of_nonpos hr.1 hlt.le]
  have h1 := P.cutHeight_nonneg_subset hδ.1 hw'
  exact ⟨h1.1, Complex.normSq_pos.2 (sub_ne_zero.2 fun h => h1.2 ⟨le_of_lt h1.1, h⟩)⟩

end FloerLinks.Detection
