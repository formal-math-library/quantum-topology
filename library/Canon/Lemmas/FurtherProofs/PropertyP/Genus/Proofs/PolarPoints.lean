/-
Surfaces which are fibres of a map to the plane, in polar coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PointPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.StandardNeck

/-!
# Fibres in polar coordinates

Let an open part of a four-manifold be the product of the line and a space, and let the radius and
the angle of a map to the plane depend on the time and on the point of the space.  If the function
of a surface has the same form with another time, then the surface is a fibre of the map.

## Main result

* `FurtherProofs.PropertyP.Place.isPoint_of_neckRadius`: the surface is a fibre.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

theorem neckRadius_pos (t : ℝ) : 0 < neckRadius t := Real.exp_pos _

theorem neckRadius_zero : neckRadius 0 = 1 := by
  rw [neckRadius, Real.sigmoid_zero]
  norm_num

/-- A point in polar coordinates on the negative axis. -/
theorem neckRadius_mul_eq_neg_iff {s t : ℝ} {ξ : Circle} :
    (neckRadius s : ℂ) * ξ = -neckRadius t ↔ s = t ∧ (ξ : ℂ) = -1 := by
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by rw [h, h', mul_neg_one]⟩
  have h1 := congrArg norm h
  rw [norm_mul, Circle.norm_coe, mul_one, norm_neg, Complex.norm_of_nonneg (neckRadius_pos s).le,
    Complex.norm_of_nonneg (neckRadius_pos t).le] at h1
  obtain rfl := injective_neckRadius h1
  exact ⟨rfl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (neckRadius_pos s).ne')
    (h.trans (mul_neg_one _).symm)⟩

/-- **A map of the plane in polar coordinates** around the point `w`, which is mapped to zero. -/
theorem exists_polarMap {f : ℝ → ℝ} {a : ℝ} {s : ℤˣ} {w : ℂ} (hw : w ≠ 0) (hf : HasDerivAt f a 0)
    (h0 : f 0 = 0) (ha : 0 < a * (s : ℤ)) : ∃ (Q : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ), Q w = 0 ∧
      HasFDerivAt Q L w ∧ 0 < (conj (L 1) * L Complex.I).im ∧ ∀ (x : ℝ) (ζ : Circle),
        Q (-(w * (Real.exp x * ζ))) = Real.exp (f x) * (ζ ^ (s : ℤ) : Circle) + 1 := by
  have h1 : HasFDerivAt (fun z => Complex.log (z / w)) (w⁻¹ • (1 : ℂ →L[ℝ] ℂ)) w := by
    have h1 := ((hasDerivAt_id w).div_const w).clog (by simp [hw])
    simp only [id, div_self hw, div_one] at h1
    simpa using h1.complexToReal_fderiv
  have h2 : Complex.log (w / w) = 0 := by rw [div_self hw, Complex.log_one]
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp w (HasDerivAt.comp_hasFDerivAt (h₂ := f) w
    (by simpa [h2] using hf) (Complex.reCLM.hasFDerivAt.comp w h1))
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp w (Complex.imCLM.hasFDerivAt.comp w h1)
  refine ⟨fun z => 1 - Complex.exp (f (Complex.log (z / w)).re +
    (s : ℤ) * ((Complex.log (z / w)).im * Complex.I)), _, by simp [h2, h0],
      (h3.add ((h4.mul_const Complex.I).const_mul ((s : ℤ) : ℂ))).cexp.const_sub 1, ?_,
      fun x ζ => ?_⟩
  · have h5 := Complex.normSq_pos.2 hw
    refine (div_pos ha h5).trans_eq ?_
    simp [h2, h0]
    field_simp
    rw [Complex.normSq_apply]
    ring
  · have h5 : -(w * (Real.exp x * ζ)) / w = Real.exp x * -(ζ : ℂ) := by field_simp
    have h6 : (Complex.log (Real.exp x * -(ζ : ℂ))).re = x := by
      rw [Complex.log_re, norm_mul, norm_neg, ζ.norm_coe, mul_one, Complex.norm_of_nonneg
        (Real.exp_pos x).le, Real.log_exp]
    have h7 := Complex.norm_mul_exp_arg_mul_I (-(ζ : ℂ))
    rw [norm_neg, ζ.norm_coe, Complex.ofReal_one, one_mul] at h7
    beta_reduce
    rw [h5, h6, Complex.log_im, Complex.arg_real_mul _ (Real.exp_pos x), Complex.exp_add,
      Complex.exp_int_mul, h7, Complex.ofReal_exp]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [add_comm]
    · simp [add_comm, inv_neg]

/-- **A surface which is a fibre** of the map `c` to the plane. -/
theorem Place.isPoint_of_neckRadius {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {P : Place X} {N : Type*} [TopologicalSpace N] {Ψ : ℝ × N → X} (hΨ : IsOpenMap Ψ) {c : X → ℂ}
    {ξ : N → Circle} {η : ℂ} (hη : η ≠ 0) {m : ℝ}
    (hc : ∀ p, c (Ψ p) = η * (neckRadius (m * p.1) * ξ p.2)) {g : ℝ → ℝ} {d k t₀ : ℝ} {s : ℤˣ}
    (hg : HasStrictDerivAt g d t₀) (hd : 0 < ((s : ℤ) : ℝ) * (k * (m * d))) {S : Set ℝ}
    (hS : S ∈ 𝓝 t₀) (hP : P.region = (fun p : ℝ × N => Ψ (g p.1, p.2)) '' {p | p.1 ∈ S})
    (hP' : ∀ t ∈ S, ∀ y, P.toFun (Ψ (g t, y)) =
      neckRadius (k * (t - t₀)) * (ξ y ^ (s : ℤ) : Circle) + 1) :
    P.IsPoint c (range Ψ) (-(η * neckRadius (m * g t₀))) := by
  have hd' := hd.ne'
  simp only [ne_eq, mul_eq_zero, not_or] at hd'
  obtain ⟨-, hk, hm, hd0⟩ := hd'
  have ht₀ : t₀ ∈ S := mem_of_mem_nhds hS
  have hs : ∀ y, ((ξ y ^ (s : ℤ) : Circle) : ℂ) = -1 ↔ (ξ y : ℂ) = -1 := fun y => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [inv_eq_iff_eq_inv]
  have h1 : ∀ t ∈ S, ∀ y, P.toFun (Ψ (g t, y)) = 0 ↔ t = t₀ ∧ (ξ y : ℂ) = -1 := fun t ht y => by
    have h1 := neckRadius_mul_eq_neg_iff (s := k * (t - t₀)) (t := 0) (ξ := ξ y ^ (s : ℤ))
    rwa [neckRadius_zero, Complex.ofReal_one, hs, mul_eq_zero, or_iff_right hk, sub_eq_zero,
      ← add_eq_zero_iff_eq_neg, ← hP' t ht] at h1
  have h2 : ∀ p, c (Ψ p) = -(η * neckRadius (m * g t₀)) ↔ p.1 = g t₀ ∧ (ξ p.2 : ℂ) = -1 :=
    fun p => by
    rw [hc, ← mul_neg, mul_right_inj' hη, neckRadius_mul_eq_neg_iff, mul_right_inj' hm]
  have hz : P.zeros = {x | x ∈ range Ψ ∧ c x = -(η * neckRadius (m * g t₀))} := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      rw [hP] at hx
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hx
      obtain ⟨rfl, hy⟩ := (h1 t ht y).1 h0
      exact ⟨⟨_, rfl⟩, (h2 _).2 ⟨rfl, hy⟩⟩
    · rintro ⟨⟨⟨t, y⟩, rfl⟩, h0⟩
      obtain ⟨rfl, hy⟩ := (h2 _).1 h0
      exact ⟨hP.superset ⟨(t₀, y), ht₀, rfl⟩, (h1 t₀ ht₀ y).2 ⟨rfl, hy⟩⟩
  -- the radii in logarithmic coordinates
  have hσ : ∀ x, ∃ a > 0, HasStrictDerivAt (fun t => 2 * Real.sigmoid t - 1) a x := fun x =>
    ⟨_, mul_pos two_pos (mul_pos (Real.sigmoid_pos x) (sub_pos.2 (Real.sigmoid_lt_one x))),
      ((contDiff_sigmoid.contDiffAt.hasStrictDerivAt' (Real.hasDerivAt_sigmoid x)
        (by simp)).const_mul 2).sub_const 1⟩
  obtain ⟨a, ha, ha'⟩ := hσ (m * g t₀)
  obtain ⟨b, hb, hb'⟩ := hσ (k * (t₀ - t₀))
  have h3 : HasStrictDerivAt (fun t => 2 * Real.sigmoid (m * g t) - 1 -
      (2 * Real.sigmoid (m * g t₀) - 1)) (a * (m * d)) t₀ :=
    (HasStrictDerivAt.comp t₀ (h₂ := fun t => 2 * Real.sigmoid t - 1) ha'
      (hg.const_mul m)).sub_const _
  have h4 : a * (m * d) ≠ 0 := by positivity
  obtain ⟨i, hi, hi', hit⟩ : ∃ i : ℝ → ℝ, i 0 = t₀ ∧ HasDerivAt i (a * (m * d))⁻¹ 0 ∧
      ∀ᶠ t in 𝓝 t₀, i (2 * Real.sigmoid (m * g t) - 1 - (2 * Real.sigmoid (m * g t₀) - 1)) = t := by
    have h5 := (h3.eventually_left_inverse h4).self_of_nhds
    have h6 := (h3.to_localInverse h4).hasDerivAt
    rw [sub_self] at h5 h6
    exact ⟨_, h5, h6, h3.eventually_left_inverse h4⟩
  obtain ⟨Q, L, hQ, hL, hL', hQc⟩ := exists_polarMap (w := -(η * neckRadius (m * g t₀))) (s := s)
    (neg_ne_zero.2 (mul_ne_zero hη (Complex.ofReal_ne_zero.2 (neckRadius_pos _).ne')))
    (HasDerivAt.comp 0 (h₂ := fun t => 2 * Real.sigmoid t - 1) (by rw [hi]; exact hb'.hasDerivAt)
      ((hi'.sub_const t₀).const_mul k)) (by simp [hi, Real.sigmoid_zero]) (by
      refine (show 0 < (b / a) * ((m * d) ^ 2)⁻¹ * ((s : ℤ) * (k * (m * d))) by
        positivity).trans_eq ?_
      field_simp)
  refine ⟨hz, Q, L, hQ, hL, hL', fun x hx => ?_⟩
  obtain ⟨⟨⟨t, y⟩, rfl⟩, h0⟩ := hz.subset hx
  obtain ⟨rfl, -⟩ := (h2 _).1 h0
  have h8 : Filter.map (Prod.map g id) (𝓝 (t₀, y)) = 𝓝 (g t₀, y) := by
    rw [nhds_prod_eq, ← prod_map_map_eq', hg.map_nhds_eq hd0, map_id, nhds_prod_eq]
  refine Eventually.filter_mono ((hΨ.nhds_le _).trans_eq (congrArg _ h8.symm)) ?_
  rw [eventually_map, eventually_map]
  filter_upwards [(continuous_fst.tendsto (t₀, y)).eventually (Eventually.and hS hit)] with p hp
  have h9 := hQc (2 * Real.sigmoid (m * g p.1) - 1 - (2 * Real.sigmoid (m * g t₀) - 1)) (ξ p.2)
  rw [Function.comp_apply, hp.2] at h9
  refine (hP' _ hp.1 _).trans (h9.symm.trans (congrArg Q ?_))
  rw [Real.exp_sub, ← neckRadius, ← neckRadius]
  refine Eq.trans ?_ (hc _).symm
  have h10 := Complex.ofReal_ne_zero.2 (neckRadius_pos (m * g t₀)).ne'
  push_cast
  field_simp
  rfl

end FurtherProofs.PropertyP
